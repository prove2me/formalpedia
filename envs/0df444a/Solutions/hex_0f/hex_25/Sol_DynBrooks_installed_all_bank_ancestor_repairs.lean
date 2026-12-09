-- Prove2me | solution 1 for DynBrooks.installed_all_bank_ancestor_repairs
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:27:03.41926+00:00
-- url     : https://prove2.me/submissions/14e8982b-4e4f-4e26-b437-9087ccc8e441

import Definitions.hex_de.hex_3d.Def_DynBrooks_InstalledBankRepairAll

open DynBrooks DynBrooks.PhysicalBankChanges

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private def array (R B j f : ℕ) := packedPageField (sharedBankBase R B) (sharedBankStride B) j f
private def keyCell (R B b j : ℕ) := array R B j (4*b+2)
private def cacheCell (R B b j : ℕ) := array R B j (sharedCacheField B b)
private def linked (R B src : ℕ) (bs : List ℕ) : RelocatableBankBlock :=
  RelocatableBankBlock.chain (bs.map (fun b => repair R B b src))

private theorem awayTemps (R B j f : ℕ) : array R B j f∉installedRepairTemps := by
  have large : 28 ≤ array R B j f := by unfold array packedPageField sharedBankBase; omega
  simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton]; omega

private theorem fieldsSeparate {R B i j f g : ℕ} (hf : f<sharedBankStride B) (hg : g<sharedBankStride B) (ne : f≠g) :
    array R B i f≠array R B j g := by
  intro eq
  have z : sharedBankStride B*i+f=sharedBankStride B*j+g := by unfold array packedPageField at eq; omega
  exact ne (by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using congrArg (·%sharedBankStride B) z)

private theorem kc {R B a b : ℕ} (ha : a<B) (hb : b<B) (i j : ℕ) : keyCell R B a i≠cacheCell R B b j := by
  apply fieldsSeparate
  · unfold sharedBankStride; omega
  · unfold sharedCacheField sharedBankStride; omega
  · unfold sharedCacheField; omega

private theorem cc {R B a b : ℕ} (ha : a<B) (hb : b<B) (ne : a≠b) (i j : ℕ) :
    cacheCell R B a i≠cacheCell R B b j := by
  apply fieldsSeparate
  · unfold sharedCacheField sharedBankStride; omega
  · unfold sharedCacheField sharedBankStride; omega
  · unfold sharedCacheField; omega

private theorem byList (hr : InstalledBankRepairSpec) {R B src w n i : ℕ} (P : Program) (ω : ℕ → BitVec w)
    (keys cache : ℕ → ℕ → ℕ) (hw : 2 ≤ w) (hi : i ≤ n) (fit : bankFits (sharedBankGuard R B) w n)
    (stmp : src∉installedRepairTemps) (sdata : ∀ b<B, ∀ j∈tournamentPath i,src≠cacheCell R B b j)
    (bs : List ℕ) (uniq : bs.Nodup) (valid : ∀ b∈bs,b<B) :
    ∀ (e : ℕ) (s : Config w), s.pc=e → s.mem src=BitVec.ofNat w i → PackedCodeAt P e ((linked R B src bs).emit e) →
    (∀ b∈bs, ∀ j, 0<j → j ≤ n → keys b j<2^w ∧ cache b j<2^w ∧ s.mem (keyCell R B b j)=BitVec.ofNat w (keys b j)) →
    (∀ b∈bs, ∀ j, 0<j → s.mem (cacheCell R B b j)=tournamentCacheWord w n (cache b) j) →
    ∃ t : ℕ, t ≤ (linked R B src bs).size+bs.length*(29*(tournamentPath i).length+2) ∧
      let d := run P ω s t
      d.pc=e+(linked R B src bs).size ∧
      (∀ b∈bs, ∀ j, 0<j → d.mem (cacheCell R B b j)=
        tournamentCacheWord w n (refreshTournament n (keys b) (cache b) i) j) ∧
      (∀ a, a∉installedRepairTemps → (∀ b∈bs, ∀ j∈tournamentPath i,a≠cacheCell R B b j) → d.mem a=s.mem a) ∧
      (∀ u<t, e ≤ (run P ω s u).pc ∧ (run P ω s u).pc<e+(linked R B src bs).size) := by
  induction bs with
  | nil =>
    intro e s pc _ _ _ _
    have size : (linked R B src []).size=0 := rfl
    refine ⟨0,Nat.zero_le _,?_,?_,fun _ _ _ => rfl,fun _ hu => (Nat.not_lt_zero _ hu).elim⟩
    · change s.pc=e+(linked R B src []).size; rw [size,Nat.add_zero]; exact pc
    · intro b h; simp at h
  | cons b bs ih =>
    intro e s pc slot link keyIn cacheIn
    let x := repair R B b src
    let y := linked R B src bs
    let walk := 29*(tournamentPath i).length+2
    let t0 := x.size-29+29*(tournamentPath i).length+2
    let d := run P ω s t0
    have split : linked R B src (b::bs)=x.seq y := rfl
    have has : PackedCodeAt P e (x.emit e++y.emit (e+x.size)) := link
    have embedded : PackedCodeAt P (e+x.size) (y.emit (e+x.size)) := by simpa only [x.length] using rightCode has
    have bh : b<B := valid b (by simp)
    have tail (a : ℕ) (h : a∈bs) := valid a (List.mem_cons_of_mem b h)
    have hwit := hr R B b src bh P e w ω s n i (keys b) (cache b) hw hi fit pc slot (leftCode has)
      (keyIn b (by simp)) (cacheIn b (by simp))
    obtain ⟨endHead,outHead,headFrame,insideHead⟩ := hwit
    have keyTail (a : ℕ) (ha : a∈bs) (j : ℕ) (hj : 0<j) (hn : j ≤ n) :
        keys a j<2^w ∧ cache a j<2^w ∧ d.mem (keyCell R B a j)=BitVec.ofNat w (keys a j) := by
      obtain ⟨u,v,val⟩ := keyIn a (List.mem_cons_of_mem _ ha) j hj hn
      refine ⟨u,v,(headFrame _ (awayTemps _ _ _ _) (fun q _ => kc (tail a ha) bh j q)).trans val⟩
    have cacheTail (a : ℕ) (ha : a∈bs) (j : ℕ) (hj : 0<j) :
        d.mem (cacheCell R B a j)=tournamentCacheWord w n (cache a) j := by
      have ne : a≠b := by rintro rfl; exact uniq.notMem ha
      exact (headFrame _ (awayTemps _ _ _ _) (fun q _ => cc (tail a ha) bh ne j q)).trans
        (cacheIn a (List.mem_cons_of_mem _ ha) j hj)
    have keepSrc : d.mem src=BitVec.ofNat w i := (headFrame _ stmp (sdata b bh)).trans slot
    have later := ih uniq.tail tail (e+x.size) d endHead keepSrc embedded keyTail cacheTail
    obtain ⟨t1,time1,endPC,out,frame,labels⟩ := later
    have lengths : (linked R B src (b::bs)).size=x.size+y.size := rfl
    have endEq : e+x.size+y.size=e+(linked R B src (b::bs)).size := by rw [lengths,Nat.add_assoc]
    have time0 : t0 ≤ x.size+walk := by dsimp [t0,walk]; omega
    refine ⟨t0+t1,?_,?_,?_,?_,?_⟩
    · change t0+t1 ≤ (linked R B src (b::bs)).size+(b::bs).length*walk
      rw [lengths,List.length_cons,Nat.succ_mul]
      change t1 ≤ y.size+bs.length*walk at time1
      omega
    · rw [forward]; exact endPC.trans endEq
    · intro a ha j hj
      rw [forward]; change (run P ω d t1).mem (cacheCell R B a j)=_
      rcases List.mem_cons.mp ha with h|h
      · subst a
        have rest : (run P ω d t1).mem (cacheCell R B b j)=d.mem (cacheCell R B b j) :=
          frame _ (awayTemps _ _ _ _) fun a ha q _ => cc bh (tail a ha) (by rintro rfl; exact uniq.notMem ha) j q
        exact rest.trans (outHead j hj)
      · exact out a h j hj
    · intro a ha off; rw [forward]
      exact (frame a ha (fun b' h => off b' (List.mem_cons_of_mem _ h))).trans
        (headFrame a ha (off b (by simp)))
    · intro u hu
      by_cases h : u<t0
      · obtain ⟨lo,up⟩ := insideHead u h
        have bound : e+x.size ≤ e+(linked R B src (b::bs)).size := by rw [lengths]; omega
        exact ⟨lo,up.trans_le bound⟩
      · let j := u-t0
        have ueq : u=t0+j := by dsimp [j]; omega
        have jlt : j<t1 := by omega
        obtain ⟨lo,up⟩ := labels j jlt
        rw [ueq,forward]
        exact ⟨(Nat.le_add_right e x.size).trans lo,endEq ▸ up⟩

theorem solution (hrepair : InstalledBankRepairSpec) : InstalledBankRepairAllSpec := by
  intro R B src e w P ω s n i keys cache
  dsimp only; intro hw hi fit pc row stmp sdata link keyIn cacheIn
  have witness := byList hrepair P ω keys cache hw hi fit stmp sdata (List.range B) List.nodup_range
    (fun _ h => List.mem_range.mp h) e s pc row link
    (fun b h => keyIn b (List.mem_range.mp h)) (fun b h => cacheIn b (List.mem_range.mp h))
  obtain ⟨t,time,exitPC,fields,fr,lab⟩ := witness
  rw [List.length_range] at time
  refine ⟨t,time,exitPC,fun b hb => fields b (List.mem_range.mpr hb),?_,lab⟩
  intro a ha off; exact fr a ha (fun b hb => off b (List.mem_range.mp hb))
