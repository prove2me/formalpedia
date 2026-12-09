-- Prove2me | solution 1 for DynBrooks.packed_directory_store
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:05:30.425003+00:00
-- url     : https://prove2.me/submissions/25e0aaf8-4ffb-4ad0-a96e-e65470550870

import Definitions.hex_bc.hex_82.Def_DynBrooks_PackedPut

open DynBrooks DynApproxIdx.Main

private def tmp : Finset ℕ := {0,2,4}

private theorem slot_odd (k : ℕ) : directorySlot k % 2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private structure Frame {w : ℕ} (c d : Config w) (R : Finset ℕ) (t : ℕ) : Prop where
  pc : d.pc = c.pc+t
  mem : ∀ i ∉ R, d.mem i = c.mem i
  input : d.input = c.input
  output : d.output = c.output
  coins : d.coinPos = c.coinPos
  written : d.written ⊆ R ∪ c.written

private theorem Frame.start {w : ℕ} (c : Config w) (R : Finset ℕ) : Frame c c R 0 :=
  ⟨rfl, fun _ _ => rfl, rfl,rfl,rfl,Finset.subset_union_right⟩

private theorem Frame.assign {w t : ℕ} {c d : Config w} {R : Finset ℕ} (h : Frame c d R t)
    (i : ℕ) (hi : i ∈ R) (v : BitVec w) : Frame c (d.assign i v) R (t+1) := by
  refine ⟨by simp [Config.assign,h.pc,Nat.add_assoc],?_,h.input,h.output,h.coins,?_⟩
  · intro j hj
    have ne : j ≠ i := fun e => hj (e ▸ hi)
    simpa [Config.assign,Function.update_of_ne ne] using h.mem j hj
  · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union.mpr (Or.inl hi),h.written⟩

private theorem Frame.space {w t : ℕ} {c d : Config w} {R : Finset ℕ} (h : Frame c d R t) :
    usedCells d ≤ usedCells c + R.card := by
  let S := {i : ℕ | c.mem i ≠ 0}
  have sub : {i : ℕ | d.mem i ≠ 0} ⊆ S ∪ (R : Set ℕ) := by
    intro i hi
    by_cases hr : i ∈ R
    · exact Or.inr hr
    · exact Or.inl (by simpa [S,h.mem i hr] using hi)
  simpa [usedCells,S] using (Set.encard_mono sub).trans (Set.encard_union_le S R)

private theorem clock_next {w : ℕ} (P : Program) (η : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    run P η c (t+1) = step P η (run P η c t) := Function.iterate_succ_apply' _ _ _

private theorem Frame.weaken {w t} {c d : Config w} {R A : Finset ℕ} (h : Frame c d R t)
    (sub : R ⊆ A) : Frame c d A t :=
  ⟨h.pc,fun j hj => h.mem j (fun hr => hj (sub hr)),h.input,h.output,h.coins,
   h.written.trans (Finset.union_subset_union sub (fun _ x => x))⟩

private theorem slot_half (k : ℕ) : directorySlot k/2 = k/2 := by
  calc
    _ = (k ||| 1) >>> 1 := by simp [directorySlot,Nat.shiftRight_eq_div_pow]
    _ = (k >>> 1) ||| (1 >>> 1) := Nat.shiftRight_or_distrib
    _ = _ := by simp [Nat.shiftRight_eq_div_pow]

private theorem page_injective (pages : List ℕ) (u v : ℕ) (hu : u ∈ pages)
    (e : pageNumber pages u = pageNumber pages v) : u=v := by
  by_cases hv : v ∈ pages
  · have eq : pages.idxOf u = pages.idxOf v := by simpa [pageNumber,hu,hv] using e
    have lookup := List.getElem?_idxOf hu
    rw [eq,List.getElem?_idxOf hv] at lookup
    exact (Option.some.inj lookup).symm
  · simp [pageNumber,hu,hv] at e

private theorem unique_field {w base banks stride} (c : Config w) (pages : List ℕ)
    (lane : 4*banks ≤ stride) (index : ∀ k, (c.mem (directorySlot k)).toNat =
      2*stride*pageNumber pages (directorySlot k)) {b b' k k' : ℕ}
    (hb : b < banks) (hb' : b' < banks) (live : directorySlot k ∈ pages)
    (same : payloadAddress c.mem base b k = payloadAddress c.mem base b' k') :
    b=b' ∧ k=k' := by
  let i := pageNumber pages (directorySlot k)
  let i' := pageNumber pages (directorySlot k')
  have e : stride*i+(4*b+k%2) = stride*i'+(4*b'+k'%2) := by
    simp only [payloadAddress,index,payloadLane] at same
    change 2*stride*i + 2*(base+4*b) + 2*(k%2) =
      2*stride*i' + 2*(base+4*b') + 2*(k'%2) at same
    nlinarith
  have pos : 0 < stride := by omega
  have h1 : 4*b+k%2 < stride := by omega
  have h2 : 4*b'+k'%2 < stride := by omega
  have rows := congrArg (· / stride) e
  simp only [Nat.mul_add_div pos,Nat.div_eq_of_lt h1,Nat.div_eq_of_lt h2,Nat.add_zero] at rows
  have lanes := congrArg (· % stride) e
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at lanes
  have sameDir := page_injective pages _ _ live rows
  have half := congrArg (·/2) sameDir
  simp only [slot_half] at half
  omega

private theorem from_tmp {w t base banks} {c d : Config w} {cells}
    (h : Frame c d tmp t) (hb : 5 < base) (view : BankPayloadView base banks c cells) :
    BankPayloadView base banks d cells := by
  intro b bl k kl
  have ne : directorySlot k ∉ tmp := by
    have odd := slot_odd k
    simp [tmp]
    omega
  have same : payloadAddress d.mem base b k = payloadAddress c.mem base b k := by
    simp only [payloadAddress,h.mem _ ne]
  dsimp only
  rw [same,h.mem _ (by simp [tmp,payloadAddress,payloadLane]; omega)]
  exact view b bl k kl

theorem solution : PackedPutSpec := by
  intro P entry base banks stride bank pages block low hb lanes w ω c cells hw hpc hlane view index allocated
  let X := c.mem 6
  let K := X.toNat
  let Z := X ||| 1
  let parity := X &&& 1
  let page := c.mem (directorySlot K)
  let A := payloadAddress c.mem base bank K
  have hk : K < 2^w := X.toNat_lt_twoPow_of_le le_rfl
  have viewK := view bank hb K hk
  have hdir : Z.toNat = directorySlot K := by simp [Z,K,directorySlot,BitVec.toNat_one hw]
  have hpar : parity.toNat = K%2 := by simp [parity,K,BitVec.toNat_one hw]
  have address : ((page + (parity+parity)) + c.mem 8).toNat = A := by
    have hex : page+(parity+parity)+c.mem 8 =
        BitVec.ofNat w (page.toNat + (parity.toNat+parity.toNat) + (c.mem 8).toNat) := by
      simp only [← BitVec.ofNat_add_ofNat, BitVec.ofNat_toNat,BitVec.setWidth_eq]
    have hn : page.toNat + (parity.toNat+parity.toNat) + (c.mem 8).toNat = A := by
      simp only [A,payloadAddress,← hlane,← hpar,page]
      omega
    rw [hex,hn,BitVec.toNat_ofNat,Nat.mod_eq_of_lt viewK.1]
  have safe6 : 6 ∉ tmp := by simp [tmp]
  have safe8 : 8 ∉ tmp := by simp [tmp]
  have safeOdd (k : ℕ) : directorySlot k ∉ tmp := by
    have := slot_odd k
    simp [tmp]
    omega
  have large : 2*base ≤ A := by dsimp [A,payloadAddress,payloadLane]; omega
  have aEven : A%2=0 := by simp [A,payloadAddress,index,payloadLane,Nat.add_mod,Nat.mul_assoc]
  have f0 := Frame.start c tmp
  have i0 : P[entry]? = some (.one 0) := by
    simpa [bankPayloadPutBlock] using block 0 (by decide)
  have i1 : P[entry+1]? = some (.bor 2 6 0) := by
    simpa [bankPayloadPutBlock] using block 1 (by decide)
  have i2 : P[entry+2]? = some (.load 2 2) := by
    simpa [bankPayloadPutBlock] using block 2 (by decide)
  have i3 : P[entry+3]? = some (.band 4 6 0) := by
    simpa [bankPayloadPutBlock] using block 3 (by decide)
  have i4 : P[entry+4]? = some (.add 4 4 4) := by
    simpa [bankPayloadPutBlock] using block 4 (by decide)
  have i5 : P[entry+5]? = some (.add 2 2 4) := by
    simpa [bankPayloadPutBlock] using block 5 (by decide)
  have i6 : P[entry+6]? = some (.add 2 2 8) := by
    simpa [bankPayloadPutBlock] using block 6 (by decide)
  have i7 : P[entry+7]? = some (.store 2 10) := by
    simpa [bankPayloadPutBlock] using block 7 (by decide)

  let s1 := c.assign 0 (1)
  have f1 : Frame c s1 tmp 1 := f0.assign 0 (by simp [tmp]) _
  let s2 := s1.assign 2 (Z)
  have f2 : Frame c s2 tmp 2 := f1.assign 2 (by simp [tmp]) _
  let s3 := s2.assign 2 (page)
  have f3 : Frame c s3 tmp 3 := f2.assign 2 (by simp [tmp]) _
  let s4 := s3.assign 4 (parity)
  have f4 : Frame c s4 tmp 4 := f3.assign 4 (by simp [tmp]) _
  let s5 := s4.assign 4 (parity+parity)
  have f5 : Frame c s5 tmp 5 := f4.assign 4 (by simp [tmp]) _
  let s6 := s5.assign 2 (page+(parity+parity))
  have f6 : Frame c s6 tmp 6 := f5.assign 2 (by simp [tmp]) _
  let s7 := s6.assign 2 (page+(parity+parity)+c.mem 8)
  have f7 : Frame c s7 tmp 7 := f6.assign 2 (by simp [tmp]) _
  let s8 := s7.assign A (c.mem 10)
  have subset : tmp ⊆ insert A tmp := Finset.subset_insert _ _
  have f8 : Frame c s8 (insert A tmp) 8 := (f7.weaken subset).assign A (by simp) _

  have r1 : run P ω c 1 = s1 := by
    change step P ω c = _
    simp [step,hpc,i0,s1]
  have r2 : run P ω c 2 = s2 := by
    rw [clock_next P ω c 1,r1]
    have v6 : s1.mem 6 = c.mem 6 := f1.mem 6 safe6
    have v0 : s1.mem 0 = 1 := by simp [s1,Config.assign]
    simp [step,f1.pc,hpc,i1,v6,v0,s2,Z,X]
  have r3 : run P ω c 3 = s3 := by
    rw [clock_next P ω c 2,r2]
    have v2 : s2.mem 2 = Z := by simp [s2,Config.assign]
    simp [step,f2.pc,hpc,i2,v2,s3,hdir,f2.mem _ (safeOdd K),page]
  have r4 : run P ω c 4 = s4 := by
    rw [clock_next P ω c 3,r3]
    have v6 : s3.mem 6 = c.mem 6 := f3.mem 6 safe6
    have v0 : s3.mem 0 = 1 := by simp [s3,s2,s1,Config.assign]
    simp [step,f3.pc,hpc,i3,v6,v0,s4,parity,X]
  have r5 : run P ω c 5 = s5 := by
    rw [clock_next P ω c 4,r4]
    have v4 : s4.mem 4 = parity := by simp [s4,Config.assign]
    simp [step,f4.pc,hpc,i4,v4,s5]
  have r6 : run P ω c 6 = s6 := by
    rw [clock_next P ω c 5,r5]
    have v2 : s5.mem 2 = page := by simp [s5,s4,s3,Config.assign]
    have v4 : s5.mem 4 = parity+parity := by simp [s5,Config.assign]
    simp [step,f5.pc,hpc,i5,v2,v4,s6]
  have r7 : run P ω c 7 = s7 := by
    rw [clock_next P ω c 6,r6]
    have v2 : s6.mem 2 = page+(parity+parity) := by simp [s6,Config.assign]
    have v8 : s6.mem 8 = c.mem 8 := f6.mem 8 safe8
    simp [step,f6.pc,hpc,i6,v2,v8,s7]
  have r8 : run P ω c 8 = s8 := by
    rw [clock_next P ω c 7,r7]
    have v2 : (s7.mem 2).toNat = A := by simpa [s7,Config.assign] using address
    have v10 : s7.mem 10 = c.mem 10 := f7.mem 10 (by simp [tmp])
    simp [step,f7.pc,hpc,i7,v2,v10,s8]
  have short {z : ℕ} (hz : z < 8) : Frame c (run P ω c z) tmp z := by
    interval_cases z <;> (try simp only [r1,r2,r3,r4,r5,r6,r7]) <;> assumption
  have all {z : ℕ} (hz : z ≤ 8) : Frame c (run P ω c z) (insert A tmp) z := by
    rcases lt_or_eq_of_le hz with small|rfl
    · exact (short small).weaken subset
    · rwa [r8]
  dsimp only
  rw [r8]
  refine ⟨?_,by change s8.mem A = _; simp [s8,Config.assign],?_,fun z hz => from_tmp (short hz) low view,?_⟩
  · simpa [s8,s7,Config.assign,Function.update_of_ne (by omega : 2≠A)] using address
  · intro b hB k hK
    have same : payloadAddress s8.mem base b k = payloadAddress c.mem base b k := by
      unfold payloadAddress
      rw [f8.mem _ (by have := slot_odd k; simp [safeOdd]; omega)]
    dsimp only
    rw [same]
    obtain ⟨cap,old⟩ := view b hB k hK
    refine ⟨cap,?_⟩
    by_cases chosen : (b,k) = (bank,K)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj chosen
      change s8.mem A = _
      simp [s8,Config.assign,Finsupp.update_apply,K,X]
    · have distinct : payloadAddress c.mem base b k ≠ A := by
        intro he
        have ⟨be,ke⟩ := unique_field c pages lanes index hb hB allocated he.symm
        exact chosen (Prod.ext be.symm ke.symm)
      have outside : payloadAddress c.mem base b k ∉ tmp := by
        simp [tmp,payloadAddress,payloadLane]
        omega
      rw [f8.mem _ (by simp [distinct,outside]),old,Finsupp.update_apply,if_neg chosen]
  · intro z hz
    have f := all hz
    have rn : (insert A tmp).card = 4 := by
      simp [tmp,show A≠0 by omega,show A≠2 by omega,show A≠4 by omega]
    refine ⟨f.pc.trans (by rw [hpc]),?_,f.input,f.output,f.coins,?_⟩
    · intro i h0 h2 h4 ha
      change i ≠ A at ha
      exact f.mem i (by simp [tmp,h0,h2,h4,ha])
    · simpa [rn] using f.space
