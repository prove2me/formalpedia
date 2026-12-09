-- Prove2me | solution 1 for DynBrooks.shared_bank_write_plan
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:43:07.303984+00:00
-- url     : https://prove2.me/submissions/97af18da-9d58-44c9-8e1b-69e5721d14ee

import Definitions.hex_1a.hex_5e.Def_DynBrooks_SharedBankWritePlan

open DynBrooks

private def keys {w} (cells : (ℕ × ℕ) →₀ BitVec w) (a : ℕ) : Finset ℕ :=
  (cells.support.filter (fun p => p.1=a)).image Prod.snd

private theorem member {w} (cells : (ℕ × ℕ) →₀ BitVec w) (a k : ℕ) :
    k∈keys cells a ↔ cells (a,k)≠0 := by
  simp only [keys,Finset.mem_image,Finset.mem_filter,Finsupp.mem_support_iff]
  constructor
  · rintro ⟨⟨b,j⟩,⟨nz,h1⟩,h2⟩
    change b=a at h1; change j=k at h2; subst b; subst j; exact nz
  · intro h; exact ⟨(a,k),⟨h,rfl⟩,rfl⟩

private theorem changeKeys {w} (cells : (ℕ × ℕ) →₀ BitVec w) (t k a : ℕ) (v : BitVec w) :
    keys (cells.update (t,k) v) a =
      if a=t then if v=0 then (keys cells a).erase k else insert k (keys cells a) else keys cells a := by
  by_cases sel : a=t
  · subst a; rw [if_pos rfl]
    ext j; rw [member,Finsupp.update_apply]
    by_cases zero : v=0 <;> by_cases eq : j=k
    · subst j; rw [if_pos rfl,if_pos zero,zero]; simp
    · rw [if_pos zero,if_neg (by intro h; exact eq (Prod.mk.inj h).2 : (t,j)≠(t,k)),Finset.mem_erase, and_iff_right eq,member]
    · subst j; rw [if_pos rfl,if_neg zero]; exact iff_of_true zero (Finset.mem_insert_self _ _)
    · rw [if_neg zero,if_neg (by intro h; exact eq (Prod.mk.inj h).2 : (t,j)≠(t,k)),Finset.mem_insert,or_iff_right eq,member]
  · rw [if_neg sel]
    ext j; rw [member,member,Finsupp.update_apply,if_neg (by intro h; exact sel (Prod.mk.inj h).1 : (a,j)≠(t,k))]

private def adjust {w} (old v : BitVec w) (z : ℕ) : ℕ :=
  if old=0 then if v=0 then z else z+1 else if v=0 then z-1 else z

private theorem cardinal {α} [DecidableEq α] {w} (S : Finset α) (x : α) (old v : BitVec w)
    (mem : x∈S ↔ old≠0) : (if v=0 then S.erase x else insert x S).card=adjust old v S.card := by
  by_cases ho : old=0 <;> by_cases hv : v=0
  · have out : x∉S := fun h => mem.mp h ho
    rw [if_pos hv,Finset.erase_eq_of_notMem out,adjust,if_pos ho,if_pos hv]
  · have out : x∉S := fun h => mem.mp h ho
    rw [if_neg hv,Finset.card_insert_of_notMem out,adjust,if_pos ho,if_neg hv]
  · rw [if_pos hv,Finset.card_erase_of_mem (mem.mpr ho),adjust,if_neg ho,if_pos hv]
  · rw [if_neg hv,Finset.insert_eq_of_mem (mem.mpr ho),adjust,if_neg ho,if_neg hv]

private theorem counts {w} (cells : (ℕ × ℕ) →₀ BitVec w) (b k : ℕ) (v : BitVec w) :
    (cells.update (b,k) v).support.card=adjust (cells (b,k)) v cells.support.card ∧
    ∀ a, bankPopulation (cells.update (b,k) v) a=if a=b then adjust (cells (b,k)) v (bankPopulation cells a) else bankPopulation cells a := by
  constructor
  · have supp : (cells.update (b,k) v).support=if v=0 then cells.support.erase (b,k) else insert (b,k) cells.support := Finsupp.support_update cells (b,k) v
    rw [supp]; exact cardinal _ _ _ _ Finsupp.mem_support_iff
  · intro a
    change (keys (cells.update (b,k) v) a).card=_
    rw [changeKeys]
    by_cases hh : a=b
    · subst a; rw [if_pos rfl,if_pos rfl]; exact cardinal _ _ _ _ (member cells b k)
    · rw [if_neg hh,if_neg hh]; rfl

private theorem fitUpdate {w B b k : ℕ} (cells : (ℕ × ℕ) →₀ BitVec w) (v : BitVec w)
    (old : ∀ a∈cells.support, a.1<B ∧ a.2<2^w) (hb : b<B) (hk : k<2^w) :
    ∀ a∈(cells.update (b,k) v).support, a.1<B ∧ a.2<2^w := by
  intro a ha
  by_cases eq : a=(b,k)
  · subst a; exact ⟨hb,hk⟩
  · apply old
    exact Finsupp.mem_support_iff.mpr (by simpa only [Finsupp.update_apply,if_neg eq] using Finsupp.mem_support_iff.mp ha)

private def buckets {w} (cells : (ℕ × ℕ) →₀ BitVec w) : Finset ℕ := cells.support.image (fun a => directorySlot a.2)

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem slot_half (k : ℕ) : directorySlot k / 2=k / 2 := by
  calc
    _ = (k ||| 1) >>> 1 := by simp [directorySlot,Nat.shiftRight_eq_div_pow]
    _ = (k >>> 1) ||| (1 >>> 1) := Nat.shiftRight_or_distrib
    _ = _ := by simp [Nat.shiftRight_eq_div_pow]

private theorem slotPair {q : ℕ} (h : q%2=1) (k : ℕ) : directorySlot k=q ↔ k=2*(q/2) ∨ k=2*(q/2)+1 := by
  have := slot_odd k; have := slot_half k; omega

private theorem occupied {w B} (cells : (ℕ × ℕ) →₀ BitVec w) (q : ℕ) (odd : q%2=1)
    (bounds : ∀ a∈cells.support,a.1<B ∧ a.2<2^w) : bankPageOccupied B cells q=true ↔ q∈buckets cells := by
  simp only [bankPageOccupied,List.any_eq_true,List.mem_range,decide_eq_true_eq,buckets,Finset.mem_image]
  constructor
  · rintro ⟨b,_,h|h⟩
    · exact ⟨(b,2*(q/2)),Finsupp.mem_support_iff.mpr h,(slotPair odd _).mpr (Or.inl rfl)⟩
    · exact ⟨(b,2*(q/2)+1),Finsupp.mem_support_iff.mpr h,(slotPair odd _).mpr (Or.inr rfl)⟩
  · rintro ⟨⟨b,k⟩,hm,hq⟩
    obtain ⟨bound,_⟩ := bounds _ hm
    have vz := Finsupp.mem_support_iff.mp hm
    rcases (slotPair odd k).mp hq with he|ho
    · exact ⟨b,bound,Or.inl (he ▸ vz)⟩
    · exact ⟨b,bound,Or.inr (ho ▸ vz)⟩

private theorem outsideBucket {w b k q} (cells : (ℕ × ℕ) →₀ BitVec w) (v : BitVec w) (other : q≠directorySlot k) :
    q∈buckets (cells.update (b,k) v) ↔ q∈buckets cells := by
  simp only [buckets,Finset.mem_image,Finsupp.mem_support_iff]
  constructor <;> rintro ⟨a,h,ha⟩
  all_goals
    have ne : a≠(b,k) := by rintro rfl; exact other ha.symm
    refine ⟨a,?_,ha⟩
  · simpa only [Finsupp.update_apply,if_neg ne] using h
  · simpa only [Finsupp.update_apply,if_neg ne] using h

private theorem bucketEdit {w B b k : ℕ} (cells : (ℕ × ℕ) →₀ BitVec w) (v : BitVec w)
    (bounds : ∀ a∈(cells.update (b,k) v).support,a.1<B ∧ a.2<2^w) :
    let next := cells.update (b,k) v
    let q := directorySlot k
    buckets next=if bankPageOccupied B next q then insert q (buckets cells) else (buckets cells).erase q := by
  let n := cells.update (b,k) v
  let q := directorySlot k
  have iff := occupied n q (slot_odd k) bounds
  change buckets n=if bankPageOccupied B n q then insert q (buckets cells) else (buckets cells).erase q
  by_cases used : bankPageOccupied B n q=true
  · rw [if_pos used]; ext u
    by_cases same : u=q
    · subst u; exact iff_of_true (iff.mp used) (Finset.mem_insert_self _ _)
    · rw [Finset.mem_insert,or_iff_right same]; exact outsideBucket cells v same
  · rw [if_neg used]; ext u
    by_cases same : u=q
    · subst u; exact iff_of_false (fun h => used (iff.mpr h)) (Finset.notMem_erase _ _)
    · rw [Finset.mem_erase,and_iff_right same]; exact outsideBucket cells v same

private theorem liveOdd {w} {cells : (ℕ × ℕ) →₀ BitVec w} {pages : List ℕ} (live : LiveDirectoryPages cells pages) :
    ∀ q∈pages,q%2=1 := by
  intro q hq
  have mem := List.mem_toFinset.mpr hq
  rw [live.2] at mem
  obtain ⟨a,_,eq⟩ := Finset.mem_image.mp mem
  exact eq ▸ slot_odd a.2

private theorem lastRead (pages : List ℕ) {q : ℕ} (h : q∈pages) :
    pages[pages.length-1]?=some ((pages[pages.length-1]?).getD 0) := by
  have idx := List.idxOf_lt_length_of_mem h
  have pos : pages.length-1<pages.length := by omega
  rw [List.getElem?_eq_getElem pos]; rfl

private theorem livePlan {w B b k} (close : PackedPageReclamationSpec) (cells : (ℕ × ℕ) →₀ BitVec w)
    (pages : List ℕ) (v : BitVec w) (live : LiveDirectoryPages cells pages)
    (bounds : ∀ a∈(cells.update (b,k) v).support,a.1<B ∧ a.2<2^w) :
    LiveDirectoryPages (cells.update (b,k) v) (afterBankPages B cells pages b k v) := by
  let n := cells.update (b,k) v
  let q := directorySlot k
  let moved := (pages[pages.length-1]?).getD 0
  have old : pages.toFinset=buckets cells := live.2
  have upd := bucketEdit cells v bounds
  change buckets n=if bankPageOccupied B n q then insert q (buckets cells) else (buckets cells).erase q at upd
  rw [← old] at upd
  dsimp only [afterBankPages]
  change LiveDirectoryPages n (if q∈pages then if bankPageOccupied B n q then pages else compactPageOrder pages (pages.idxOf q) moved
    else if bankPageOccupied B n q then pages++[q] else pages)
  by_cases here : q∈pages <;> by_cases remains : bankPageOccupied B n q=true
  · rw [if_pos here,if_pos remains]; rw [if_pos remains,Finset.insert_eq_of_mem (List.mem_toFinset.mpr here)] at upd
    exact ⟨live.1,upd.symm⟩
  · rw [if_pos here,if_neg remains]; rw [if_neg remains] at upd
    obtain ⟨nd,eq,_⟩ := close.1 pages (pages.idxOf q) q moved live.1 (List.getElem?_idxOf here) (lastRead pages here)
    exact ⟨nd,eq.trans upd.symm⟩
  · rw [if_neg here,if_pos remains]; rw [if_pos remains] at upd
    refine ⟨?_,?_⟩
    · apply List.nodup_append.mpr
      refine ⟨live.1,by simp,?_⟩
      intro a ha z hz eq
      have zq := List.mem_singleton.mp hz
      exact here ((eq.trans zq) ▸ ha)
    · change (pages++[q]).toFinset=buckets n
      simpa using upd.symm
  · rw [if_neg here,if_neg remains]; rw [if_neg remains,Finset.erase_eq_of_notMem (by simpa using here)] at upd
    exact ⟨live.1,upd.symm⟩
private theorem other_cell {w} (cells : (ℕ × ℕ) →₀ BitVec w) (target k bank q : ℕ) (v : BitVec w)
    (odd : q%2=1) (other : bank≠target ∨ q≠directorySlot k) :
    bankPageMinimum (cells.update (target,k) v) bank q=bankPageMinimum cells bank q := by
  have so := slot_odd k
  have sh := slot_half k
  have neq (p : ℕ) (hp : p<2) : (bank,2*(q/2)+p) ≠ (target,k) := by
    intro eq
    have bh := congrArg Prod.fst eq
    have kh := congrArg Prod.snd eq
    change bank=target at bh
    change 2*(q/2)+p=k at kh
    rcases other with out|out
    · exact out bh
    · apply out; omega
  have a : (bank,2*(q/2)) ≠ (target,k) := by simpa using neq 0 (by decide)
  have b := neq 1 (by decide)
  simp only [bankPageMinimum,Finsupp.update_apply,if_neg a,if_neg b]

private theorem absentSame {w b k} (cells : (ℕ × ℕ) →₀ BitVec w) (pages : List ℕ) (v : BitVec w) (a : ℕ)
    (odd : ∀q∈pages,q%2=1) (out : directorySlot k∉pages) :
    sharedRowKeys (cells.update (b,k) v) pages a=sharedRowKeys cells pages a := by
  funext j
  by_cases zero : j=0
  · simp [sharedRowKeys,zero]
  · cases hr : pages[j-1]? with
    | none => simp [sharedRowKeys,zero,hr]
    | some q =>
      simp only [sharedRowKeys,if_neg zero,hr]
      have hm := List.mem_of_getElem? hr
      exact other_cell _ _ _ _ _ _ (odd _ hm) (Or.inr (by rintro rfl; exact out hm))

private theorem tourPlan {w B b k a} (rows : SharedPageTournamentSpec) (cells : (ℕ × ℕ) →₀ BitVec w)
    (pages : List ℕ) (v : BitVec w) (cache : ℕ → ℕ → ℕ) (live : LiveDirectoryPages cells pages)
    (good : TournamentValid pages.length (sharedRowKeys cells pages a) (cache a)) :
    let next := cells.update (b,k) v
    let pp := afterBankPages B cells pages b k v
    TournamentValid pp.length (sharedRowKeys next pp a) (afterBankCache B cells pages cache b k v a) := by
  let n := cells.update (b,k) v
  let q := directorySlot k
  let r := pages.idxOf q
  let moved := (pages[pages.length-1]?).getD 0
  let ks := sharedRowKeys n pages a
  let mid := if a=b then refreshTournament pages.length ks (cache a) (r+1) else cache a
  by_cases found : directorySlot k∈pages
  · have fetch : pages[r]?=some q := List.getElem?_idxOf found
    have edit : TournamentValid pages.length ks mid := rows.2.1 w cells pages b k r a v (cache a) live.1 (liveOdd live) fetch good
    by_cases still : bankPageOccupied B (cells.update (b,k) v) (directorySlot k)=true
    · simpa only [afterBankPages,afterBankCache,if_pos found,if_pos still] using edit
    · have h := rows.2.2.2 w n pages r moved a mid (List.idxOf_lt_length_of_mem found) (lastRead pages found) edit
      have len : (compactPageOrder pages r moved).length=pages.length-1 := by simp [compactPageOrder]
      rw [←len] at h
      simpa only [afterBankPages,afterBankCache,if_pos found,if_neg still] using h
  · have ss : ks=sharedRowKeys cells pages a := absentSame cells pages v a (liveOdd live) found
    have g : TournamentValid pages.length ks (cache a) := ss ▸ good
    by_cases still : bankPageOccupied B (cells.update (b,k) v) (directorySlot k)=true
    · have h := rows.2.2.1 w n pages a q (cache a) g
      simpa only [afterBankPages,afterBankCache,if_neg found,if_pos still,List.length_append,List.length_singleton] using h
    · simpa only [afterBankPages,afterBankCache,if_neg found,if_neg still] using g

private theorem boundedRow {w} (cells : (ℕ × ℕ) →₀ BitVec w) (pages : List ℕ) (a j : ℕ) (hw : 0<w)
    (live : LiveDirectoryPages cells pages) (bounds : ∀ x∈cells.support,x.2<2^w) :
    sharedRowKeys cells pages a j<2^w := by
  have maxed : 2^w-1<2^w := by have := Nat.two_pow_pos w; omega
  by_cases j0 : j=0
  · simp only [sharedRowKeys,if_pos j0]; exact maxed
  · cases find : pages[j-1]? with
    | none => simp only [sharedRowKeys,if_neg j0,find]; exact maxed
    | some q =>
      have mem := List.mem_toFinset.mpr (List.mem_of_getElem? find)
      rw [live.2] at mem
      obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp mem
      have xlt := bounds x hx
      have val : (BitVec.ofNat w x.2 ||| 1).toNat=q := by simp [←eq,directorySlot,BitVec.toNat_one hw,Nat.mod_eq_of_lt xlt]
      have bound : q<2^w := by rw [←val]; exact (BitVec.ofNat w x.2 ||| 1).toNat_lt_twoPow_of_le le_rfl
      have odd := liveOdd live q (List.mem_of_getElem? find)
      simp only [sharedRowKeys,if_neg j0,find,bankPageMinimum]
      split <;> (try omega); split <;> omega

theorem solution (hrows : SharedPageTournamentSpec) (hclose : PackedPageReclamationSpec) : SharedBankWritePlanSpec := by
  intro R B w cells m st b k v hb hk hw
  let n := cells.update (b,k) v
  let pages := afterBankPages B cells st.pages b k v
  let cache := afterBankCache B cells st.pages st.cache b k v
  have fit : ∀ a∈n.support,a.1<B ∧ a.2<2^w := fitUpdate cells v st.keysFit hb hk
  have live : LiveDirectoryPages n pages := livePlan hclose cells st.pages v st.live fit
  have valid (a : ℕ) (ha : a<B) : TournamentValid pages.length (sharedRowKeys n pages a) (cache a) :=
    tourPlan hrows cells st.pages v st.cache st.live (st.valid a ha)
  have bounded (a : ℕ) (ha : a<B) (j : ℕ) (pos : 0<j) (small : j≤pages.length) :
      sharedRowKeys n pages a j<2^w ∧ cache a j<2^w := by
    have key := boundedRow n pages a j hw live (fun x hx => (fit x hx).2)
    refine ⟨key,?_⟩
    rw [valid a ha j pos small]
    exact (min_le_left _ _).trans_lt key
  obtain ⟨z,card⟩ := counts cells b k v
  refine ⟨z,card,occupied n _ (slot_odd k) fit,live,valid,bounded,?_⟩
  intro m' cap size header counts' dir arena
  exact ⟨{pages:=pages,cache:=cache,live:=live,keysFit:=fit,capacity:=cap,valid:=valid,bounded:=bounded,
          sizeWord:=size,pageWord:=header,counts:=counts',directory:=dir,arena:=arena},rfl,rfl⟩
