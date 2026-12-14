-- Prove2me | solution 1 for WalkingCat.q54_minimal_z_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T06:29:30.678436+00:00
-- url     : https://prove2.me/submissions/e4683ce1-15ef-448b-a869-c4cbafb3af77

import Mathlib
import Definitions.hex_85.hex_b1.Def_BBCode_Setting
import Definitions.hex_00.hex_07.Def_WalkingCat_Codes

namespace WalkCertificate

inductive Tree where
  | z
  | d (checks : List Nat)
  | p (check : Nat) (steps : List Tree)

def eligible (row : Nat → List Nat) (blocked k : Nat) : List Nat :=
  (row k).filter (fun q => !(blocked.testBit q))

def availableMask (mask banned : Nat) : Nat := mask ^^^ (mask &&& banned)

def checkDisjoint (masks : Nat → Nat) (blocked : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | used, r :: rs =>
    let remain := availableMask (masks r) blocked
    (used &&& remain) == 0 && checkDisjoint masks blocked (used ||| remain) rs

def checkBranches {α : Type} (test : Nat → Nat → α → Bool) :
    List Nat → List α → Nat → Bool
  | [], [], _ => true
  | q :: qs, c :: cs, blocked =>
    let banned := blocked ||| (1 <<< q)
    test q banned c && checkBranches test qs cs banned
  | _, _, _ => false

def check (rows : Nat → List Nat) (masks syndrome logical : Nat → Nat) :
    Nat → Nat → Nat → Nat → Tree → Bool
  | 0, s, l, _, _ => s != 0 || l == 0
  | fuel+1, s, l, blocked, t =>
    match t with
    | .z => s == 0 && l == 0
    | .d rs =>
      decide (fuel + 1 < rs.length) &&
        rs.all (fun r => s.testBit r) &&
        checkDisjoint masks blocked 0 rs
    | .p r ts =>
      s.testBit r && checkBranches
        (fun q banned c => check rows masks syndrome logical fuel
          (s ^^^ syndrome q) (l ^^^ logical q) banned c)
        (eligible rows blocked r) ts blocked

end WalkCertificate

namespace WalkCertificate

local instance : Std.Associative Nat.xor := ⟨Nat.xor_assoc⟩
local instance : Std.Commutative Nat.xor := ⟨Nat.xor_comm⟩

def foldBits (f : Nat → Nat) (s : Finset Nat) : Nat := s.fold Nat.xor 0 f

@[simp] theorem foldBits_empty (f : Nat → Nat) : foldBits f ∅ = 0 := rfl

theorem foldBits_insert {f : Nat → Nat} {s : Finset Nat} {q : Nat} (h : q ∉ s) :
    foldBits f (insert q s) = foldBits f s ^^^ f q := by
  rw [foldBits, Finset.fold_insert h, Nat.xor_comm]
  rfl

theorem foldBits_split {f : Nat → Nat} {u t : Finset Nat} (h : u ⊆ t) :
    foldBits f u ^^^ foldBits f (t \ u) = foldBits f t := by
  have hd : Disjoint u (t \ u) := Finset.disjoint_sdiff
  have he : u.disjUnion (t \ u) hd = t := by
    ext i
    simp only [Finset.mem_disjUnion, Finset.mem_sdiff]
    exact ⟨fun k => k.elim (fun hi => h hi) And.left,
      fun ht => if hu : i ∈ u then Or.inl hu else Or.inr ⟨ht, hu⟩⟩
  have hf := @Finset.fold_disjUnion Nat Nat Nat.xor _ _ f u (t \ u) 0 0 hd
  rw [he] at hf
  simpa [foldBits, show Nat.xor 0 0 = 0 by rfl] using hf.symm

theorem bitZeroOfAll {f : Nat → Nat} {s : Finset Nat} {r : Nat}
    (h : ∀ q ∈ s, (f q).testBit r = false) : (foldBits f s).testBit r = false := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [foldBits_insert ha, Nat.testBit_xor,
      h a (Finset.mem_insert_self _ _),
      ih (fun q hq => h q (Finset.mem_insert_of_mem hq))]
    rfl

theorem oddHit {rows : Nat → List Nat} {syn : Nat → Nat} {u t : Finset Nat} {r b : Nat}
    (hm : ∀ q ∈ t, ∀ r, q ∈ rows r ↔ (syn q).testBit r = true)
    (hu : u ⊆ t) (hp : (foldBits syn u).testBit r = true) (hs : foldBits syn t = 0)
    (hb : ∀ q ∈ t \ u, b.testBit q = false) :
    ∃ q ∈ eligible rows b r, q ∈ t \ u := by
  by_contra h
  push_neg at h
  have hn : ∀ q ∈ t \ u, (syn q).testBit r = false := by
    intro q hq
    cases hbit : (syn q).testBit r
    · rfl
    · have hr : q ∈ rows r := (hm q (Finset.mem_sdiff.mp hq).1 r).mpr hbit
      have hh : q ∈ eligible rows b r := by simp [eligible, hr, hb q hq]
      exact (h q hh hq).elim
  have he := congrArg (fun x => Nat.testBit x r) (foldBits_split (f := syn) hu)
  rw [Nat.testBit_xor, hp, bitZeroOfAll hn, hs] at he
  simp at he

theorem mem_available {row : List Nat} {m b q : Nat}
    (hm : (m.testBit q = true) ↔ q ∈ row) :
    (availableMask m b).testBit q = true ↔ q ∈ row.filter (fun j => !(b.testBit j)) := by
  rw [availableMask, Nat.testBit_xor, Nat.testBit_and, List.mem_filter, ← hm]
  cases m.testBit q <;> cases b.testBit q <;> decide

theorem packedAvoid {masks : Nat → Nat} {blocked used q : Nat} {rs : List Nat}
    (h : checkDisjoint masks blocked used rs = true)
    (hq : used.testBit q = true) :
    ∀ r ∈ rs, (availableMask (masks r) blocked).testBit q = false := by
  induction rs generalizing used with
  | nil => simp
  | cons r rs ih =>
    have hh : (used &&& availableMask (masks r) blocked) = 0 ∧
      checkDisjoint masks blocked (used ||| availableMask (masks r) blocked) rs = true := by
      simpa only [checkDisjoint, Bool.and_eq_true, beq_iff_eq] using h
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · have h0 := congrArg (fun n => Nat.testBit n q) hh.1
      simpa [Nat.testBit_and, hq] using h0
    · exact ih hh.2 (by simp [Nat.testBit_or, hq]) v hv

theorem countGroups {R : Finset Nat} {rows : Nat → List Nat} {masks : Nat → Nat}
    {blocked used : Nat} {rs : List Nat}
    (hm : ∀ q ∈ R, ∀ r, (masks r).testBit q = true ↔ q ∈ rows r)
    (hc : checkDisjoint masks blocked used rs = true)
    (h : ∀ r ∈ rs, ∃ q ∈ eligible rows blocked r, q ∈ R) : rs.length ≤ R.card := by
  induction rs generalizing R used with
  | nil => simp
  | cons r rs ih =>
    have hc' : checkDisjoint masks blocked (used ||| availableMask (masks r) blocked) rs = true := by
      exact (by simpa only [checkDisjoint, Bool.and_eq_true] using hc : _ ∧ _).2
    obtain ⟨q, hq, hRq⟩ := h r List.mem_cons_self
    have hbit : (used ||| availableMask (masks r) blocked).testBit q = true := by
      rw [Nat.testBit_or, (mem_available (hm q hRq r)).mpr hq]
      simp
    have hp : ∀ l ∈ rs, ∃ j ∈ eligible rows blocked l, j ∈ R.erase q := by
      intro l hl
      obtain ⟨j, hj, hRj⟩ := h l (List.mem_cons_of_mem _ hl)
      refine ⟨j, hj, Finset.mem_erase.mpr ⟨?_, hRj⟩⟩
      rintro rfl
      have no := packedAvoid hc' hbit l hl
      rw [(mem_available (hm j hRj l)).mpr hj] at no
      contradiction
    have hB := ih (fun j hj => hm j (Finset.mem_of_mem_erase hj)) hc' hp
    have hN := Finset.card_erase_lt_of_mem hRq
    simp only [List.length_cons]
    omega

theorem branchesSound {α : Type} {test : Nat → Nat → α → Bool}
    {qs : List Nat} {cs : List α} {b : Nat} {R : Finset Nat}
    (hc : checkBranches test qs cs b = true)
    (hR : ∀ j ∈ R, b.testBit j = false)
    (hex : ∃ j ∈ qs, j ∈ R) :
    ∃ q ∈ R, ∃ c b', test q b' c = true ∧
      (∀ j ∈ R.erase q, b'.testBit j = false) := by
  induction qs generalizing cs b with
  | nil => simp at hex
  | cons q qs ih =>
    cases cs with
    | nil => simp [checkBranches] at hc
    | cons c cs =>
      simp only [checkBranches, Bool.and_eq_true] at hc
      have hb' (j : Nat) (hj : j ∈ R) (hne : j ≠ q) :
          (b ||| (1 <<< q)).testBit j = false := by
        rw [Nat.testBit_or, hR j hj, Bool.false_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        simp [Ne.symm hne]
      by_cases hq : q ∈ R
      · refine ⟨q, hq, c, b ||| (1 <<< q), hc.1, ?_⟩
        intro j hj
        obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hj
        exact hb' j hm hn
      · apply ih hc.2 (fun j hj => hb' j hj (fun e => hq (e ▸ hj)))
        obtain ⟨j, hj, hjR⟩ := hex
        exact ⟨j, (List.mem_cons.mp hj).resolve_left (fun e => hq (e ▸ hjR)), hjR⟩

def IsBad (syn log : Nat → Nat) (S : Finset Nat) :=
  foldBits syn S = 0 ∧ foldBits log S ≠ 0

theorem checkSound {rows : Nat → List Nat} {masks syn log : Nat → Nat} {t : Finset Nat}
    (hm : ∀ q ∈ t, ∀ r, q ∈ rows r ↔ (syn q).testBit r = true)
    (hmasks : ∀ q ∈ t, ∀ r, (masks r).testBit q = true ↔ q ∈ rows r)
    (hbad : IsBad syn log t)
    (hmin : ∀ s ⊂ t, ¬ IsBad syn log s)
    (fuel : Nat) :
    ∀ (u : Finset Nat) (b : Nat) (tree : Tree),
      u ⊆ t → u.Nonempty → (t \ u).card ≤ fuel →
      (∀ q ∈ t \ u, b.testBit q = false) →
      check rows masks syn log fuel (foldBits syn u) (foldBits log u) b tree = false := by
  have noZero (u : Finset Nat) (hu : u ⊆ t) (hne : u.Nonempty) :
      foldBits syn u = 0 → foldBits log u = 0 → False := by
    intro hs hl
    obtain ⟨q, hq⟩ := hne
    have hlt : (t \ u) ⊂ t := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.sdiff_subset, ?_⟩
      intro eq
      have hh : q ∈ t \ u := by rw [eq]; exact hu hq
      exact (Finset.mem_sdiff.mp hh).2 hq
    apply hmin (t \ u) hlt
    obtain ⟨hbs, hbl⟩ := hbad
    have eS := foldBits_split (f := syn) hu
    have eL := foldBits_split (f := log) hu
    rw [hs, Nat.zero_xor, hbs] at eS
    rw [hl, Nat.zero_xor] at eL
    exact ⟨eS, eL ▸ hbl⟩
  induction fuel with
  | zero =>
    intro u b tree hu hne hcard hb
    have he : u = t := by
      apply Finset.eq_of_subset_of_card_le hu
      have hh := Finset.card_sdiff_add_card_eq_card hu
      omega
    subst u
    simp [check, hbad.1, hbad.2]
  | succ fuel ih =>
    intro u b tree hu hne hcard hb
    apply Bool.eq_false_iff.mpr
    intro hc
    cases tree with
    | z =>
      simp only [check, Bool.and_eq_true, beq_iff_eq] at hc
      exact noZero u hu hne hc.1 hc.2
    | d rs =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
      have hB := countGroups (R := t \ u) (rows := rows)
        (fun q hq => hmasks q (Finset.mem_sdiff.mp hq).1) hc.2 fun r hr =>
          oddHit hm hu ((List.all_eq_true.mp hc.1.2) r hr) hbad.1 hb
      omega
    | p r cs =>
      simp only [check, Bool.and_eq_true] at hc
      obtain ⟨q, hq, c, b', hcheck, hb'⟩ := branchesSound hc.2 hb (oddHit hm hu hc.1 hbad.1 hb)
      have hq' := Finset.mem_sdiff.mp hq
      have hsubset : insert q u ⊆ t := Finset.insert_subset hq'.1 hu
      have hrest : t \ insert q u = (t \ u).erase q := by
        ext j
        simp [Finset.mem_sdiff, Finset.mem_erase, and_assoc, and_left_comm]
      have hcd : (t \ insert q u).card ≤ fuel := by
        rw [hrest, Finset.card_erase_of_mem hq]
        omega
      have hf := ih (insert q u) b' c hsubset (Finset.insert_nonempty _ _) hcd (hrest ▸ hb')
      rw [foldBits_insert hq'.2, foldBits_insert hq'.2, hcheck] at hf
      contradiction

end WalkCertificate

namespace WalkCertificate

theorem checkRootSound {rows : Nat → List Nat} {masks syn log : Nat → Nat} {t : Finset Nat}
    (hm : ∀ q ∈ t, ∀ r, q ∈ rows r ↔ (syn q).testBit r = true)
    (hmasks : ∀ q ∈ t, ∀ r, (masks r).testBit q = true ↔ q ∈ rows r)
    (hbad : IsBad syn log t) (hmin : ∀ s ⊂ t, ¬ IsBad syn log s)
    {q fuel : Nat} (hq : q ∈ t) (hcard : t.card ≤ fuel + 1) (tree : Tree)
    (hcheck : check rows masks syn log fuel (syn q) (log q) (1 <<< q) tree = true) : False := by
  have hsub : ({q} : Finset Nat) ⊆ t := Finset.singleton_subset_iff.mpr hq
  have hc : (t \ {q}).card ≤ fuel := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_singleton]
    omega
  have hb (j : Nat) (hj : j ∈ t \ {q}) : (1 <<< q).testBit j = false := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    have hn : j ≠ q := by simpa using (Finset.mem_sdiff.mp hj).2
    simp [Ne.symm hn]
  have hf := checkSound hm hmasks hbad hmin fuel {q} (1 <<< q) tree
    hsub (Finset.singleton_nonempty _) hc hb
  have hSyn : foldBits syn {q} = syn q := by
    change Nat.xor (syn q) 0 = syn q
    exact Nat.xor_zero _
  have hLog : foldBits log {q} = log q := by
    change Nat.xor (log q) 0 = log q
    exact Nat.xor_zero _
  rw [hSyn, hLog] at hf
  rw [hcheck] at hf
  contradiction

end WalkCertificate

namespace WalkCertificate

def pickParity (picks : List Nat) (v : Nat) : Bool :=
  picks.foldr (fun j u => v.testBit j ^^ u) false

@[simp] theorem pickParity_zero (p : List Nat) : pickParity p 0 = false := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    change (Nat.testBit 0 r ^^ pickParity rs 0) = false
    simp [ih]

theorem pickParity_xor (p : List Nat) (a b : Nat) :
    pickParity p (a ^^^ b) = (pickParity p a ^^ pickParity p b) := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    change ((a ^^^ b).testBit r ^^ pickParity rs (a ^^^ b)) =
      ((a.testBit r ^^ pickParity rs a) ^^ (b.testBit r ^^ pickParity rs b))
    rw [Nat.testBit_xor, ih]
    cases a.testBit r <;> cases b.testBit r <;>
      cases pickParity rs a <;> cases pickParity rs b <;> rfl

theorem parityTransfer {q f : Nat → Nat} {U : Finset Nat} {r : Nat} {p : List Nat}
    (he : ∀ i ∈ U, (f i).testBit r = pickParity p (q i)) :
    (foldBits f U).testBit r = pickParity p (foldBits q U) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert i U hi ih =>
    rw [foldBits_insert hi, foldBits_insert hi, Nat.testBit_xor, pickParity_xor,
      he i (Finset.mem_insert_self _ _), ih (fun j hj => he j (Finset.mem_insert_of_mem hj))]

theorem zeroEquivalent {n c : Nat} (base full : Nat → Nat) (picks : Nat → List Nat)
    (bound : ∀ q : Fin n, base q.val < 2 ^ c)
    (lookup : ∀ q : Fin n, ∀ r, (full q.val).testBit r = pickParity (picks r) (base q.val))
    (hprefix : ∀ r : Fin c, picks r.val = [r.val])
    (U : Finset Nat) (hu : ∀ q ∈ U, q < n) :
    foldBits full U = 0 ↔ foldBits base U = 0 := by
  have hh (r : Nat) := parityTransfer (q := base) (f := full) (U := U) (r := r) (p := picks r)
    fun j h => lookup ⟨j, hu j h⟩ r
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < c
    · have h' := hh r
      rw [h, show picks r = [r] from hprefix ⟨r, hr⟩] at h'
      simpa [pickParity] using h'.symm
    · simp only [Nat.zero_testBit]
      exact bitZeroOfAll (fun q hq => Nat.testBit_lt_two_pow
        ((bound ⟨q, hu q hq⟩).trans_le (Nat.pow_le_pow_right (by decide) (by omega))))
  · intro h
    apply Nat.eq_of_testBit_eq
    intro r
    rw [hh r, h, pickParity_zero]
    simp

end WalkCertificate

namespace WalkCertificate

def gatherBits (is : List Nat) (f : Nat → Bool) : Nat :=
  is.foldr (fun q a => if f q then (1 <<< q) ||| a else a) 0

theorem gatherBits_test {is : List Nat} {f : Nat → Bool} {i : Nat} :
    (gatherBits is f).testBit i = true ↔ i ∈ is ∧ f i = true := by
  induction is with
  | nil => simp [gatherBits]
  | cons j js ih =>
    change (if f j then (1 <<< j) ||| gatherBits js f else gatherBits js f).testBit i = true ↔ _
    by_cases hj : i = j
    · subst j
      cases h : f i
      · simp [h, ih]
      · simp [h, Nat.shiftLeft_eq, Nat.testBit_two_pow]
    · have hh : (1 <<< j).testBit i = false := by
        simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, Ne.symm hj]
      cases h : f j <;> simp [h, Nat.testBit_or, hh, ih, hj]

end WalkCertificate

namespace BBCode

open Matrix

private def negGrp (l m : ℕ) : Grp l m ≃ Grp l m where
  toFun x := -x
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg

private def dualQubit (l m : ℕ) : Qubit l m ≃ Qubit l m :=
  (Equiv.sumCongr (negGrp l m) (negGrp l m)).trans (Equiv.sumComm _ _)

private theorem dualQubit_involutive {l m : ℕ} : Function.Involutive (dualQubit l m) := by
  intro q
  rcases q with x | x <;> simp [dualQubit, negGrp]

private theorem hz_from_hx {l m : ℕ} (A B : Poly l m) :
    (HX A B).submatrix (negGrp l m) (dualQubit l m) = HZ A B := by
  ext g q
  rcases q with x | x <;>
    simp [HX, HZ, circulant, Matrix.submatrix, dualQubit, negGrp, sub_eq_add_neg, add_comm]

private theorem hx_from_hz {l m : ℕ} (A B : Poly l m) :
    (HZ A B).submatrix (negGrp l m) (dualQubit l m) = HX A B := by
  rw [← hz_from_hx A B]
  ext g q
  simp only [Matrix.submatrix_apply, (dualQubit_involutive q)]
  change HX A B (-(-g)) q = HX A B g q
  rw [neg_neg]

private theorem ker_equiv {R R' C C' : Type} [Fintype C] [Fintype C'] (M : Matrix R C (ZMod 2))
    (er : R' ≃ R) (ec : C' ≃ C) (v : C → ZMod 2) :
    (M.submatrix er ec) *ᵥ (v ∘ ec) = (M *ᵥ v) ∘ er := by
  funext i
  exact ec.sum_comp (fun j => M (er i) j * v j)

private theorem rows_equiv {R R' C C' : Type} (M : Matrix R C (ZMod 2))
    (er : R' ≃ R) (ec : C' ≃ C) :
    rowSpace (M.submatrix er ec) =
      (rowSpace M).map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) ec).toLinearMap := by
  rw [rowSpace, rowSpace, Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨M (er i), ⟨er i, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨i, rfl⟩, rfl⟩
    refine ⟨er.symm i, ?_⟩
    funext j
    change M (er (er.symm i)) (ec j) = M i (ec j)
    rw [er.apply_symm_apply]

private theorem dual_logical {l m : ℕ} [NeZero l] [NeZero m] (A B : Poly l m)
    (v : Qubit l m → ZMod 2) (hv : IsXLogical A B v) :
    IsZLogical A B (v ∘ dualQubit l m) := by
  obtain ⟨hker, hrow⟩ := hv
  constructor
  · rw [← hx_from_hz A B, ker_equiv, hker]
    rfl
  · rw [← hz_from_hx A B, rows_equiv]
    rintro ⟨w, hw, he⟩
    apply hrow
    have he' : w = v := (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (dualQubit l m)).injective he
    exact he' ▸ hw

private theorem weight_equiv {C C' : Type} [Fintype C] [Fintype C'] (ec : C' ≃ C) (v : C → ZMod 2) :
    weight (v ∘ ec) = weight v := by
  classical
  simp only [weight, Finset.card_eq_sum_ones, Finset.sum_filter, Function.comp_apply]
  exact ec.sum_comp (fun x => if v x ≠ 0 then 1 else 0)

end BBCode

namespace BBCode

open Matrix

private def shiftEquiv {G : Type} [AddGroup G] (g : G) : G ≃ G where
  toFun x := x + g
  invFun x := x - g
  left_inv := fun _ => add_sub_cancel_right _ _
  right_inv := fun _ => sub_add_cancel _ _

private def shiftQubit {l m : ℕ} (g : Grp l m) : Qubit l m ≃ Qubit l m :=
  Equiv.sumCongr (shiftEquiv g) (shiftEquiv g)

private theorem hx_shift {l m : ℕ} (A B : Poly l m) (g : Grp l m) :
    (HX A B).submatrix (shiftEquiv g) (shiftQubit g) = HX A B := by
  ext i q
  rcases q with a | b <;>
    simp [HX, circulant, Matrix.submatrix, shiftEquiv, shiftQubit, add_sub_add_right_eq_sub]

private theorem hz_shift {l m : ℕ} (A B : Poly l m) (g : Grp l m) :
    (HZ A B).submatrix (shiftEquiv g) (shiftQubit g) = HZ A B := by
  ext i q
  rcases q with a | b <;>
    simp [HZ, circulant, Matrix.submatrix, shiftEquiv, shiftQubit, add_sub_add_right_eq_sub]

private theorem shift_logical {l m : ℕ} [NeZero l] [NeZero m] (A B : Poly l m)
    (v : Qubit l m → ZMod 2) (hv : IsZLogical A B v) (g : Grp l m) :
    IsZLogical A B (v ∘ shiftQubit g) := by
  obtain ⟨hker, hrow⟩ := hv
  constructor
  · rw [← hx_shift A B g, ker_equiv, hker]
    rfl
  · rw [← hz_shift A B g, rows_equiv]
    rintro ⟨w, hw, he⟩
    apply hrow
    have he' : w = v :=
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (shiftQubit g)).injective he
    exact he' ▸ hw

private theorem anchored {l m : ℕ} [NeZero l] [NeZero m] (A B : Poly l m)
    (v : Qubit l m → ZMod 2) (hv : IsZLogical A B v) :
    ∃ w, IsZLogical A B w ∧ weight w = weight v ∧
      (w (Sum.inl 0) ≠ 0 ∨ w (Sum.inr 0) ≠ 0) := by
  classical
  have hn : v ≠ 0 := fun h => hv.2 (h ▸ Submodule.zero_mem _)
  obtain ⟨q, hq⟩ : ∃ q, v q ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  rcases q with a | b
  · refine ⟨v ∘ shiftQubit a, shift_logical A B v hv a, weight_equiv _ _, Or.inl ?_⟩
    simpa [shiftQubit, shiftEquiv] using hq
  · refine ⟨v ∘ shiftQubit b, shift_logical A B v hv b, weight_equiv _ _, Or.inr ?_⟩
    simpa [shiftQubit, shiftEquiv] using hq

end BBCode

namespace BBCode
open Matrix

private def grpIndex (l m : ℕ) [NeZero l] [NeZero m] : Fin (l*m) ≃ Grp l m :=
  finProdFinEquiv.symm.trans
    (Equiv.prodCongr (ZMod.finEquiv l).toEquiv (ZMod.finEquiv m).toEquiv)

private def qubitIndex (l m : ℕ) [NeZero l] [NeZero m] : Fin (l*m+l*m) ≃ Qubit l m :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (grpIndex l m) (grpIndex l m))

private def bitZ (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bitZ_xor (a b : Bool) : bitZ (a ^^ b) = bitZ a + bitZ b := by
  cases a <;> cases b <;> decide

private theorem bitZ_eq_zero (b : Bool) : bitZ b = 0 ↔ ¬ b := by cases b <;> decide

private theorem nonzero_bitZ (b : Bool) : bitZ b ≠ 0 ↔ b = true := by cases b <;> decide

private def packBits {n : ℕ} (f : Fin n → ZMod 2) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => decide (f i ≠ 0)))).cast List.length_ofFn

private theorem get_pack {n : ℕ} (f : Fin n → ZMod 2) (i : Fin n) :
    (packBits f).getLsbD i = decide (f i ≠ 0) := by
  unfold packBits
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using i.isLt), Option.getD_some, List.getElem_ofFn]

private theorem bitZ_get_pack {n : ℕ} (f : Fin n → ZMod 2) (i : Fin n) :
    bitZ ((packBits f).getLsbD i) = f i := by
  rw [get_pack]
  have hz : ∀ x : ZMod 2, bitZ (decide (x ≠ 0)) = x := by decide
  exact hz _

private theorem cpop_sum {n k : ℕ} (b : BitVec n) :
    b.cpopNatRec k 0 = ∑ i : Fin k, (b.getLsbD i).toNat := by
  induction k with
  | zero => simp [BitVec.cpopNatRec]
  | succ k ih =>
    rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_add, ih, Fin.sum_univ_castSucc]
    simp [Nat.add_comm]

private theorem cpop_weight {n : ℕ} (v : Fin n → ZMod 2) :
    (packBits v).cpop.toNat = weight v := by
  rw [BitVec.toNat_cpop, cpop_sum]
  simp only [weight, Finset.card_eq_sum_ones, Finset.sum_filter, get_pack]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : v i ≠ 0 <;> simp [h]

private def parity {n : ℕ} (b : BitVec n) (s : List (Fin n)) : Bool :=
  s.foldr (fun i acc => b.getLsbD i ^^ acc) false

private def maskRow {n : ℕ} (s : List (Fin n)) (j : Fin n) : ZMod 2 :=
  (s.map (fun i => if j = i then (1 : ZMod 2) else 0)).sum

private theorem dot_mask {n : ℕ} (s : List (Fin n)) (v : Fin n → ZMod 2) :
    maskRow s ⬝ᵥ v = bitZ (parity (packBits v) s) := by
  induction s with
  | nil => simp [maskRow, parity, bitZ, dotProduct]
  | cons i rest ih =>
    have hs : maskRow (i :: rest) = (fun j => if j = i then 1 else 0) + maskRow rest := rfl
    rw [hs, add_dotProduct, ih]
    have hi : (fun j => if j = i then 1 else 0) ⬝ᵥ v = v i := by
      simp [dotProduct, ite_mul]
    rw [hi]
    change v i + bitZ (parity (packBits v) rest) =
      bitZ ((packBits v).getLsbD i ^^ parity (packBits v) rest)
    rw [bitZ_xor, bitZ_get_pack]

end BBCode

namespace BBCode

open Matrix Module

private def matrixEntriesDecidable {r c : Type} [Fintype r] [Fintype c]
    (A B : Matrix r c (ZMod 2)) : Decidable (∀ i j, A i j = B i j) :=
  @Fintype.decidableForallFintype r _
    (fun i => @Fintype.decidableForallFintype c _
      (fun j => let d : DecidableEq (ZMod 2) := inferInstance; d (A i j) (B i j)) _) _

private theorem matrixByEntries {r c : Type} [Fintype r] [Fintype c]
    {A B : Matrix r c (ZMod 2)}
    (h : @decide _ (matrixEntriesDecidable A B) = true) : A = B :=
  Matrix.ext (@of_decide_eq_true _ (matrixEntriesDecidable A B) h)

private theorem rankCertificate {r c : Type} [Fintype r] [Fintype c] {k : ℕ}
    (M : Matrix r c (ZMod 2)) (s : Fin k → r) (t : Fin k → c)
    (I : Matrix (Fin k) (Fin k) (ZMod 2)) (U : Matrix r (Fin k) (ZMod 2))
    (hinv : M.submatrix s t * I = 1) (hfac : U * M.submatrix s id = M) :
    M.rank = k := by
  apply le_antisymm
  · calc
      M.rank = (U * M.submatrix s id).rank := congrArg Matrix.rank hfac.symm
      _ ≤ U.rank := Matrix.rank_mul_le_left _ _
      _ ≤ k := by simpa only [Fintype.card_fin] using U.rank_le_card_width
  · calc
      k = (M.submatrix s t * I).rank := by rw [hinv, Matrix.rank_one, Fintype.card_fin]
      _ ≤ (M.submatrix s t).rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank := M.rank_submatrix_le _ _

private theorem rowEqualsKernel {r s c : Type} [Fintype r] [Fintype s] [Fintype c]
    (H : Matrix r c (ZMod 2)) (M : Matrix s c (ZMod 2))
    (ho : M * Hᵀ = 0) (hr : M.rank + H.rank = Fintype.card c) :
    rowSpace H = LinearMap.ker M.mulVecLin := by
  have hdim := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + _ = _ at hdim
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  change Submodule.span (ZMod 2) (Set.range (Matrix.row H)) = _
  rw [← Matrix.col_transpose, ← Matrix.range_mulVecLin]
  apply Submodule.eq_of_le_of_finrank_le
  · rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, ho, Matrix.mulVecLin_zero]
  · change _ ≤ Hᵀ.rank
    rw [Matrix.rank_transpose]
    omega

private def binaryRow {n : ℕ} (m : ℕ) (i : Fin n) : ZMod 2 :=
  bitZ (m.testBit i)

end BBCode

namespace BBCode

open Matrix

private theorem indexZ {l m : ℕ} [NeZero l] [NeZero m]
    (A B : Poly l m) (v : Qubit l m → ZMod 2) :
    let e := qubitIndex l m
    let f := grpIndex l m
    IsZLogical A B v ↔
      (HX A B).submatrix f e *ᵥ (v ∘ e) = 0 ∧
      (v ∘ e) ∉ rowSpace ((HZ A B).submatrix f e) := by
  dsimp only
  rw [IsZLogical, ker_equiv, rows_equiv]
  constructor
  · rintro ⟨hker, hrow⟩
    refine ⟨by rw [hker]; rfl, ?_⟩
    rintro ⟨w, hw, he⟩
    apply hrow
    have hv : w = v :=
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (qubitIndex l m)).injective he
    exact hv ▸ hw
  · rintro ⟨hker, hrow⟩
    refine ⟨?_, fun hv => hrow ⟨v, hv, rfl⟩⟩
    funext j
    obtain ⟨i, rfl⟩ := (grpIndex l m).surjective j
    exact congrFun hker i

set_option maxHeartbeats 2000000 in
private theorem distanceCertificate {l m : ℕ} [NeZero l] [NeZero m]
    (A B : Poly l m) (n k d x : ℕ)
    (hn : n = 2 * (l * m)) (hk : x + x + k = 2 * (l * m))
    (e0 : qubitIndex l m ⟨0, by have := NeZero.ne (l*m); omega⟩ = Sum.inl 0)
    (e1 : qubitIndex l m ⟨l*m, by have := NeZero.ne (l*m); omega⟩ = Sum.inr 0)
    (checks : Fin (l*m) → List (Fin (l*m+l*m))) {s : ℕ}
    (logs : Fin s → List (Fin (l*m+l*m)))
    (hrX : ((HX A B).submatrix (grpIndex l m) (qubitIndex l m)).rank = x)
    (hX : (HX A B).submatrix (grpIndex l m) (qubitIndex l m) = fun i => maskRow (checks i))
    (horth : (Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))) *
      ((HZ A B).submatrix (grpIndex l m) (qubitIndex l m))ᵀ = 0)
    (hrC : (Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i)) :
        Matrix (Fin (l*m) ⊕ Fin s) (Fin (l*m+l*m)) (ZMod 2)).rank + x = l*m+l*m)
    (lower : ∀ w : Fin (l*m+l*m) → ZMod 2,
      (w ⟨0, by have := NeZero.ne (l*m); omega⟩ ≠ 0 ∨
        w ⟨l*m, by have := NeZero.ne (l*m); omega⟩ ≠ 0) →
      weight w < d →
      (∀ i, maskRow (checks i) ⬝ᵥ w = 0) →
      (∃ j, maskRow (logs j) ⬝ᵥ w ≠ 0) →
      (∀ v, weight v < weight w →
        (∀ i, maskRow (checks i) ⬝ᵥ v = 0) → ¬ (∃ j, maskRow (logs j) ⬝ᵥ v ≠ 0)) →
      False)
    (upper : ∃ w : Fin (l*m+l*m) → ZMod 2,
      (∀ i, maskRow (checks i) ⬝ᵥ w = 0) ∧
        (∃ j, maskRow (logs j) ⬝ᵥ w ≠ 0) ∧ weight w = d) :
    WalkingCat.HasParameters A B n k d := by
  let e := qubitIndex l m
  let f := grpIndex l m
  let X := (HX A B).submatrix f e
  let Z := (HZ A B).submatrix f e
  let M : Matrix (Fin (l*m) ⊕ Fin s) (Fin (l*m+l*m)) (ZMod 2) :=
    Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))
  have hrHX : (HX A B).rank = x := by simpa only [Matrix.rank_submatrix] using hrX
  have hrHZ : (HZ A B).rank = x := by
    rw [← hz_from_hx A B, Matrix.rank_submatrix, hrHX]
  have hrZ : Z.rank = x := by simpa [Z] using hrHZ
  have hK : rowSpace Z = LinearMap.ker M.mulVecLin := by
    apply rowEqualsKernel Z M horth
    rw [hrZ, Fintype.card_fin]
    exact hrC
  have characterize (w : Fin (l*m+l*m) → ZMod 2) :
    X *ᵥ w = 0 ∧ w ∉ rowSpace Z ↔
    (∀ i, maskRow (checks i) ⬝ᵥ w = 0) ∧ (∃ j, maskRow (logs j) ⬝ᵥ w ≠ 0) := by
    have hx : X *ᵥ w = 0 ↔ ∀ i, maskRow (checks i) ⬝ᵥ w = 0 := by
      change _ at hX
      rw [show X = _ from hX]
      exact ⟨fun h i => congrFun h i, funext⟩
    have hm : w ∈ rowSpace Z ↔ (∀ i, maskRow (checks i) ⬝ᵥ w = 0) ∧
        (∀ j, maskRow (logs j) ⬝ᵥ w = 0) := by
      rw [hK, LinearMap.mem_ker]
      change M *ᵥ w = 0 ↔ _
      constructor
      · intro h
        exact ⟨fun i => congrFun h (Sum.inl i), fun j => congrFun h (Sum.inr j)⟩
      · rintro ⟨a, b⟩
        funext q
        rcases q with i | j
        · exact a i
        · exact b j
    rw [hx, hm]
    constructor
    · rintro ⟨h, hn⟩
      refine ⟨h, ?_⟩
      by_contra! he
      exact hn ⟨h, he⟩
    · rintro ⟨h, i, hi⟩
      exact ⟨h, fun h' => hi (h'.2 i)⟩
  have ofIndexed (z : Fin (l*m+l*m) → ZMod 2)
      (hz : (∀ i, maskRow (checks i) ⬝ᵥ z = 0) ∧
        (∃ j, maskRow (logs j) ⬝ᵥ z ≠ 0)) :
      IsZLogical A B (z ∘ e.symm) := by
    apply (indexZ A B _).mpr
    have he : (z ∘ e.symm) ∘ e = z := funext fun i => congrArg z (e.symm_apply_apply i)
    change X *ᵥ ((z ∘ e.symm) ∘ e) = 0 ∧ ((z ∘ e.symm) ∘ e) ∉ rowSpace Z
    rw [he]
    exact (characterize z).mpr hz
  have hdist : ∀ v, IsZLogical A B v → d ≤ weight v := by
    have aux : ∀ N : ℕ, ∀ v, weight v = N → IsZLogical A B v → d ≤ N := by
      intro N
      induction N using Nat.strong_induction_on with
      | h N ih =>
        intro v hvn hv
        obtain ⟨w, hw, hweight, hanchor⟩ := anchored A B v hv
        let z := w ∘ e
        have hzW : weight z = N := (weight_equiv e w).trans (hweight.trans hvn)
        obtain ⟨hc, hj⟩ := (characterize z).mp ((indexZ A B w).mp hw)
        by_contra! hlt
        have ha : z ⟨0, by have := NeZero.ne (l*m); omega⟩ ≠ 0 ∨
            z ⟨l*m, by have := NeZero.ne (l*m); omega⟩ ≠ 0 := by
          change w (e ⟨0, by have := NeZero.ne (l*m); omega⟩) ≠ 0 ∨
            w (e ⟨l*m, by have := NeZero.ne (l*m); omega⟩) ≠ 0
          rw [show e ⟨0, _⟩ = _ from e0, show e ⟨l*m, _⟩ = _ from e1]
          exact hanchor
        apply lower z ha (hzW ▸ hlt) hc hj
        intro z' hz' hzc hzl
        have hweight' := weight_equiv e.symm z'
        exact (not_lt_of_ge (ih _ (by omega) _ rfl (ofIndexed z' ⟨hzc, hzl⟩))) (by omega)
    intro v hv
    exact aux _ v rfl hv
  refine ⟨hn, by unfold NumLogical; rw [hrHX, hrHZ]; exact hk, ?_, ?_⟩
  · obtain ⟨w, hs⟩ := upper
    let v := w ∘ e.symm
    have he : v ∘ e = w := funext fun i => congrArg w (e.symm_apply_apply i)
    refine ⟨v, Or.inr ((indexZ A B v).mpr ?_), ?_⟩
    · change X *ᵥ (v ∘ e) = 0 ∧ (v ∘ e) ∉ rowSpace Z
      rw [he]
      exact (characterize w).mpr ⟨hs.1, hs.2.1⟩
    · exact (weight_equiv e.symm w).trans hs.2.2
  · intro v hv
    rcases hv with h | h
    · simpa only [weight_equiv] using hdist _ (dual_logical A B v h)
    · exact hdist v h

end BBCode

namespace BBCode
open Matrix

private def mulRowBits : (n : ℕ) → ℕ → (Fin n → ℕ) → ℕ
  | 0, _, _ => 0
  | n + 1, a, b =>
    mulRowBits n a (fun i => b i.castSucc) ^^^ (if a.testBit n then b (Fin.last n) else 0)

private theorem binaryRow_xor {n : ℕ} (a b : ℕ) (i : Fin n) :
    binaryRow (a ^^^ b) i = binaryRow a i + binaryRow b i := by
  simp only [binaryRow, Nat.testBit_xor, bitZ_xor]

private theorem binary_mulRow {k n : ℕ} (a : ℕ) (b : Fin k → ℕ) (j : Fin n) :
    binaryRow (mulRowBits k a b) j = ∑ i, binaryRow a i * binaryRow (b i) j := by
  induction k with
  | zero => simp [mulRowBits, binaryRow, bitZ]
  | succ k ih =>
    rw [mulRowBits, binaryRow_xor, ih, Fin.sum_univ_castSucc]
    congr 1
    change binaryRow (if a.testBit k then b (Fin.last k) else 0) j =
      bitZ (a.testBit k) * binaryRow (b (Fin.last k)) j
    cases a.testBit k <;> simp [binaryRow, bitZ]

private def binaryMatrix {r c : ℕ} (data : Fin r → ℕ) : Matrix (Fin r) (Fin c) (ZMod 2) :=
  fun i => binaryRow (data i)

private theorem mulBinaryMatrix {r k c : ℕ} (a : Fin r → ℕ) (b : Fin k → ℕ)
    (out : Fin r → ℕ)
    (h : @decide _ (@Fintype.decidableForallFintype (Fin r)
      (fun i => mulRowBits k (a i) b = out i) (fun _ => Nat.decEq _ _) _) = true) :
    binaryMatrix (c := k) a * binaryMatrix (c := c) b = binaryMatrix out := by
  have ho := @of_decide_eq_true _ (@Fintype.decidableForallFintype (Fin r)
    (fun i => mulRowBits k (a i) b = out i) (fun _ => Nat.decEq _ _) _) h
  ext i j
  change (∑ i', binaryRow (a i) i' * binaryRow (b i') j) = binaryRow (out i) j
  rw [← binary_mulRow, ho]

end BBCode

namespace BBCode
open Matrix WalkCertificate

private def valSupport {n : ℕ} (v : Fin n → ZMod 2) : Finset Nat :=
  (Finset.univ.filter (fun i => v i ≠ 0)).map Fin.valEmbedding

private theorem mem_valSupport {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    i.val ∈ valSupport v ↔ v i ≠ 0 := by
  simp [valSupport, Finset.mem_map, Fin.valEmbedding]

private theorem mem_valSupport_lt {n : ℕ} {v : Fin n → ZMod 2} {q : Nat}
    (h : q ∈ valSupport v) : q < n := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
  exact i.isLt

private theorem valSupport_card {n : ℕ} (v : Fin n → ZMod 2) :
    (valSupport v).card = weight v := by
  simp [valSupport, weight]

private def indicator {n : ℕ} (s : Finset Nat) (i : Fin n) : ZMod 2 :=
  if i.val ∈ s then 1 else 0

private theorem valSupport_indicator {n : ℕ} (s : Finset Nat) (h : ∀ q ∈ s, q < n) :
    valSupport (indicator (n := n) s) = s := by
  ext q
  constructor
  · intro hq
    let i : Fin n := ⟨q, mem_valSupport_lt hq⟩
    have h1 := (mem_valSupport (indicator s) i).mp hq
    simpa [indicator, i] using h1
  · intro hq
    let i : Fin n := ⟨q, h q hq⟩
    exact (mem_valSupport (indicator s) i).mpr (by simp [indicator, i, hq])

private theorem bitZ_foldBits (col : Nat → Nat) (S : Finset Nat) (r : Nat) :
    bitZ ((foldBits col S).testBit r) = ∑ q ∈ S, bitZ ((col q).testBit r) := by
  induction S using Finset.induction_on with
  | empty => simp [bitZ]
  | insert q S hq ih =>
    rw [foldBits_insert hq, Nat.testBit_xor, bitZ_xor, ih, Finset.sum_insert hq, add_comm]

private theorem bitZ_col_dot {n : Nat} (v : Fin n → ZMod 2) (col : Nat → Nat) (r : Nat)
    (c : Fin n → ZMod 2) (hc : ∀ i : Fin n, c i = bitZ ((col i.val).testBit r)) :
    bitZ ((foldBits col (valSupport v)).testBit r) = c ⬝ᵥ v := by
  rw [bitZ_foldBits, valSupport, Finset.sum_map, Finset.sum_filter, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  change (if v i ≠ 0 then bitZ ((col i.val).testBit r) else 0) = c i * v i
  have hv : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hv (v i) with h | h <;> simp [h, hc i]

private theorem foldZero_iff {n k : Nat} (v : Fin n → ZMod 2) (col : Nat → Nat)
    (c : Fin k → Fin n → ZMod 2) (hc : ∀ r : Fin k, ∀ i : Fin n,
      c r i = bitZ ((col i.val).testBit r.val))
    (hbound : ∀ i : Fin n, col i.val < 2 ^ k) :
    foldBits col (valSupport v) = 0 ↔ ∀ r : Fin k, c r ⬝ᵥ v = 0 := by
  constructor
  · intro h r
    rw [← bitZ_col_dot v col r.val (c r) (hc r), h]
    simp [bitZ]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro r
    have hz : Nat.testBit 0 r = false := by simp
    rw [hz]
    by_cases hr : r < k
    · let a : Fin k := ⟨r, hr⟩
      have he := bitZ_col_dot v col r (c a) (hc a)
      rw [h a] at he
      cases hb : (foldBits col (valSupport v)).testBit r
      · rfl
      · simp [hb, bitZ] at he
    · apply bitZeroOfAll
      intro q hq
      let a : Fin n := ⟨q, mem_valSupport_lt hq⟩
      change (col a.val).testBit r = false
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hbound a) (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem reducedLower {n c b : Nat} (checks : Fin c → List (Fin n)) (logs : Fin b → List (Fin n))
    (rows : Nat → List Nat) (masks fullSyn syn log : Nat → Nat)
    (hrow : ∀ i : Fin n, ∀ r, i.val ∈ rows r ↔ (fullSyn i.val).testBit r = true)
    (hmask : ∀ i : Fin n, ∀ r, (masks r).testBit i.val = true ↔ i.val ∈ rows r)
    (hsame : ∀ u : Finset Nat, (∀ j ∈ u, j < n) → (foldBits fullSyn u = 0 ↔ foldBits syn u = 0))
    (hcheck : ∀ r : Fin c, ∀ i : Fin n, maskRow (checks r) i = bitZ ((syn i.val).testBit r.val))
    (hlog : ∀ r : Fin b, ∀ i : Fin n, maskRow (logs r) i = bitZ ((log i.val).testBit r.val))
    (hbSyn : ∀ i : Fin n, syn i.val < 2 ^ c)
    (hbLog : ∀ i : Fin n, log i.val < 2 ^ b)
    (q : Fin n) (fuel : Nat) (tree : Tree)
    (hcert : check rows masks fullSyn log fuel (fullSyn q) (log q) (1 <<< q.val) tree = true)
    (v : Fin n → ZMod 2) (hanchor : v q ≠ 0) (hw : weight v ≤ fuel + 1)
    (hS : ∀ r, maskRow (checks r) ⬝ᵥ v = 0) (hL : ∃ r, maskRow (logs r) ⬝ᵥ v ≠ 0)
    (hmin : ∀ w : Fin n → ZMod 2, weight w < weight v →
      (∀ r, maskRow (checks r) ⬝ᵥ w = 0) → ¬ (∃ r, maskRow (logs r) ⬝ᵥ w ≠ 0)) :
    False := by
  have hBad (w : Fin n → ZMod 2) : IsBad fullSyn log (valSupport w) ↔
      (∀ r, maskRow (checks r) ⬝ᵥ w = 0) ∧ (∃ r, maskRow (logs r) ⬝ᵥ w ≠ 0) := by
    unfold IsBad
    rw [hsame _ (fun _ => mem_valSupport_lt), foldZero_iff w syn (fun r => maskRow (checks r)) hcheck hbSyn,
      show (foldBits log (valSupport w) ≠ 0) ↔ ¬ (∀ r, maskRow (logs r) ⬝ᵥ w = 0) from
        not_congr (foldZero_iff w log (fun r => maskRow (logs r)) hlog hbLog)]
    push Not
    rfl
  have hmin' (s : Finset Nat) (hs : s ⊂ valSupport v) : ¬ IsBad fullSyn log s := by
    have ht : ∀ q ∈ s, q < n := fun q hq => mem_valSupport_lt (hs.le hq)
    let w := indicator (n := n) s
    have he : valSupport w = s := valSupport_indicator s ht
    have hlt : weight w < weight v := by
      rw [← valSupport_card w, ← valSupport_card v, he]
      exact Finset.card_lt_card hs
    rw [← he, hBad]
    exact fun h => hmin w hlt h.1 h.2
  apply checkRootSound (t := valSupport v) _ _ ((hBad v).mpr ⟨hS, hL⟩) hmin'
    (q := q.val) ((mem_valSupport v q).mpr hanchor) _ tree hcert
  · intro j hj r
    exact hrow ⟨j, mem_valSupport_lt hj⟩ r
  · intro j hj r
    exact hmask ⟨j, mem_valSupport_lt hj⟩ r
  · simpa only [valSupport_card] using hw

end BBCode

namespace BBCode
open Matrix
open WalkingCat

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def checks : Fin 27 → List (Fin 54) := ![[8, 13, 15, 16, 34, 35, 37, 42], [9, 14, 16, 17, 35, 36, 38, 43], [10, 15, 17, 18, 36, 37, 39, 44], [11, 16, 18, 19, 37, 38, 40, 45], [12, 17, 19, 20, 38, 39, 41, 46], [13, 18, 20, 21, 39, 40, 42, 47], [14, 19, 21, 22, 40, 41, 43, 48], [15, 20, 22, 23, 41, 42, 44, 49], [16, 21, 23, 24, 42, 43, 45, 50], [17, 22, 24, 25, 43, 44, 46, 51], [18, 23, 25, 26, 44, 45, 47, 52], [0, 19, 24, 26, 45, 46, 48, 53], [0, 1, 20, 25, 27, 46, 47, 49], [1, 2, 21, 26, 28, 47, 48, 50], [0, 2, 3, 22, 29, 48, 49, 51], [1, 3, 4, 23, 30, 49, 50, 52], [2, 4, 5, 24, 31, 50, 51, 53], [3, 5, 6, 25, 27, 32, 51, 52], [4, 6, 7, 26, 28, 33, 52, 53], [0, 5, 7, 8, 27, 29, 34, 53], [1, 6, 8, 9, 27, 28, 30, 35], [2, 7, 9, 10, 28, 29, 31, 36], [3, 8, 10, 11, 29, 30, 32, 37], [4, 9, 11, 12, 30, 31, 33, 38], [5, 10, 12, 13, 31, 32, 34, 39], [6, 11, 13, 14, 32, 33, 35, 40], [7, 12, 14, 15, 33, 34, 36, 41]]
private def logs : Fin 2 → List (Fin 54) := ![[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 6, 7, 8, 9, 11, 15, 17, 19, 22, 27]]
private def matXBits : Fin 27 → ℕ := ![4587025178880, 9174050357760, 18348100715520, 36696201431040, 73392402862080, 146784805724160, 293569611448320, 587139222896640, 1174278445793280, 2348556891586560, 4697113783173120, 9394227432128513, 774056354775043, 1548112709550086, 3096225284882445, 6192450569764890, 12384901139529780, 6755403903795304, 13510807807590608, 9007217105699233, 35836134210, 71672268420, 143344536840, 286689073680, 573378147360, 1146756294720, 2293512589440]
private def matX : Matrix (Fin 27) (Fin 54) (ZMod 2) := binaryMatrix matXBits
private def matZ : Matrix (Fin 27) (Fin 54) (ZMod 2) :=
  fun i => binaryRow (![73392402862080, 146784805724160, 293569611448320, 587139222896640, 1174278445793280, 2348556891586560, 4697113783173120, 9394227432128513, 774056354775043, 1548112709550086, 3096225284882445, 6192450569764890, 12384901139529780, 6755403903795304, 13510807807590608, 9007217105699233, 35836134210, 71672268420, 143344536840, 286689073680, 573378147360, 1146756294720, 2293512589440, 4587025178880, 9174050357760, 18348100715520, 36696201431040] i)
private def matFullBits : Fin 29 → ℕ := ![4587025178880, 9174050357760, 18348100715520, 36696201431040, 73392402862080, 146784805724160, 293569611448320, 587139222896640, 1174278445793280, 2348556891586560, 4697113783173120, 9394227432128513, 774056354775043, 1548112709550086, 3096225284882445, 6192450569764890, 12384901139529780, 6755403903795304, 13510807807590608, 9007217105699233, 35836134210, 71672268420, 143344536840, 286689073680, 573378147360, 1146756294720, 2293512589440, 134217727, 139103169]
private def matFull : Matrix (Fin 29) (Fin 54) (ZMod 2) := binaryMatrix matFullBits

private theorem matchX : (HX q54A q54B).submatrix (grpIndex 27 1) (qubitIndex 27 1) = matX := by
  apply matrixByEntries
  decide +kernel

private theorem matchZ : (HZ q54A q54B).submatrix (grpIndex 27 1) (qubitIndex 27 1) = matZ := by
  apply matrixByEntries
  decide +kernel

private theorem matchChecks : matX = fun i => maskRow (checks i) := by
  apply matrixByEntries
  decide +kernel

private theorem matchFull : (Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))).submatrix
    finSumFinEquiv.symm (Equiv.refl (Fin 54)) = matFull := by
  apply matrixByEntries
  decide +kernel

private theorem rank_matX : matX.rank = 26 := by
  let minor : Fin 26 → ℕ := ![106752, 213504, 427008, 854016, 1708032, 3416064, 6832128, 13664256, 27328512, 54657024, 42205184, 17301505, 34603011, 2097158, 4194317, 8388634, 16777268, 33554536, 208, 417, 834, 1668, 3336, 6672, 13344, 26688]
  let inverse : Fin 26 → ℕ := ![45685686, 3461925, 47234556, 15179697, 58074324, 61517281, 34848651, 23173983, 8006920, 38617510, 31221509, 16897468, 12234958, 63732266, 48107549, 16434291, 55350096, 64996073, 49897883, 11806591, 64050504, 48516825, 9337339, 61204544, 34419913, 22842843]
  let selected : Fin 26 → ℕ := fun i => matXBits (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] i)
  let coefficients : Fin 27 → ℕ := ![1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108863]
  apply rankCertificate (s := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]) (t := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25])
    (I := binaryMatrix inverse) (U := binaryMatrix coefficients)
  · have hm : matX.submatrix ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] = binaryMatrix minor := by
      apply matrixByEntries
      decide +kernel
    have hi : (1 : Matrix (Fin 26) (Fin 26) (ZMod 2)) =
        binaryMatrix (fun i => (1 : ℕ) <<< i.val) := by
      apply matrixByEntries
      decide +kernel
    rw [hm, hi]
    apply mulBinaryMatrix
    decide +kernel
  · change binaryMatrix coefficients * binaryMatrix selected = binaryMatrix matXBits
    apply mulBinaryMatrix
    decide +kernel

private theorem rank_matFull : matFull.rank = 28 := by
  let minor : Fin 28 → ℕ := ![106752, 213504, 427008, 854016, 1708032, 3416064, 6832128, 13664256, 27328512, 54657024, 109314048, 84410369, 168820739, 69206022, 4194317, 8388634, 16777268, 167772264, 67109072, 134218145, 134218562, 1668, 3336, 6672, 13344, 26688, 134217727, 139103169]
  let inverse : Fin 28 → ℕ := ![208037407, 118059234, 99425851, 131742838, 72058643, 77008422, 214745634, 264169206, 245715105, 210910223, 115459266, 266250261, 126292745, 82958829, 98808794, 237353434, 74526871, 218152768, 96780892, 241916630, 82638479, 98168094, 240190546, 77089671, 87070478, 107032092, 121480135, 165863022]
  let selected : Fin 28 → ℕ := fun i => matFullBits (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28] i)
  let coefficients : Fin 29 → ℕ := ![1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108863, 67108864, 134217728]
  apply rankCertificate (s := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28]) (t := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27])
    (I := binaryMatrix inverse) (U := binaryMatrix coefficients)
  · have hm : matFull.submatrix ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] = binaryMatrix minor := by
      apply matrixByEntries
      decide +kernel
    have hi : (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) =
        binaryMatrix (fun i => (1 : ℕ) <<< i.val) := by
      apply matrixByEntries
      decide +kernel
    rw [hm, hi]
    apply mulBinaryMatrix
    decide +kernel
  · change binaryMatrix coefficients * binaryMatrix selected = binaryMatrix matFullBits
    apply mulBinaryMatrix
    decide +kernel

private theorem orthogonal :
    (Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))) * matZᵀ = 0 := by
  have hz : matZᵀ = binaryMatrix ![34176, 68352, 136704, 273408, 546816, 1093632, 2187264, 4374528, 8749056, 17498112, 34996224, 69992448, 5767169, 11534338, 23068676, 46137352, 92274704, 50331681, 100663362, 67108997, 267, 534, 1068, 2136, 4272, 8544, 17088, 106752, 213504, 427008, 854016, 1708032, 3416064, 6832128, 13664256, 27328512, 54657024, 109314048, 84410369, 34603011, 69206022, 4194317, 8388634, 16777268, 33554536, 67109072, 417, 834, 1668, 3336, 6672, 13344, 26688, 53376] := by
    apply matrixByEntries
    decide +kernel
  have he : (matFull * matZᵀ) = 0 := by
    rw [hz, show (0 : Matrix (Fin 29) (Fin 27) (ZMod 2)) = binaryMatrix (fun _ => 0) by
      ext i j
      simp [binaryMatrix, binaryRow, bitZ]]
    apply mulBinaryMatrix
    decide +kernel
  ext i j
  obtain ⟨p, rfl⟩ := (finSumFinEquiv.symm : Fin (27+2) ≃ _).surjective i
  have hh := congrFun (congrFun (matchFull) p)
  have hc := congrFun (congrFun he p) j
  simp only [Matrix.mul_apply, Matrix.zero_apply] at hc ⊢
  simp_rw [← hh] at hc
  exact hc


open WalkCertificate
private def rowsData : Array (List Nat) := #[[8, 13, 15, 16, 34, 35, 37, 42], [9, 14, 16, 17, 35, 36, 38, 43], [10, 15, 17, 18, 36, 37, 39, 44], [11, 16, 18, 19, 37, 38, 40, 45], [12, 17, 19, 20, 38, 39, 41, 46], [13, 18, 20, 21, 39, 40, 42, 47], [14, 19, 21, 22, 40, 41, 43, 48], [15, 20, 22, 23, 41, 42, 44, 49], [16, 21, 23, 24, 42, 43, 45, 50], [17, 22, 24, 25, 43, 44, 46, 51], [18, 23, 25, 26, 44, 45, 47, 52], [0, 19, 24, 26, 45, 46, 48, 53], [0, 1, 20, 25, 27, 46, 47, 49], [1, 2, 21, 26, 28, 47, 48, 50], [0, 2, 3, 22, 29, 48, 49, 51], [1, 3, 4, 23, 30, 49, 50, 52], [2, 4, 5, 24, 31, 50, 51, 53], [3, 5, 6, 25, 27, 32, 51, 52], [4, 6, 7, 26, 28, 33, 52, 53], [0, 5, 7, 8, 27, 29, 34, 53], [1, 6, 8, 9, 27, 28, 30, 35], [2, 7, 9, 10, 28, 29, 31, 36], [3, 8, 10, 11, 29, 30, 32, 37], [4, 9, 11, 12, 30, 31, 33, 38], [5, 10, 12, 13, 31, 32, 34, 39], [6, 11, 13, 14, 32, 33, 35, 40], [7, 12, 14, 15, 33, 34, 36, 41], [8, 9, 13, 14, 15, 17, 34, 36, 37, 38, 42, 43], [8, 10, 13, 16, 17, 18, 34, 35, 36, 39, 42, 44], [8, 11, 13, 15, 18, 19, 34, 35, 38, 40, 42, 45], [8, 15, 16, 18, 20, 21, 34, 35, 37, 39, 40, 47], [8, 13, 16, 20, 22, 23, 34, 35, 37, 41, 44, 49], [8, 13, 15, 21, 23, 24, 34, 35, 37, 43, 45, 50], [0, 5, 7, 13, 15, 16, 27, 29, 35, 37, 42, 53], [1, 6, 9, 13, 15, 16, 27, 28, 30, 34, 37, 42], [3, 10, 11, 13, 15, 16, 29, 30, 32, 34, 35, 42], [5, 8, 10, 12, 15, 16, 31, 32, 35, 37, 39, 42], [6, 8, 11, 14, 15, 16, 32, 33, 34, 37, 40, 42], [7, 8, 12, 13, 14, 16, 33, 35, 36, 37, 41, 42], [9, 10, 14, 15, 16, 18, 35, 37, 38, 39, 43, 44], [9, 11, 14, 17, 18, 19, 35, 36, 37, 40, 43, 45], [9, 12, 14, 16, 19, 20, 35, 36, 39, 41, 43, 46], [9, 16, 17, 19, 21, 22, 35, 36, 38, 40, 41, 48], [9, 14, 17, 21, 23, 24, 35, 36, 38, 42, 45, 50], [9, 14, 16, 22, 24, 25, 35, 36, 38, 44, 46, 51], [1, 6, 8, 14, 16, 17, 27, 28, 30, 36, 38, 43], [2, 7, 10, 14, 16, 17, 28, 29, 31, 35, 38, 43], [4, 11, 12, 14, 16, 17, 30, 31, 33, 35, 36, 43], [6, 9, 11, 13, 16, 17, 32, 33, 36, 38, 40, 43], [7, 9, 12, 15, 16, 17, 33, 34, 35, 38, 41, 43], [10, 11, 15, 16, 17, 19, 36, 38, 39, 40, 44, 45], [10, 12, 15, 18, 19, 20, 36, 37, 38, 41, 44, 46], [10, 13, 15, 17, 20, 21, 36, 37, 40, 42, 44, 47], [10, 17, 18, 20, 22, 23, 36, 37, 39, 41, 42, 49], [10, 15, 18, 22, 24, 25, 36, 37, 39, 43, 46, 51], [10, 15, 17, 23, 25, 26, 36, 37, 39, 45, 47, 52], [2, 7, 9, 15, 17, 18, 28, 29, 31, 37, 39, 44], [3, 8, 11, 15, 17, 18, 29, 30, 32, 36, 39, 44], [5, 12, 13, 15, 17, 18, 31, 32, 34, 36, 37, 44], [7, 10, 12, 14, 17, 18, 33, 34, 37, 39, 41, 44], [11, 12, 16, 17, 18, 20, 37, 39, 40, 41, 45, 46], [11, 13, 16, 19, 20, 21, 37, 38, 39, 42, 45, 47], [11, 14, 16, 18, 21, 22, 37, 38, 41, 43, 45, 48], [11, 18, 19, 21, 23, 24, 37, 38, 40, 42, 43, 50], [11, 16, 19, 23, 25, 26, 37, 38, 40, 44, 47, 52], [0, 11, 16, 18, 24, 26, 37, 38, 40, 46, 48, 53], [3, 8, 10, 16, 18, 19, 29, 30, 32, 38, 40, 45], [4, 9, 12, 16, 18, 19, 30, 31, 33, 37, 40, 45], [6, 13, 14, 16, 18, 19, 32, 33, 35, 37, 38, 45], [12, 13, 17, 18, 19, 21, 38, 40, 41, 42, 46, 47], [12, 14, 17, 20, 21, 22, 38, 39, 40, 43, 46, 48], [12, 15, 17, 19, 22, 23, 38, 39, 42, 44, 46, 49], [12, 19, 20, 22, 24, 25, 38, 39, 41, 43, 44, 51], [0, 12, 17, 20, 24, 26, 38, 39, 41, 45, 48, 53], [0, 1, 12, 17, 19, 25, 27, 38, 39, 41, 47, 49], [4, 9, 11, 17, 19, 20, 30, 31, 33, 39, 41, 46], [5, 10, 13, 17, 19, 20, 31, 32, 34, 38, 41, 46], [7, 14, 15, 17, 19, 20, 33, 34, 36, 38, 39, 46], [13, 14, 18, 19, 20, 22, 39, 41, 42, 43, 47, 48], [13, 15, 18, 21, 22, 23, 39, 40, 41, 44, 47, 49], [13, 16, 18, 20, 23, 24, 39, 40, 43, 45, 47, 50], [13, 20, 21, 23, 25, 26, 39, 40, 42, 44, 45, 52], [0, 1, 13, 18, 21, 25, 27, 39, 40, 42, 46, 49], [1, 2, 13, 18, 20, 26, 28, 39, 40, 42, 48, 50], [5, 10, 12, 18, 20, 21, 31, 32, 34, 40, 42, 47], [6, 11, 14, 18, 20, 21, 32, 33, 35, 39, 42, 47], [14, 15, 19, 20, 21, 23, 40, 42, 43, 44, 48, 49], [14, 16, 19, 22, 23, 24, 40, 41, 42, 45, 48, 50], [14, 17, 19, 21, 24, 25, 40, 41, 44, 46, 48, 51], [0, 14, 21, 22, 24, 26, 40, 41, 43, 45, 46, 53], [1, 2, 14, 19, 22, 26, 28, 40, 41, 43, 47, 50], [0, 2, 3, 14, 19, 21, 29, 40, 41, 43, 49, 51], [6, 11, 13, 19, 21, 22, 32, 33, 35, 41, 43, 48], [7, 12, 15, 19, 21, 22, 33, 34, 36, 40, 43, 48], [15, 16, 20, 21, 22, 24, 41, 43, 44, 45, 49, 50], [15, 17, 20, 23, 24, 25, 41, 42, 43, 46, 49, 51], [15, 18, 20, 22, 25, 26, 41, 42, 45, 47, 49, 52], [0, 1, 15, 22, 23, 25, 27, 41, 42, 44, 46, 47], [0, 2, 3, 15, 20, 23, 29, 41, 42, 44, 48, 51], [1, 3, 4, 15, 20, 22, 30, 41, 42, 44, 50, 52], [7, 12, 14, 20, 22, 23, 33, 34, 36, 42, 44, 49], [16, 17, 21, 22, 23, 25, 42, 44, 45, 46, 50, 51], [16, 18, 21, 24, 25, 26, 42, 43, 44, 47, 50, 52], [0, 16, 19, 21, 23, 26, 42, 43, 46, 48, 50, 53], [1, 2, 16, 23, 24, 26, 28, 42, 43, 45, 47, 48], [1, 3, 4, 16, 21, 24, 30, 42, 43, 45, 49, 52], [2, 4, 5, 16, 21, 23, 31, 42, 43, 45, 51, 53], [17, 18, 22, 23, 24, 26, 43, 45, 46, 47, 51, 52], [0, 17, 19, 22, 25, 26, 43, 44, 45, 48, 51, 53], [0, 1, 17, 20, 22, 24, 27, 43, 44, 47, 49, 51], [0, 2, 3, 17, 24, 25, 29, 43, 44, 46, 48, 49], [2, 4, 5, 17, 22, 25, 31, 43, 44, 46, 50, 53], [3, 5, 6, 17, 22, 24, 27, 32, 43, 44, 46, 52], [0, 18, 19, 23, 24, 25, 44, 46, 47, 48, 52, 53], [0, 1, 18, 20, 23, 26, 27, 44, 45, 46, 49, 52], [1, 2, 18, 21, 23, 25, 28, 44, 45, 48, 50, 52], [1, 3, 4, 18, 25, 26, 30, 44, 45, 47, 49, 50], [3, 5, 6, 18, 23, 26, 27, 32, 44, 45, 47, 51], [4, 6, 7, 18, 23, 25, 28, 33, 44, 45, 47, 53], [1, 19, 20, 24, 25, 26, 27, 45, 47, 48, 49, 53], [0, 1, 2, 19, 21, 24, 28, 45, 46, 47, 50, 53], [2, 3, 19, 22, 24, 26, 29, 45, 46, 49, 51, 53], [0, 2, 4, 5, 19, 26, 31, 45, 46, 48, 50, 51], [0, 4, 6, 7, 19, 24, 28, 33, 45, 46, 48, 52], [5, 7, 8, 19, 24, 26, 27, 29, 34, 45, 46, 48], [0, 2, 20, 21, 25, 26, 27, 28, 46, 48, 49, 50], [1, 2, 3, 20, 22, 25, 27, 29, 46, 47, 48, 51], [0, 3, 4, 20, 23, 25, 27, 30, 46, 47, 50, 52], [0, 1, 3, 5, 6, 20, 32, 46, 47, 49, 51, 52], [1, 5, 7, 8, 20, 25, 29, 34, 46, 47, 49, 53], [0, 6, 8, 9, 20, 25, 28, 30, 35, 46, 47, 49], [0, 1, 3, 21, 22, 26, 28, 29, 47, 49, 50, 51], [2, 3, 4, 21, 23, 26, 28, 30, 47, 48, 49, 52], [1, 4, 5, 21, 24, 26, 28, 31, 47, 48, 51, 53], [1, 2, 4, 6, 7, 21, 33, 47, 48, 50, 52, 53], [2, 6, 8, 9, 21, 26, 27, 30, 35, 47, 48, 50], [1, 7, 9, 10, 21, 26, 29, 31, 36, 47, 48, 50], [0, 1, 2, 4, 22, 23, 29, 30, 48, 50, 51, 52], [0, 3, 4, 5, 22, 24, 29, 31, 48, 49, 50, 53], [0, 2, 5, 6, 22, 25, 27, 29, 32, 48, 49, 52], [2, 3, 5, 7, 8, 22, 27, 34, 48, 49, 51, 53], [0, 3, 7, 9, 10, 22, 28, 31, 36, 48, 49, 51], [0, 2, 8, 10, 11, 22, 30, 32, 37, 48, 49, 51], [1, 2, 3, 5, 23, 24, 30, 31, 49, 51, 52, 53], [1, 4, 5, 6, 23, 25, 27, 30, 32, 49, 50, 51], [1, 3, 6, 7, 23, 26, 28, 30, 33, 49, 50, 53], [3, 4, 6, 8, 9, 23, 27, 28, 35, 49, 50, 52], [1, 4, 8, 10, 11, 23, 29, 32, 37, 49, 50, 52], [1, 3, 9, 11, 12, 23, 31, 33, 38, 49, 50, 52], [2, 3, 4, 6, 24, 25, 27, 31, 32, 50, 52, 53], [2, 5, 6, 7, 24, 26, 28, 31, 33, 50, 51, 52], [0, 2, 4, 7, 8, 24, 27, 29, 31, 34, 50, 51], [4, 5, 7, 9, 10, 24, 28, 29, 36, 50, 51, 53], [2, 5, 9, 11, 12, 24, 30, 33, 38, 50, 51, 53], [2, 4, 10, 12, 13, 24, 32, 34, 39, 50, 51, 53], [3, 4, 5, 7, 25, 26, 27, 28, 32, 33, 51, 53], [0, 3, 6, 7, 8, 25, 29, 32, 34, 51, 52, 53], [1, 3, 5, 8, 9, 25, 28, 30, 32, 35, 51, 52], [5, 6, 8, 10, 11, 25, 27, 29, 30, 37, 51, 52], [3, 6, 10, 12, 13, 25, 27, 31, 34, 39, 51, 52], [3, 5, 11, 13, 14, 25, 27, 33, 35, 40, 51, 52], [0, 4, 5, 6, 8, 26, 27, 28, 29, 33, 34, 52], [1, 4, 7, 8, 9, 26, 27, 30, 33, 35, 52, 53], [2, 4, 6, 9, 10, 26, 29, 31, 33, 36, 52, 53], [6, 7, 9, 11, 12, 26, 28, 30, 31, 38, 52, 53], [4, 7, 11, 13, 14, 26, 28, 32, 35, 40, 52, 53], [4, 6, 12, 14, 15, 26, 28, 34, 36, 41, 52, 53], [0, 1, 5, 6, 7, 9, 28, 29, 30, 34, 35, 53], [0, 2, 5, 8, 9, 10, 27, 28, 31, 34, 36, 53], [0, 3, 5, 7, 10, 11, 27, 30, 32, 34, 37, 53], [0, 7, 8, 10, 12, 13, 27, 29, 31, 32, 39, 53], [0, 5, 8, 12, 14, 15, 27, 29, 33, 36, 41, 53], [1, 2, 6, 7, 8, 10, 27, 29, 30, 31, 35, 36], [1, 3, 6, 9, 10, 11, 27, 28, 29, 32, 35, 37], [1, 4, 6, 8, 11, 12, 27, 28, 31, 33, 35, 38], [1, 8, 9, 11, 13, 14, 27, 28, 30, 32, 33, 40], [2, 3, 7, 8, 9, 11, 28, 30, 31, 32, 36, 37], [2, 4, 7, 10, 11, 12, 28, 29, 30, 33, 36, 38], [2, 5, 7, 9, 12, 13, 28, 29, 32, 34, 36, 39], [2, 9, 10, 12, 14, 15, 28, 29, 31, 33, 34, 41], [3, 4, 8, 9, 10, 12, 29, 31, 32, 33, 37, 38], [3, 5, 8, 11, 12, 13, 29, 30, 31, 34, 37, 39], [3, 6, 8, 10, 13, 14, 29, 30, 33, 35, 37, 40], [4, 5, 9, 10, 11, 13, 30, 32, 33, 34, 38, 39], [4, 6, 9, 12, 13, 14, 30, 31, 32, 35, 38, 40], [4, 7, 9, 11, 14, 15, 30, 31, 34, 36, 38, 41], [5, 6, 10, 11, 12, 14, 31, 33, 34, 35, 39, 40], [5, 7, 10, 13, 14, 15, 31, 32, 33, 36, 39, 41], [6, 7, 11, 12, 13, 15, 32, 34, 35, 36, 40, 41], [8, 9, 10, 13, 14, 18, 34, 38, 39, 42, 43, 44], [7, 8, 9, 12, 13, 17, 33, 37, 38, 41, 42, 43], [8, 10, 16, 17, 20, 21, 34, 35, 36, 40, 44, 47], [5, 8, 12, 16, 17, 18, 31, 32, 35, 36, 42, 44], [8, 11, 15, 19, 20, 21, 34, 35, 38, 39, 45, 47], [6, 8, 14, 15, 18, 19, 32, 33, 34, 38, 42, 45], [3, 5, 11, 12, 15, 16, 29, 30, 31, 35, 39, 42], [3, 6, 10, 14, 15, 16, 29, 30, 33, 34, 40, 42], [6, 7, 8, 11, 12, 16, 32, 36, 37, 40, 41, 42], [9, 10, 11, 14, 15, 19, 35, 39, 40, 43, 44, 45], [9, 11, 17, 18, 21, 22, 35, 36, 37, 41, 45, 48], [6, 9, 13, 17, 18, 19, 32, 33, 36, 37, 43, 45], [9, 12, 16, 20, 21, 22, 35, 36, 39, 40, 46, 48], [7, 9, 15, 16, 19, 20, 33, 34, 35, 39, 43, 46], [4, 6, 12, 13, 16, 17, 30, 31, 32, 36, 40, 43], [4, 7, 11, 15, 16, 17, 30, 31, 34, 35, 41, 43], [10, 11, 12, 15, 16, 20, 36, 40, 41, 44, 45, 46], [10, 12, 18, 19, 22, 23, 36, 37, 38, 42, 46, 49], [7, 10, 14, 18, 19, 20, 33, 34, 37, 38, 44, 46], [10, 13, 17, 21, 22, 23, 36, 37, 40, 41, 47, 49], [5, 7, 13, 14, 17, 18, 31, 32, 33, 37, 41, 44], [11, 12, 13, 16, 17, 21, 37, 41, 42, 45, 46, 47], [11, 13, 19, 20, 23, 24, 37, 38, 39, 43, 47, 50], [11, 14, 18, 22, 23, 24, 37, 38, 41, 42, 48, 50], [12, 13, 14, 17, 18, 22, 38, 42, 43, 46, 47, 48], [12, 14, 20, 21, 24, 25, 38, 39, 40, 44, 48, 51], [12, 15, 19, 23, 24, 25, 38, 39, 42, 43, 49, 51], [13, 14, 15, 18, 19, 23, 39, 43, 44, 47, 48, 49], [13, 15, 21, 22, 25, 26, 39, 40, 41, 45, 49, 52], [13, 16, 20, 24, 25, 26, 39, 40, 43, 44, 50, 52], [14, 15, 16, 19, 20, 24, 40, 44, 45, 48, 49, 50], [0, 14, 16, 22, 23, 26, 40, 41, 42, 46, 50, 53], [0, 14, 17, 21, 25, 26, 40, 41, 44, 45, 51, 53], [15, 16, 17, 20, 21, 25, 41, 45, 46, 49, 50, 51], [0, 1, 15, 17, 23, 24, 27, 41, 42, 43, 47, 51], [0, 1, 15, 18, 22, 26, 27, 41, 42, 45, 46, 52], [16, 17, 18, 21, 22, 26, 42, 46, 47, 50, 51, 52], [1, 2, 16, 18, 24, 25, 28, 42, 43, 44, 48, 52], [0, 1, 2, 16, 19, 23, 28, 42, 43, 46, 47, 53], [0, 17, 18, 19, 22, 23, 43, 47, 48, 51, 52, 53], [2, 3, 17, 19, 25, 26, 29, 43, 44, 45, 49, 53], [1, 2, 3, 17, 20, 24, 27, 29, 43, 44, 47, 48], [1, 18, 19, 20, 23, 24, 27, 44, 48, 49, 52, 53], [0, 3, 4, 18, 20, 26, 27, 30, 44, 45, 46, 50], [2, 3, 4, 18, 21, 25, 28, 30, 44, 45, 48, 49], [2, 19, 20, 21, 24, 25, 27, 28, 45, 49, 50, 53], [0, 1, 4, 5, 19, 21, 28, 31, 45, 46, 47, 51], [3, 4, 5, 19, 22, 26, 29, 31, 45, 46, 49, 50], [3, 20, 21, 22, 25, 26, 27, 28, 29, 46, 50, 51], [1, 2, 5, 6, 20, 22, 29, 32, 46, 47, 48, 52], [0, 4, 5, 6, 20, 23, 30, 32, 46, 47, 50, 51], [0, 4, 21, 22, 23, 26, 28, 29, 30, 47, 51, 52], [2, 3, 6, 7, 21, 23, 30, 33, 47, 48, 49, 53], [1, 5, 6, 7, 21, 24, 31, 33, 47, 48, 51, 52], [0, 1, 5, 22, 23, 24, 29, 30, 31, 48, 52, 53], [3, 4, 7, 8, 22, 24, 27, 31, 34, 48, 49, 50], [2, 6, 7, 8, 22, 25, 32, 34, 48, 49, 52, 53], [1, 2, 6, 23, 24, 25, 27, 30, 31, 32, 49, 53], [4, 5, 8, 9, 23, 25, 28, 32, 35, 49, 50, 51], [3, 7, 8, 9, 23, 26, 27, 33, 35, 49, 50, 53], [2, 3, 7, 24, 25, 26, 27, 28, 31, 32, 33, 50], [5, 6, 9, 10, 24, 26, 29, 33, 36, 50, 51, 52], [0, 4, 8, 9, 10, 24, 27, 28, 34, 36, 50, 51], [0, 3, 4, 8, 25, 26, 28, 29, 32, 33, 34, 51], [0, 6, 7, 10, 11, 25, 30, 34, 37, 51, 52, 53], [1, 5, 9, 10, 11, 25, 28, 29, 35, 37, 51, 52], [0, 1, 4, 5, 9, 26, 29, 30, 33, 34, 35, 52], [1, 7, 8, 11, 12, 26, 27, 31, 35, 38, 52, 53], [2, 6, 10, 11, 12, 26, 29, 30, 36, 38, 52, 53], [0, 1, 2, 5, 6, 10, 30, 31, 34, 35, 36, 53], [0, 2, 8, 9, 12, 13, 27, 28, 32, 36, 39, 53], [0, 3, 7, 11, 12, 13, 27, 30, 31, 37, 39, 53], [1, 2, 3, 6, 7, 11, 27, 31, 32, 35, 36, 37], [1, 3, 9, 10, 13, 14, 27, 28, 29, 33, 37, 40], [1, 4, 8, 12, 13, 14, 27, 28, 31, 32, 38, 40], [2, 3, 4, 7, 8, 12, 28, 32, 33, 36, 37, 38], [2, 4, 10, 11, 14, 15, 28, 29, 30, 34, 38, 41], [2, 5, 9, 13, 14, 15, 28, 29, 32, 33, 39, 41], [3, 4, 5, 8, 9, 13, 29, 33, 34, 37, 38, 39], [4, 5, 6, 9, 10, 14, 30, 34, 35, 38, 39, 40], [5, 6, 7, 10, 11, 15, 31, 35, 36, 39, 40, 41]]
private def masksData : Array Nat := #[4587025178880, 9174050357760, 18348100715520, 36696201431040, 73392402862080, 146784805724160, 293569611448320, 587139222896640, 1174278445793280, 2348556891586560, 4697113783173120, 9394227432128513, 774056354775043, 1548112709550086, 3096225284882445, 6192450569764890, 12384901139529780, 6755403903795304, 13510807807590608, 9007217105699233, 35836134210, 71672268420, 143344536840, 286689073680, 573378147360, 1146756294720, 2293512589440, 13692355928832, 22660247921920, 41008348571904, 142575737864448, 582930154987776, 1170069377818880, 9011769771139233, 4554141835842, 4455491808264, 5126043571488, 5665061980480, 6846177964416, 27384711857664, 45320495843840, 82016697143808, 285151475728896, 1165860309975552, 2340138755637760, 9141167014210, 9108283671684, 8910983616528, 10252087142976, 11330123960960, 54769423715328, 90640991687680, 164033394287616, 570302951457792, 2331720619951104, 4680277511275520, 18282334028420, 18216567343368, 17821967233056, 20504174285952, 109538847430656, 181281983375360, 328066788575232, 1140605902915584, 4663441239902208, 9360554888333313, 36564668056840, 36433134686736, 35643934466112, 219077694861312, 362563966750720, 656133577150464, 2281211805831168, 9326882345586689, 706711267184643, 73129336113680, 72866269373472, 71287868932224, 438155389722624, 725127933501440, 1312267154300928, 4562423611662336, 639366181691395, 1413422534369286, 146258672227360, 145732538746944, 876310779445248, 1450255867002880, 2624534308601856, 9124847089106945, 1278732363382790, 2826844934520845, 292517344454720, 291465077493888, 1752621558890496, 2900511734005760, 5249068617203712, 235295668731907, 2557464592547853, 5653689869041690, 585034688909440, 3505243117780992, 5801023468011520, 10498137100189697, 470591337463814, 5114929185095706, 11307379738083380, 7010486235561984, 11602046801805313, 2981875690897411, 941182540709901, 10229858370191412, 4600361100902504, 14020972336906241, 5189695094128643, 5963751381794822, 1882365081419802, 2445318365118568, 9200722201805008, 10027546298548226, 10379390054039559, 11927502763589644, 3764730028621877, 4890636596019409, 387046028345760, 2040694087614469, 2744381732814862, 5840607017697305, 7529459923026027, 9781273192038818, 774091922473793, 4081388041011211, 5488763465629724, 11681214035394610, 15058919846052054, 1548148008813380, 1548183844947586, 8162775947804695, 10977526797041721, 5348029561307237, 12103441316839852, 3096295883409033, 3096367555677445, 16325551895609390, 3940655218819186, 10696059122614474, 6192484258415448, 6192591766818066, 6192735111354890, 14636705415954524, 7881310437638372, 3377719735746965, 12384968516830896, 12385183533636132, 12385470222709780, 11259012456644792, 15762620741059017, 6755439471493930, 6755538658397536, 6755968692008008, 6756542070155304, 4503626403807601, 13510843106853778, 13510878942987860, 13511077316795072, 13511937384016016, 13513084140310608, 9007252673397475, 9007287704225573, 9007359376493737, 9007756124108161, 9009476258550049, 106971530694, 177033186890, 320377723218, 1113872952066, 213943061388, 354066373780, 640755446436, 2227745904132, 427886122776, 708132747560, 1281510892872, 855772245552, 1416265495120, 2563021785744, 1711544491104, 2832530990240, 3423088982208, 31628139456256, 15814069728128, 159549448455424, 22099754684704, 176798037477632, 39887362113856, 4985920264232, 5524938671176, 7907034864064, 63256278912512, 319098896910848, 44199509369408, 353596074955264, 79774724227712, 9971840528464, 11049877342352, 126512557825024, 638197793821696, 88399018738816, 707192149910528, 19943681056928, 253025115650048, 1276395587643392, 1414384299821056, 506050231300096, 2552791175286784, 2828768599642112, 1012100462600192, 5105582350573568, 5657537199284224, 2024200925200384, 10211164566929409, 11315074264350721, 4048401850400768, 2407930624376835, 4615750019219459, 8096803700801536, 4815861248753670, 9231499904221191, 16193607267385345, 9631722497507340, 448601433178126, 14372816159506434, 1249046485532697, 897202866356252, 10731233943748612, 2498092836847667, 1794405732712504, 3448069512232968, 4996185673695334, 3588811331207281, 6896138890248209, 9992371347390668, 7177622662414562, 13792277646278691, 1970344319517080, 14355245324829124, 9570156917293126, 3940688639034160, 10696092274393992, 1125915459321996, 7881377278068320, 3377786039306001, 2251830784426265, 15762754421918913, 6755572078612002, 4503661434634803, 13511110468573570, 13511144157224004, 9007322735051879, 9007822427665157, 9007889804966025, 247094839502, 1246480066058, 1381234667794, 494189679004, 2492960132116, 2762469335588, 988379358008, 1976758716016, 3953517432032]
private def masks (q : Nat) := masksData[q]?.getD 0
private def syndromeData : Array Nat := #[3325420910639540633099316419485080330066451859966099618442093890764105088260096, 26603367285116325064794531399450359090435696629298090659763728178576089865564160, 212826938280930600518356251918787531772301273234631208420609830491369961009799168, 279762313699303394782160401296471655857045415313203109637115410325705888935100416, 815245317046285748929804256994166170766946259790624099014179116404623203748904960, 1779118561209814627403242787484187962178277174373312397962065110434126531530522624, 1427269756745244328374696638349951086623444977238710047493385354207389108361625600, 983901308608917625931211707401498845919228906154182214183041586921556077410254848, 282660108614586815684538424508215697942332539323481763014340902888790980151476225, 838427676368553116121920861991841383268157230775800048285966389401800834334851074, 1490293038271906428643139563782831148152588331634352016327632454604790341354651652, 1013803163306167296103782137184752539838310490630967168919815246918383015292829704, 47590548676537050283442326170827415892341045092638142625810046283942638531903504, 380724389412296407087887058330239254417756602474937846900233267826424411112603681, 674373127718135572050598913699437666244232578595813031433656136074939190640377922, 1126425444100660340162671708343876965351066023613308163542128980365530414706589829, 387129729669265633349720052256562683701029467352151341859411154960651, 3097039958046268684812463086727656004216659993062480038812097303282198, 24776317179184754754069686776397830169591883139470561845249192356742188, 198210531971677661546575761386204764028623034421070534555738650728990808, 1585684256795148280392363812359573819897672705268796871856848726701117616, 12685474054287960712844757174426214260606689822013933046471718596492927328, 101483792438080668033754106304465425855384232023507063874510884386459632320, 811870339510886691633934768666543209259088484052315038625399827789393200512, 6494962716092852799022102370519236651770798086344872400783441278643136957184, 51959701728742822392176818966672202689951312257943292445746239553715390518784, 415677613829942579137414551894549427969845862349061006018007393408294662188032, 28837347269772695372832157527497677747408655074796599959505421878706996566953984, 230698778158181562982657260977886781869341146753494431602711109268880688319569920, 422737032717311094496568474399031862542798942688454136488552675044204954239123456, 536189876642205937280379226217894458533182765316677524773252448096614132489420800, 969528230525317543610044115616588969623281343572107493316350428915748460633849856, 167675483945786159547647181128456202418207681104264883804935131605161877243559936, 392835076534194997808305595648879869986873230910574336532977290244864861012230144, 771258624693324292136860677692874442291948233641220382475063398987603854179696641, 1427225022386122970678293176724553640995391994145113647338721620379661491256688643, 983543433735946763708805326748066434163710123842515472765326847442014287960211462, 279797109630819934780436617070766941988018514862294986248912366370422831718596621, 815523684498418066698065209920029182203517301846197345966271767120707021636108314, 1781345500826873169867592807714673718343659654412552175725380798197805064642363444, 1445085273681712675055896492824129748711771735397371720574589009692631878319734888, 1126425444100664404141540258205432984084640917309640701912193084593449074142740688, 419638320941903237661137562470953568977199341019323727862972784050593, 3357109079715296638749539042066859412142939032419700084473920810386242, 26856873341954339991612643906749488636463780135597029445234391305422468, 214854979793216694510850706578487366329602263094329805955816318671260936, 1718839839926659290754353523084527892457066404854669606669238983395908112, 13750718721804413828646544181384724696860629267438327399036394385956680736, 110005749777730211546890705277471066086363000158212905977315293685090379840, 880045998222323773788403339303055242561542327419325377101096436969779548288, 7040367985784349456257850935611928348179191660578795169724472933219228033280, 56322943886274795650062807487451843780499282026082927596419883156669991174656, 450583551090198365200502460063225437928202175348164531988293615154678100034560, 3604668408721586921604019684990576808707545874609910160694559173418626382104576]
private def syndrome (q : Nat) := syndromeData[q]?.getD 0
private def logicalData : Array Nat := #[3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 1, 3, 1, 1, 1, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def logical (q : Nat) := logicalData[q]?.getD 0
private def rows (r : Nat) : List Nat := rowsData[r]?.getD []
private def baseSynData : Array Nat := #[546816, 1093632, 2187264, 4374528, 8749056, 17498112, 34996224, 69992448, 5767169, 11534338, 23068676, 46137352, 92274704, 50331681, 100663362, 67108997, 267, 534, 1068, 2136, 4272, 8544, 17088, 34176, 68352, 136704, 273408, 1708032, 3416064, 6832128, 13664256, 27328512, 54657024, 109314048, 84410369, 34603011, 69206022, 4194317, 8388634, 16777268, 33554536, 67109072, 417, 834, 1668, 3336, 6672, 13344, 26688, 53376, 106752, 213504, 427008, 854016]
private def baseSyn (j : Nat) : Nat := baseSynData[j]?.getD 0
private def picksData : Array (List Nat) := #[[0], [1], [2], [3], [4], [5], [6], [7], [8], [9], [10], [11], [12], [13], [14], [15], [16], [17], [18], [19], [20], [21], [22], [23], [24], [25], [26], [0, 1], [0, 2], [0, 3], [0, 5], [0, 7], [0, 8], [0, 19], [0, 20], [0, 22], [0, 24], [0, 25], [0, 26], [1, 2], [1, 3], [1, 4], [1, 6], [1, 8], [1, 9], [1, 20], [1, 21], [1, 23], [1, 25], [1, 26], [2, 3], [2, 4], [2, 5], [2, 7], [2, 9], [2, 10], [2, 21], [2, 22], [2, 24], [2, 26], [3, 4], [3, 5], [3, 6], [3, 8], [3, 10], [3, 11], [3, 22], [3, 23], [3, 25], [4, 5], [4, 6], [4, 7], [4, 9], [4, 11], [4, 12], [4, 23], [4, 24], [4, 26], [5, 6], [5, 7], [5, 8], [5, 10], [5, 12], [5, 13], [5, 24], [5, 25], [6, 7], [6, 8], [6, 9], [6, 11], [6, 13], [6, 14], [6, 25], [6, 26], [7, 8], [7, 9], [7, 10], [7, 12], [7, 14], [7, 15], [7, 26], [8, 9], [8, 10], [8, 11], [8, 13], [8, 15], [8, 16], [9, 10], [9, 11], [9, 12], [9, 14], [9, 16], [9, 17], [10, 11], [10, 12], [10, 13], [10, 15], [10, 17], [10, 18], [11, 12], [11, 13], [11, 14], [11, 16], [11, 18], [11, 19], [12, 13], [12, 14], [12, 15], [12, 17], [12, 19], [12, 20], [13, 14], [13, 15], [13, 16], [13, 18], [13, 20], [13, 21], [14, 15], [14, 16], [14, 17], [14, 19], [14, 21], [14, 22], [15, 16], [15, 17], [15, 18], [15, 20], [15, 22], [15, 23], [16, 17], [16, 18], [16, 19], [16, 21], [16, 23], [16, 24], [17, 18], [17, 19], [17, 20], [17, 22], [17, 24], [17, 25], [18, 19], [18, 20], [18, 21], [18, 23], [18, 25], [18, 26], [19, 20], [19, 21], [19, 22], [19, 24], [19, 26], [20, 21], [20, 22], [20, 23], [20, 25], [21, 22], [21, 23], [21, 24], [21, 26], [22, 23], [22, 24], [22, 25], [23, 24], [23, 25], [23, 26], [24, 25], [24, 26], [25, 26], [0, 1, 2], [0, 1, 26], [0, 2, 5], [0, 2, 24], [0, 3, 5], [0, 3, 25], [0, 22, 24], [0, 22, 25], [0, 25, 26], [1, 2, 3], [1, 3, 6], [1, 3, 25], [1, 4, 6], [1, 4, 26], [1, 23, 25], [1, 23, 26], [2, 3, 4], [2, 4, 7], [2, 4, 26], [2, 5, 7], [2, 24, 26], [3, 4, 5], [3, 5, 8], [3, 6, 8], [4, 5, 6], [4, 6, 9], [4, 7, 9], [5, 6, 7], [5, 7, 10], [5, 8, 10], [6, 7, 8], [6, 8, 11], [6, 9, 11], [7, 8, 9], [7, 9, 12], [7, 10, 12], [8, 9, 10], [8, 10, 13], [8, 11, 13], [9, 10, 11], [9, 11, 14], [9, 12, 14], [10, 11, 12], [10, 12, 15], [10, 13, 15], [11, 12, 13], [11, 13, 16], [11, 14, 16], [12, 13, 14], [12, 14, 17], [12, 15, 17], [13, 14, 15], [13, 15, 18], [13, 16, 18], [14, 15, 16], [14, 16, 19], [14, 17, 19], [15, 16, 17], [15, 17, 20], [15, 18, 20], [16, 17, 18], [16, 18, 21], [16, 19, 21], [17, 18, 19], [17, 19, 22], [17, 20, 22], [18, 19, 20], [18, 20, 23], [18, 21, 23], [19, 20, 21], [19, 21, 24], [19, 22, 24], [20, 21, 22], [20, 22, 25], [20, 23, 25], [21, 22, 23], [21, 23, 26], [21, 24, 26], [22, 23, 24], [23, 24, 25], [24, 25, 26]]
private def picks (r : Nat) : List Nat := picksData[r]?.getD []
private noncomputable def cert1part0 : Tree := .p 3 [.p 4 [.p 6 [.p 1 [.p 23 [.d [14,18],.d [20,14],.d [16,22],.d [25,26],.d [1,22]],.d [3,20,14],.d [4,20,14],.d [25,14,193],.d [20,26,14],.d [3,4,23],.d [6,20,24]],.d [25,8,14,185],.p 25 [.d [26,9,22],.d [5,17,20],.d [20,26,9],.d [17,23,7],.d [17,1,7],.d [6,3,17]],.d [3,14,26,20],.d [25,91,97,73],.d [25,91,8,185],.d [11,17,38,265]],.p 23 [.d [2,6,16,20],.p 2 [.d [24,240,219],.d [21,0,6],.d [3,21,9],.d [26,22,9],.d [3,21,9],.d [4,21,200],.d [21,7,200]],.p 1 [.d [15,26,9],.d [3,15,9],.d [20,6,2],.d [25,15,21],.d [23,3,4],.d [25,2,8]],.d [20,16,2,6],.p 20 [.d [12,47,18],.d [25,2,14],.d [18,47,14],.d [21,17,6],.d [18,25,2]],.d [4,3,20,14]],.p 12 [.d [23,7,13,17],.d [9,5,248,265],.d [4,9,20,84],.d [10,23,126,188],.p 5 [.d [15,24,6],.d [3,15,78],.d [13,17,23],.d [4,2,15],.d [3,17,75],.d [6,0,15]]],.p 3 [.p 0 [.d [19,8,25],.d [5,20,14],.d [2,20,6],.d [19,20,6],.d [1,22,222],.d [3,20,14],.d [61,7,20]],.d [1,5,22,114],.d [2,6,256,239],.d [69,39,264,243],.d [1,22,73,101]],.p 23 [.d [2,6,16,20],.d [17,21,193,212],.d [15,183,6,56],.d [20,2,16,6],.d [20,24,212,229]],.p 23 [.d [16,20,59,217],.d [259,59,223,236],.p 7 [.d [2,15,193],.d [6,232,158],.d [26,14,211],.d [5,15,26],.d [2,72,99],.d [74,26,232]],.d [20,16,59,217],.p 20 [.d [74,260,255],.d [25,7,158],.d [18,193,14],.d [21,7,17],.d [1,18,22]]],.p 12 [.d [23,9,13,188],.d [11,148,197,265],.d [5,9,23,55],.d [7,11,23,17]]],.p 0 [.p 19 [.d [4,8,245,262],.d [17,4,8,21],.d [17,21,4,8],.d [0,4,252,243],.d [22,18,4,8]],.p 20 [.d [12,25,8,260],.d [1,5,14,18],.d [25,4,8,14],.d [25,13,4,158],.d [175,4,8,14],.p 0 [.d [17,2,6],.d [19,193,251],.d [3,22,202],.d [7,158,259]]],.p 20 [.d [1,7,13,17],.d [25,2,8,14],.d [17,23,2,6],.d [1,13,17,7],.d [22,23,227,219],.d [0,25,4,14]],.p 19 [.d [20,26,8,14],.d [24,20,8,14],.d [24,34,160,94],.d [11,24,34,160]],.p 25 [.d [20,4,8,14],.d [26,17,219,227],.d [22,4,8,245],.d [26,161,8,142],.d [3,17,191,220]],.p 3 [.d [20,32,4,14],.d [2,20,32,14],.d [25,30,14,204],.d [1,11,22,174]],.p 20 [.d [1,5,158,244],.d [25,61,14,204],.d [17,61,21,220],.d [1,5,18,14],.d [22,1,7,67]]],.p 2 [.p 22 [.d [6,10,20,24],.d [19,4,10,142],.d [19,20,4,10],.d [14,10,202,263],.d [14,20,4,10],.d [3,0,14,75]],.p 0 [.d [22,4,10,168],.d [20,24,6,10],.d [19,5,142,174],.d [25,193,244,254],.d [3,2,20,14],.d [20,8,26,14]],.p 1 [.d [21,6,10,183],.d [20,26,5,9],.d [0,10,14,269],.d [2,20,26,14],.d [3,4,20,14],.p 20 [.d [5,254,248],.d [25,8,14],.d [0,17,219],.d [21,251,5],.d [22,23,8]]],.p 1 [.p 4 [.d [24,6,10],.d [12,23,6],.d [1,3,14],.d [2,23,42],.d [23,5,14],.d [12,23,11]],.d [21,4,25,10],.d [0,21,4,10],.d [3,20,26,14],.d [4,20,8,14]],.p 3 [.d [1,22,69,231],.d [0,4,64,14],.d [0,4,228,249]],.p 24 [.d [55,169,6,174],.d [4,17,67,216],.d [0,55,14,48],.d [16,55,6,20],.d [260,200,147,88],.d [0,26,55,14]],.p 4 [.d [26,5,9,20],.p 12 [.d [6,232,254],.d [10,20,6],.d [4,11,17],.d [5,9,10],.d [7,20,110]],.d [3,1,7,17],.d [26,5,72,20],.d [7,11,30,17]]],.p 0 [.p 19 [.p 2 [.d [22,4,16],.d [0,4,14],.d [1,24,14],.d [1,24,14],.d [5,251,139],.d [4,10,14]],.d [2,6,256,239],.p 22 [.d [14,2,127],.d [17,181,6],.d [158,2,23],.d [2,68,84]],.d [0,158,4,244],.d [2,6,256,239]],.p 22 [.d [2,6,256,239],.d [5,14,200,256],.d [19,2,20,6],.d [2,14,182,127],.d [2,14,20,84]],.p 22 [.p 20 [.d [26,82,230],.d [17,4,182],.d [1,7,67],.d [15,21,4],.d [22,23,6],.d [0,25,15]],.d [2,14,20,84],.d [19,7,263,135],.d [158,23,230,220],.d [14,24,200,165]],.p 19 [.d [2,20,6,16],.d [22,18,199,215],.d [2,6,256,239],.d [22,11,26,56]],.p 2 [.d [25,4,254,244],.p 22 [.d [25,9,15],.d [19,25,9],.d [20,14,204],.d [24,223,245]],.d [25,4,251,229],.d [1,24,30,14],.d [1,22,10,269]],.p 2 [.d [5,20,14,58],.d [22,1,5,224],.d [1,22,5,224],.d [22,53,186,102],.d [5,22,9,174]]],.p 1 [.p 6 [.d [1,14,207,263],.d [8,17,21,30],.p 7 [.d [0,2,17],.d [4,17,21],.d [8,64,21],.d [6,4,185],.d [212,0,17],.d [2,224,247],.d [12,265,248]],.d [3,5,65,17],.d [69,17,21,94],.d [1,63,17,265],.p 65 [.d [63,9,21],.d [224,251,241],.d [4,13,44],.d [125,256,117]]],.p 23 [.p 20 [.d [12,25,16],.d [15,26,235],.d [0,22,18],.d [25,13,158],.d [23,251,229],.d [1,0,15]],.p 4 [.d [1,14,24],.d [12,48,195],.d [2,5,20],.d [6,26,20],.d [12,11,24]],.p 22 [.p 25 [.d [20,17],.d [260,0],.d [22,17],.d [23,183],.d [1,20],.d [3,5]],.d [20,19,232],.d [2,15,25],.d [19,15,182],.d [14,24,197]],.p 20 [.d [12,184,185],.d [164,24,14],.d [22,0,16],.d [263,164,251],.d [1,0,16]],.p 20 [.d [255,142,118],.d [186,200,14],.d [22,0,18],.d [158,259,244],.d [1,25,18]]],.p 2 [.d [207,212,254,203],.d [0,4,228,249],.d [1,4,21,17],.d [23,5,54,173],.d [4,10,20,14]],.p 0 [.d [25,62,251,195],.d [23,42,17,211],.d [2,25,62,256],.d [19,25,62,251],.d [25,61,185,14]],.p 2 [.d [20,42,24,229],.d [0,21,42,17],.d [20,26,5,14],.d [20,26,10,14]],.p 20 [.d [12,8,256,268],.d [25,8,14,185],.d [0,22,174,9],.d [261,109,268,103],.p 22 [.p 8 [.d [6,61],.d [15,9],.d [11,251],.d [0,9],.d [3,62],.d [15,13]],.d [2,21,15],.d [21,158,8],.d [25,14,192]]]],.p 4 [.p 23 [.d [5,14,20,26],.d [1,5,253,236],.p 22 [.d [211,265,192],.d [20,19,5],.d [2,15,25],.d [19,15,182],.d [14,197,232]],.d [20,5,16,185],.d [18,14,192,211]],.p 1 [.d [23,2,69,14],.d [2,6,256,239],.p 0 [.d [20,2,19],.d [25,2,14],.d [5,26,9],.d [2,19,69],.d [2,63,160]],.d [25,21,44,30],.d [2,6,25,256]],.p 12 [.p 25 [.d [20,206,230],.d [5,17,219],.d [1,17,207],.d [22,58,13],.d [23,17,26],.d [1,0,17]],.p 64 [.d [63,20,14],.d [65,7,20],.d [2,20,14],.d [12,5,20],.d [7,127,25]],.d [4,65,17,207],.d [5,64,20,126],.p 15 [.d [14,260,37],.d [48,256,265],.d [64,206,211],.d [23,17,265],.d [63,144,248],.d [64,20,228]]],.p 2 [.p 22 [.d [25,15,21],.d [0,17,21],.d [260,85,251],.d [23,14,197],.d [24,14,20]],.d [71,48,256,265],.p 1 [.d [26,36,14],.d [6,21,268],.d [0,21,17],.d [6,25,21]],.d [7,24,214,20]],.p 5 [.d [24,78,20,222],.d [25,53,218,235],.d [0,63,14,209],.d [74,190,225,265]],.p 5 [.d [12,65,0,209],.d [6,12,197,232],.d [82,0,65,48],.p 65 [.d [63,25,224],.d [25,223,236],.d [6,64,197],.d [13,64,260]]]],.p 11 [.p 4 [.d [23,10,14,197],.d [2,6,16,20],.d [6,10,16,20],.d [2,5,14,20],.d [10,26,14,20],.d [11,12,112,151]],.p 8 [.p 5 [.d [0,4,14],.d [219,240,261],.d [2,260,161],.d [8,0,4],.d [4,10,13]],.d [10,4,14,20],.d [5,6,18,192],.d [1,104,236,253],.d [16,69,86,20]],.p 8 [.d [5,20,88,236],.p 6 [.d [1,12,37],.d [114,135,155],.d [4,224,14],.d [8,1,12],.d [11,9,13]],.d [5,6,192,253],.d [10,14,202,203],.d [6,10,16,20]],.p 4 [.d [23,219,107,197],.d [2,13,17,190],.p 12 [.d [114,5,249],.d [9,5,20],.d [8,256,262],.d [10,5,14]],.d [2,8,260,139],.d [6,10,83,269]],.p 4 [.d [6,10,19,23],.d [1,19,224,232],.d [12,6,153,170],.d [2,5,14,18],.d [8,14,26,20]]]]
private noncomputable def cert1part1 : Tree := .p 8 [.p 3 [.p 0 [.p 19 [.d [1,14,24],.d [16,194,201],.d [22,16,1],.d [0,151,45],.d [11,17,1]],.d [20,14,210,218],.d [22,1,7,16],.d [19,9,263,135],.p 22 [.d [9,248,263],.d [24,14,191],.d [19,251,110],.d [20,14,127],.d [24,25,14],.d [0,3,14]],.d [20,193,14,58],.d [8,25,260,254]],.p 0 [.d [22,1,5,16],.d [20,10,14,24],.d [5,20,9,26],.d [19,2,20,96],.d [25,2,16,224],.d [3,20,14,102],.d [2,8,20,14]],.p 2 [.p 1 [.d [9,256,266],.d [6,20,16],.d [2,20,14],.d [0,9,21],.d [2,20,14],.d [3,4,20],.d [6,20,211]],.d [22,1,7,16],.p 22 [.d [4,16,20],.d [0,4,14],.d [19,4,20],.d [14,205,267],.d [14,20,4]],.p 22 [.d [9,21,15],.d [0,9,21],.d [19,9,20],.d [14,26,232],.d [14,20,24]],.d [1,22,5,16],.d [1,22,7,16]],.p 0 [.p 19 [.d [22,9,174],.d [22,4,16],.d [4,17,21],.d [0,22,151],.d [11,22,74]],.d [5,20,14,58],.d [2,20,16,96],.p 19 [.d [4,20,14],.d [24,20,9],.d [22,26,151],.d [11,24,20]],.p 1 [.d [20,4,14],.d [23,6,17],.d [2,25,204],.d [2,25,14],.d [25,32,4]],.d [5,23,212,17]],.p 0 [.d [22,1,5,16],.p 1 [.d [23,6,17],.d [25,9,260],.d [2,6,20],.d [0,25,6],.d [2,20,42],.d [20,63,160]],.d [2,25,16,224],.d [19,5,25,9],.p 30 [.d [4,151,231],.p 32 [.d [31,13],.d [1,92],.p 3 [],.d [9,15]],.d [2,6,181],.d [12,6,16]],.d [25,63,14,256]],.p 11 [.d [14,18,80,192],.d [4,8,14,20],.d [6,10,0,122],.d [10,14,202,263]]],.p 6 [.p 1 [.p 5 [.d [0,9,13],.d [3,9,13],.d [12,25,16],.d [4,25,13],.d [3,6,16],.d [8,0,214],.d [12,25,16]],.d [4,25,251,229],.p 0 [.d [20,19,9],.d [25,9,13],.d [2,13,17],.d [19,5,9],.d [2,49,13],.d [8,26,14]],.d [20,16,207,217],.d [3,4,20,14],.d [6,8,20,77]],.p 5 [.d [25,243,189,222],.d [3,7,13,17],.p 12 [.d [4,139,251],.d [9,20,96],.d [9,11,20],.d [5,10,20],.d [4,13,17]],.d [4,13,17,198],.d [6,3,16,20],.d [8,33,175,159],.p 12 [.d [7,13,17],.d [7,20,225],.d [4,11,17],.d [10,14,20]]],.p 3 [.p 9 [.d [1,14,60],.d [12,16,22],.d [6,1,8],.d [2,14,20],.d [11,12,112],.d [22,234,242]],.p 5 [.d [0,9,13],.d [25,12,2],.d [25,4,14],.d [8,25,2],.d [12,25,2]],.p 25 [.d [0,9,13],.d [5,9,20],.d [0,9,13],.d [37,17,23],.d [1,17,13]],.d [1,14,207,263],.d [8,25,73,235]],.p 4 [.d [5,9,265,248],.d [1,7,13,17],.d [74,197,179,232],.d [1,3,7,13],.d [72,24,224,241],.d [5,11,26,91]],.p 8 [.d [1,7,90,17],.d [7,1,90,17],.d [89,3,91,20],.d [1,5,236,253]],.p 11 [.d [9,5,20,138],.d [8,3,9,20],.d [4,224,135,155],.d [9,5,244,257]]],.p 7 [.p 0 [.d [10,16,22,26],.d [5,20,9,26],.d [19,20,218,206],.p 1 [.d [20,26,9],.d [6,251,10],.d [25,4,251],.d [25,9,21],.d [26,2,14],.d [8,6,2]],.d [3,20,26,9],.d [8,5,20,26]],.p 12 [.p 4 [.d [5,26,9],.d [1,5,14],.d [1,3,13],.d [2,215,13],.d [7,26,13],.d [12,11,112]],.d [20,16,217,207],.d [11,5,112,151],.d [4,227,17,136],.d [7,20,16,55]],.p 6 [.d [1,10,16,37],.d [5,16,20,205],.d [7,4,16,20],.d [8,1,231,252],.p 11 [.p 14 [.d [13,17],.d [16,20],.d [19,15],.d [7,12],.d [9,15]],.d [8,3,14],.d [4,12,98],.d [224,19,125]]],.d [6,4,10,16,20],.p 8 [.d [6,0,224,16],.d [11,0,72,105],.d [223,0,234,232]],.p 98 [.p 2 [.d [13,36,196],.d [4,223,21],.d [5,224,21],.d [1,13,17],.d [0,3,21],.d [4,5,21]],.p 2 [.p 16 [.d [99,21],.d [17,19],.d [204,180],.d [8,99],.d [98,9],.d [11,19]],.d [4,223,22],.d [5,224,16],.d [1,16,22],.d [0,3,16],.d [4,5,22]],.p 19 [.d [2,239,256],.d [16,26,22],.d [0,16,112],.d [0,26,151],.d [11,17,21]],.d [6,11,99,2],.d [101,240,261,189]],.p 12 [.p 109 [.d [4,231,52],.d [8,6,112],.d [12,5,15],.d [14,10,239]],.p 20 [.d [144,256,262],.d [0,246,250],.p 246 [.d [14,234],.d [20,15],.d [1,24],.d [17,21],.d [231,234]],.d [234,141,161],.d [144,196,164],.d [0,246,1]],.d [4,11,144,262],.d [9,5,120,255]]],.p 0 [.p 19 [.p 5 [.d [0,9,66],.d [3,7,24],.d [12,24,98],.d [4,14,198],.d [3,6,24],.d [12,24,135]],.d [5,16,22,26],.d [17,21,86,210],.d [151,5,22,26],.d [11,191,246,267]],.p 7 [.p 0 [.d [19,20,2],.d [1,24,14],.d [3,20,24]],.d [12,25,151,73],.p 6 [.d [1,244,158],.d [5,20,16],.d [7,4,25],.d [8,223,25],.d [11,14,25]],.d [6,4,20,16],.d [98,10,20,24],.d [231,72,25,236]],.p 5 [.d [3,20,9,26],.d [7,20,16,55],.p 4 [.d [9,248,265],.d [2,20,14],.d [3,215,24],.d [7,24,20],.d [11,12,24]],.d [3,6,20,16],.d [12,16,189,197]],.p 19 [.d [5,20,26,9],.d [7,24,34,160],.d [5,26,151,20],.d [11,5,26,17]],.p 5 [.d [29,14,192,202],.d [12,25,151,73],.d [7,25,16,55],.d [29,7,202,16],.d [7,25,227,55]],.p 3 [.d [5,9,248,265],.d [7,20,16,55],.d [5,1,22,16],.d [25,2,14,256],.d [8,5,11,20]]],.p 6 [.p 14 [.p 227 [.d [12,21,25],.d [262,144,256],.d [11,12,20],.d [12,223,20],.d [11,16,20]],.p 15 [.d [227,22,26],.p 20 [.d [17,23],.d [0,18],.d [1,18],.d [227,21],.d [15,175],.d [1,0]],.d [25,243,251],.d [12,14,20],.d [8,13,63],.d [16,20,102]],.d [6,16,20,71],.p 19 [.p 21 [.d [19,25],.d [1,22],.d [20,26],.d [227,22],.d [16,20],.d [1,22]],.d [16,112,262],.d [0,16,112],.d [0,151,112],.d [11,17,21]],.d [6,11,17,216],.d [7,15,25,206],.p 9 [.d [1,196,210],.d [12,17,233],.d [7,226,25],.d [11,12,71]]],.p 1 [.p 7 [.d [0,9,21],.d [5,9,21],.d [6,223,26],.d [2,17,23],.d [9,231,21]],.d [7,20,16,213],.d [9,0,85,243],.d [9,20,26,138],.d [9,3,20,138]],.p 1 [.p 3 [.d [5,16,22],.d [25,10,14],.d [5,14,23],.d [1,5,14],.d [8,5,11]],.d [9,3,203,248],.p 0 [.d [20,3,19],.d [25,251,110],.d [5,14,26],.d [5,19,142],.d [5,22,16]],.d [40,20,14,26],.d [4,25,251,229]],.p 7 [.p 0 [.d [1,16,22],.d [5,1,91],.d [19,1,142],.d [25,91,4],.d [1,22,16]],.d [5,26,91,20],.d [9,231,38,265],.d [12,26,198,16]],.p 11 [.p 1 [.d [10,244,266],.d [9,20,73],.d [0,228,236],.d [20,26,208],.d [3,4,20]],.d [8,3,81,20],.d [104,1,236,253],.d [104,19,198,203]]],.p 11 [.p 3 [.d [104,9,194,260],.d [10,106,20,206],.d [0,104,17,206],.d [104,206,221,267],.d [5,6,106,20]],.p 3 [.d [10,4,106,20],.d [5,224,110,251],.d [10,0,4,106],.p 10 [.d [9,41,246],.d [9,12,23],.d [61,104,1],.d [12,1,18]],.d [5,6,106,20]],.p 6 [.d [104,1,81,236],.d [104,3,7,17],.d [9,104,25,236],.d [3,7,104,17]],.p 3 [.d [19,223,23,81],.d [5,9,169,174],.d [0,18,206,88],.d [10,4,14,20],.d [6,5,19,226]]],.p 9 [.p 1 [.d [13,2,17,23],.d [6,120,2,17],.d [0,4,13,17],.d [13,17,204,206],.d [3,234,112,136]],.p 6 [.d [1,7,13,17],.d [3,7,13,17],.d [4,90,17,204],.d [11,7,45,160]],.p 10 [.d [3,223,28,138],.p 11 [.d [9,4,15],.d [6,12,123],.d [12,19,149]],.d [9,7,13,28],.p 5 [.d [0,116,48],.d [7,213,20],.d [2,4,116],.d [3,6,232]],.p 12 [.d [15,250,256],.d [5,7,13],.d [9,11,4],.d [7,13,15]]],.p 7 [.d [10,234,27,195],.d [10,4,14,20],.d [6,4,10,234],.d [12,2,139,248]],.p 11 [.d [10,4,110,20],.d [6,12,249,158],.d [13,19,206,75]],.p 16 [.p 14 [.d [17,251,260],.d [19,232,148],.d [11,6,115],.d [7,82,21]],.p 120 [.d [12,137,249],.p 251 [.d [20,151],.d [20,27],.d [2,23],.d [151,0],.d [1,2]],.d [12,97,10],.d [11,16,20]],.p 17 [.d [14,120,24],.d [15,237,24],.d [144,237,25],.d [10,123,24]],.p 235 [.d [12,224,21],.d [15,24,118],.d [12,97,10]],.d [11,19,239,148]]]]
private noncomputable def cert1part2 : Tree := .p 10 [.p 3 [.p 2 [.d [14,18,211,192],.d [22,7,13,186],.d [4,13,17,40],.d [1,22,5,18],.d [3,13,17,75],.d [13,17,206,204],.d [9,22,5,18]],.p 8 [.p 6 [.d [25,2,14],.d [1,7,17],.d [3,5,14],.d [1,7,17],.d [8,9,18],.d [11,1,13]],.d [10,14,202,263],.d [7,13,1,17],.d [6,0,227,17],.d [3,11,10,20],.d [5,1,14,18]],.p 0 [.d [5,251,256,110],.p 22 [.d [25,260,13],.d [2,14,20],.d [19,25,13],.d [14,181,182],.d [20,236,98]],.d [22,18,219,223],.d [19,20,210,218],.d [22,30,1,18],.d [22,103,96,174]],.p 1 [.d [14,18,211,192],.d [23,2,6,17],.d [23,9,5,173],.d [0,4,13,17],.d [20,26,5,14],.d [2,6,23,17]],.p 2 [.d [20,24,212,229],.d [13,17,206,204],.d [1,4,13,17],.p 1 [.d [23,42,17],.p 21 [.d [16,20],.d [26,13],.d [249,240],.d [19,13],.d [23,13]],.d [0,42,21],.d [25,63,9]],.d [24,20,212,229],.d [64,42,37,232]],.p 11 [.d [4,8,14,18],.d [17,42,104,207],.d [8,2,14,20]]],.p 8 [.p 3 [.d [0,13,17,23],.d [22,1,7,13],.d [0,4,13,17],.d [1,5,14,18],.d [11,8,10,20]],.p 5 [.d [20,24,212,229],.p 12 [.d [13,4,17],.d [10,4,20],.d [11,9,15],.d [5,10,13],.d [4,246,160]],.d [4,14,18,198],.d [3,86,237,258],.d [8,0,14,18],.d [6,64,235,248]],.p 5 [.p 13 [.d [12,18,24],.d [15,21,25],.d [14,25,168],.d [5,10,20],.d [11,6,20],.d [8,14,20]],.d [0,12,73,150],.d [0,4,13,17],.d [3,6,15,28],.d [12,18,189,195]],.p 6 [.d [13,17,206,204],.d [13,17,189,47],.d [3,5,9,15],.d [9,26,20,138],.d [11,7,1,17]],.p 11 [.d [3,10,14,20],.d [3,223,100,149],.d [3,10,106,20]],.p 7 [.d [0,14,18,50],.d [5,224,229,251],.p 6 [.d [1,16,37],.d [3,5,9],.d [7,224,26],.d [11,13,72]],.d [6,4,16,20],.d [10,232,198,58],.p 114 [.d [13,236,253],.d [11,9,232],.d [10,236,20]]]],.p 12 [.p 9 [.d [2,14,18,69],.p 6 [.d [1,7,18],.d [13,7,162],.d [3,5,15],.d [4,15,209],.d [9,8,208],.d [11,13,7]],.d [6,15,227,200],.d [10,2,246,237],.d [11,97,15,207],.p 17 [.d [14,235,253],.d [232,256,266],.d [16,45,92],.d [144,200,84],.d [10,231,150]]],.p 4 [.d [5,9,20,26],.d [2,20,14,69],.d [3,14,18,189],.d [20,24,214,224],.d [72,5,20,26],.d [12,11,20,218]],.p 11 [.d [10,3,20,14],.p 4 [.d [6,20,24],.d [9,20,55],.d [3,20,213],.d [2,5,20],.d [224,20,59]],.d [13,19,206,75]],.d [10,20,126,211,84],.p 7 [.d [9,246,193,262],.p 13 [.d [15,6,21],.d [5,14,246],.d [14,90,246],.d [11,20,249],.d [14,6,20]],.d [4,6,116,254],.d [95,5,15,194],.d [10,2,227,144]]],.p 9 [.p 4 [.d [7,17,1,13],.d [12,1,18,98],.d [3,7,17,13],.d [2,5,14,18],.p 214 [.d [25,226,236],.d [5,1,59],.d [5,3,26],.d [73,1,59],.d [6,13,26]],.d [9,11,12,161]],.p 2 [.p 6 [.d [1,17,13],.d [8,17,21],.d [3,5,17],.d [7,13,17],.d [9,8,18],.d [11,14,20]],.d [17,71,13,204],.p 1 [.d [6,17,23],.p 21 [.d [14,20],.d [26,13],.d [249,253],.d [14,19],.d [249,20]],.d [3,21,17],.d [0,6,21],.d [3,4,20],.d [9,8,20]],.d [3,216,237,258],.d [18,88,211,36]],.p 2 [.d [6,17,21,71],.d [6,229,0,239],.d [7,17,21,32],.d [7,1,17,13],.d [7,1,17,13]],.d [11,112,206,90,202],.p 2 [.d [237,216,253,192],.p 16 [.d [14,0,18],.d [232,226,26],.d [17,19,13],.d [235,23,0],.d [8,15,26],.d [11,19,220]],.d [7,1,16,93],.d [7,3,16,20],.d [7,13,170,268]]],.p 11 [.p 9 [.d [12,2,8,17],.d [12,101,18,40],.d [12,18,199,66],.d [8,12,18,40]],.p 3 [.d [123,22,101,216],.p 6 [.p 17 [.d [232,14],.d [124,122],.d [207,192],.d [22,123],.d [9,25],.d [10,114]],.d [8,17,199],.d [9,7,123],.d [3,5,17],.d [7,42,17],.d [8,9,123]],.d [8,2,17,31],.d [8,4,44,123],.p 8 [.d [6,13,17],.d [0,206,17],.d [6,5,110],.d [5,115,37]]],.p 3 [.d [19,87,233,200],.p 19 [.d [13,1,24],.d [16,33,112],.d [16,22,1],.d [16,22,1],.d [14,20,24]],.d [8,2,14,20],.d [8,4,19,44],.p 8 [.d [14,256,48],.d [6,0,13],.d [9,5,226],.d [6,5,19]]]],.p 12 [.p 13 [.d [116,21,30,213],.p 8 [.d [3,116,242],.d [5,97,116],.d [9,105,39],.d [13,117,89]],.d [116,21,30,213],.d [11,233,5,242],.d [8,14,118,193]],.p 7 [.d [2,118,14,29],.p 9 [.d [2,117,6],.d [8,4,117],.d [12,11,97],.d [4,126,235]],.p 6 [.d [14,118,1],.d [5,13,26],.d [5,3,26],.d [8,9,26],.d [11,13,26]],.d [5,98,20,51],.d [12,119,109,116]],.d [11,9,5,20,51],.p 7 [.d [116,2,29,139],.d [9,5,20,236],.d [4,116,89,139],.d [116,227,29,242]]],.p 13 [.p 12 [.p 5 [.d [7,230,24],.d [8,4,14],.d [7,24,230],.d [3,79,230],.d [8,4,240]],.d [11,235,206,202],.p 7 [.d [15,2,29],.d [9,15,139],.d [4,15,6],.d [5,15,104]]],.p 15 [.p 17 [.d [14,20,24],.d [14,25,168],.d [139,149,20],.d [9,20,214]],.p 18 [.d [17,256,262],.d [146,207,203],.d [13,227,23],.d [20,209,93],.d [11,149,19]],.p 16 [.d [17,19,23],.p 22 [.d [19,20],.d [168,209],.d [3,24],.d [19,14],.d [17,249],.d [3,2]],.d [15,127,13],.d [17,137,23],.d [11,18,229]],.d [12,14,246,74],.d [13,80,250,256]],.p 8 [.d [3,15,238,28],.d [97,20,229,214],.d [5,9,105,256],.d [13,5,250,256]],.p 15 [.p 17 [.d [235,259,196],.p 20 [.d [19,25],.d [22,1],.d [15,21],.d [21,0]],.p 18 [.d [15,235],.d [19,25],.d [261,266],.d [11,149]],.d [235,14,221]],.p 235 [.d [17,19,23],.p 240 [.d [9,7],.d [19,254],.d [15,20],.d [235,16]],.d [11,12,9],.d [17,9,21]],.p 240 [.d [9,18,7],.d [18,157,265],.d [9,17,21]],.d [12,18,74,251],.d [13,120,8,21]],.p 11 [.d [12,9,256,34],.d [132,19,214,199]],.p 8 [.d [3,16,20,230],.d [5,97,16,20],.d [6,20,249,215]]]]
private noncomputable def cert1part3 : Tree := .p 3 [.p 8 [.p 3 [.p 0 [.d [19,1,5],.d [20,2,14],.d [5,20,14],.d [19,2,20],.d [193,14,204],.d [3,20,14],.d [8,2,20]],.d [10,14,202,263],.d [10,0,4,14],.d [10,0,6,23]],.p 6 [.d [1,22,234,224],.d [9,13,25,185],.d [3,13,17,198],.d [25,4,10,14],.d [8,1,22,235],.d [11,25,10,185]],.p 7 [.p 0 [.d [19,2,15],.d [5,20,14],.d [19,20,2],.d [35,256,40],.d [3,20,26],.d [8,61,20]],.d [5,234,23,112],.p 6 [.d [1,232,139],.d [3,9,15],.d [7,4,25],.d [8,1,17],.d [11,13,25]],.d [6,4,117,162],.d [8,0,14,23],.d [10,98,205,20],.d [114,234,92,185]],.p 10 [.d [3,7,17,47],.d [5,9,248,265],.d [5,9,248,265],.d [12,117,0,23],.d [5,97,18,22]],.p 6 [.d [10,14,20,26],.p 1 [.d [7,25,107],.d [9,20,73],.d [0,10,23],.d [7,20,107],.d [3,4,20]],.d [3,9,20,138],.d [1,10,91,37],.d [11,104,1,81]],.p 10 [.d [3,13,232,250],.d [9,13,194,260],.d [9,13,194,260],.d [5,97,117,23],.p 13 [.d [12,223,18],.p 18 [.d [15,16],.d [17,23],.d [19,23],.d [13,120],.d [20,26],.d [120,234]],.d [16,230,25],.d [11,6,20]]]],.p 10 [.p 3 [.p 22 [.d [232,1,217],.d [0,14,45],.d [2,14,20],.d [19,20,5],.d [14,232,1],.d [14,20,24]],.p 0 [.d [19,2,23],.d [68,2,14],.d [61,20,14],.d [19,2,20],.d [68,193,256],.d [8,2,20]],.d [2,6,256,239]],.p 8 [.d [5,1,236,253],.d [5,1,236,253],.p 6 [.d [1,7,17],.d [0,232,139],.d [3,5,9],.d [9,0,105],.d [11,7,104]],.d [13,1,7,17]],.p 12 [.p 9 [.d [2,15,104],.d [224,1,13],.d [6,15,0],.d [10,1,7],.d [11,12,224],.d [1,17,104]],.d [4,219,240,261],.d [11,4,0,235],.d [10,5,20,126],.d [7,1,147,241]],.p 9 [.p 4 [.d [7,17,23],.d [12,17,0],.d [3,1,7],.d [2,5,17],.d [214,229,0],.d [11,9,12]],.d [2,6,117,256],.d [8,2,229,20],.d [11,12,1,112],.d [1,7,154,242]],.p 12 [.d [5,1,249,158],.d [7,13,117,1],.d [11,9,5,20],.d [7,116,1,242]],.p 15 [.d [12,13,223,256],.p 17 [.d [19,235,1],.p 22 [.d [19,20],.d [2,25],.d [19,14],.d [15,20],.d [17,112],.d [3,2]],.d [18,24,1],.d [9,16,20]],.p 14 [.d [13,23,0],.d [9,7,149],.d [16,22,1],.d [11,13,23],.d [12,15,74],.d [9,17,23]],.p 18 [.d [17,20,229],.d [22,204,153],.d [20,13,253],.d [240,34,45],.d [11,19,23]],.d [12,18,74,0],.d [8,16,20,219]]],.p 8 [.p 6 [.d [25,2,104,236],.p 9 [.d [1,13,7],.d [10,20,222],.d [6,8,1],.d [10,237,258],.d [11,12,2],.d [2,14,20]],.d [3,5,14,20],.d [13,60,17,185],.d [8,40,91,263],.p 11 [.d [9,224,41],.d [16,198,45]]],.p 10 [.d [20,61,221,236],.d [9,5,233,256],.d [13,117,50,31],.d [18,80,14,192]],.p 0 [.p 19 [.d [7,16,22],.d [7,17,21],.d [7,17,21],.d [0,14,84],.d [11,16,22]],.d [5,224,68,229],.p 20 [.d [224,104,248],.d [25,14,164],.d [1,17,67],.d [13,17,26],.d [117,75,257],.d [0,25,195]],.d [19,7,20,55],.p 7 [.d [5,114,194],.d [6,28,17],.d [6,4,17],.d [10,25,98],.d [114,28,25]],.d [3,7,135,252]],.p 5 [.d [6,2,256,239],.d [6,232,200,215],.d [4,86,240,261],.d [3,25,223,236],.d [10,6,227,48]],.p 5 [.d [0,13,232,48],.d [4,16,86,20],.p 4 [.d [13,232,26],.d [1,9,13],.d [3,1,13],.d [6,215,24],.d [11,9,24]],.d [3,6,232,234],.d [10,223,135,206]]],.p 8 [.p 10 [.d [8,2,14,20],.d [12,199,260,37],.d [9,5,22,115],.d [12,2,117,6],.d [2,6,235,248]],.p 0 [.p 19 [.d [2,235,248],.d [2,18,14],.d [2,240,248],.d [0,158,236],.d [11,16,2]],.d [5,14,200,256],.p 22 [.p 20 [.d [12,26],.d [17,26],.d [200,256],.d [13,18],.d [22,15],.d [0,25]],.d [2,14,20],.d [19,173,232],.d [14,267,197],.d [14,20,24]],.d [19,2,20,96],.d [25,199,232,215],.d [8,5,20,14]],.p 10 [.d [5,9,169,174],.d [5,9,169,174],.d [2,13,117,31],.d [5,97,18,22]],.p 10 [.d [0,6,229,239],.d [0,6,229,239],.d [5,9,104,22],.d [9,18,22,86]],.p 10 [.d [0,9,119,249],.d [9,0,234,136],.d [5,97,16,22],.d [13,30,206,209]]],.p 8 [.p 10 [.d [8,4,14,20],.d [61,62,257,247],.d [2,62,17,23],.d [12,62,117,23],.d [61,13,23,221]],.p 1 [.d [17,21,210,219],.p 62 [.d [23,9,173],.d [68,14,185],.d [8,1,23],.d [11,7,13]],.d [23,107,219,173],.d [68,4,254,244],.d [2,20,210,14],.d [8,62,20,77]],.p 10 [.d [61,9,197,255],.d [61,9,197,255],.d [12,0,117,23],.d [61,97,1,18]],.p 10 [.p 62 [.d [1,12,194],.d [9,23,96],.d [7,38,240],.d [11,104,72]],.d [62,2,17,23],.d [61,9,104,23],.d [9,86,256,183]],.p 10 [.d [9,119,249,268],.d [1,7,13,17],.d [61,1,97,117],.d [210,234,39,242]]],.p 8 [.p 10 [.p 8 [.d [5,14,20],.d [6,105,202],.d [7,16,25]],.p 12 [.d [9,15,25],.d [5,234,9],.d [11,4,20],.d [10,5,20],.d [13,7,25]],.d [2,13,17,31],.d [119,69,158,249],.p 13 [.d [12,18,223],.d [15,25,21],.d [15,21,25],.d [11,6,132],.d [8,219,16]]],.p 5 [.d [87,20,24,229],.d [69,231,249,268],.d [2,6,260,247],.d [8,0,221,132],.d [10,13,25,53]],.p 10 [.d [12,87,48,195],.d [2,6,117,256],.d [5,6,117,120],.d [0,221,127,139]],.p 5 [.d [0,10,48,14],.d [10,4,25,14],.d [81,4,25,14],.d [12,39,228,197]],.p 5 [.d [0,6,10,16],.d [6,10,16,48],.d [81,4,83,25],.d [6,12,16,48]]]]
private noncomputable def cert1part4 : Tree := .p 12 [.p 4 [.p 9 [.d [4,13,17,40],.d [13,7,17,23],.d [10,14,263,202],.d [6,121,211,192],.d [10,110,202,263],.p 13 [.d [14,26,239],.d [6,8,235],.d [235,20,26],.d [12,10,235],.d [11,6,14],.d [8,153,159]]],.p 13 [.p 16 [.d [23,2,17],.d [19,15,1],.d [23,17,2],.d [13,17,1],.d [9,15,21],.d [11,120,19]],.d [8,14,193,209],.p 20 [.d [14,2,25],.d [18,14,45],.d [18,14,2],.d [18,45,14],.d [18,0,14]],.d [10,14,193,203],.d [11,235,6,2],.p 8 [.d [122,3,230],.d [10,122,1],.d [122,210,43],.d [223,213,191]]],.p 12 [.p 10 [.d [3,224,232],.d [110,235,220],.d [9,232,2],.p 12 [.z],.d [97,13,17]],.p 9 [.d [10,6,249],.d [10,6,121],.d [230,50,209],.d [10,235,219]],.p 9 [.d [7,13,17],.d [6,17,202],.d [10,13,205],.d [14,5,251]]],.p 3 [.d [9,13,260,194],.d [8,256,14,183],.d [114,1,5,249],.d [2,23,13,17],.d [1,5,236,253]],.p 9 [.d [70,224,24,145],.d [12,232,259,186],.d [70,17,202,206],.d [10,94,259,186],.p 2 [.d [218,21,193],.d [71,24,232],.d [10,3,24],.d [1,232,5],.d [3,232,24]]],.p 9 [.p 13 [.d [14,26,111],.d [6,61,232],.d [26,232,238],.d [12,5,193],.d [11,6,14],.d [8,122,26]],.d [12,232,179,197],.d [224,1,14,211],.d [6,10,229,49],.d [6,224,16,31]]],.p 9 [.p 4 [.d [20,224,24,230],.d [3,20,223,236],.d [20,24,224,230],.d [1,5,236,253]],.p 6 [.p 1 [.d [5,17,21],.d [3,8,20],.d [202,17,210],.d [20,206,218],.d [4,3,20],.d [9,6,20]],.p 8 [.d [1,13,17],.d [114,20,223],.d [7,5,20],.d [6,9,1],.p 15 [.d [237,248],.d [112,23],.d [236,251],.d [12,232],.d [114,236]]],.p 3 [.p 20 [.d [25,158],.d [19,23],.d [1,17],.d [13,18],.d [232,158],.d [25,1]],.d [8,42,17],.d [5,114,20],.d [2,17,190],.d [4,1,207]],.d [4,224,191,246],.d [9,8,40,238],.d [11,13,124,82]],.p 12 [.p 13 [.d [97,16,20],.d [126,5,20],.d [126,97,18],.d [11,6,235],.d [126,8,20]],.p 10 [.d [116,53,256],.d [7,256,262],.d [9,7,116],.d [17,216,191]]],.p 6 [.d [8,14,20,26],.d [1,13,7,17],.d [8,14,193,200],.d [4,8,91,20],.d [11,8,124,40]],.p 10 [.p 3 [.d [110,200,204],.d [8,1,110],.d [2,110,20],.d [4,1,110],.d [6,218,229]],.d [7,230,20,207],.d [12,97,232,207],.d [127,2,238,69]],.p 7 [.d [16,20,5,26],.d [114,16,20,52],.d [4,6,16,20],.p 8 [.d [1,16,60],.d [6,227,0],.d [237,0,144]],.d [12,114,14,20]]],.p 4 [.p 10 [.d [3,20,14,24],.d [8,20,14,24],.d [9,20,24,219],.d [12,97,232,24],.p 127 [.p 18 [.d [127,235],.d [17,23],.d [19,23],.d [13,23],.d [20,159],.d [11,120]],.d [17,230,26],.d [17,230,162],.d [8,17,23]]],.p 9 [.p 10 [.d [224,3,20],.d [8,2,20],.d [9,20,87],.d [12,232,2],.d [97,127,238]],.d [6,10,20,121],.d [7,230,200,256],.d [10,16,20,205]],.p 3 [.d [10,237,190,258],.d [10,23,0,14],.d [23,2,69,14],.d [10,23,0,14],.d [10,23,70,197]],.p 10 [.d [3,20,24,14],.d [2,5,20,14],.d [9,20,24,219],.d [12,2,232,104],.d [2,5,230,18]],.p 10 [.d [3,224,20,110],.d [8,20,26,14],.p 9 [.d [7,256,262],.d [2,8,110],.d [2,6,17]],.d [12,5,232,26],.d [97,88,20,229]]],.p 10 [.p 3 [.d [4,13,117,162],.d [4,8,20,126],.d [4,13,0,17],.d [13,2,17,23],.d [4,13,117,162]],.p 4 [.d [5,9,127,26],.d [5,20,126,51],.d [3,9,13,194],.d [9,13,24,162],.d [5,9,127,26]],.p 97 [.d [4,13,117,0],.d [9,5,238,248],.d [2,6,117,162],.d [4,8,98,20]],.p 9 [.d [127,2,69,238],.d [97,18,211,191],.d [4,8,230,18],.d [4,17,227,136]]],.p 4 [.p 9 [.d [4,219,143,200],.d [14,20,89,24],.d [6,17,227,23],.d [10,205,135,155],.d [7,14,235,207]],.p 7 [.p 15 [.d [14,20,26],.d [17,23,0],.d [10,95,20],.d [17,23,0],.d [8,144,26],.d [10,55,18]],.d [9,20,55,236],.d [10,8,246,262],.d [4,6,15,58],.d [8,55,29,155],.d [9,10,42,145]],.p 9 [.d [121,20,213,64],.d [3,7,135,155],.d [10,210,249,268],.d [7,14,1,235]],.p 9 [.d [5,14,20,55],.d [70,71,20,24],.d [10,61,249,268],.d [71,14,218,235]],.p 9 [.d [96,14,20,208],.p 1 [.d [8,23,17],.d [6,20,211],.d [3,20,26],.d [8,49,17],.d [8,20,2]],.d [7,6,249,158],.d [6,121,49,144]]]]
private noncomputable def cert1part5 : Tree := .p 6 [.p 13 [.p 12 [.d [232,26,61,139],.p 9 [.d [4,10,25],.d [6,10,14],.d [6,10,77],.d [1,7,232],.d [10,14,1]],.d [10,249,210,268],.d [7,1,249,158]],.p 14 [.p 122 [.d [123,1,22],.d [124,15,1],.d [15,24,1],.d [13,87,22],.d [14,17,232]],.d [6,122,20,71],.p 124 [.p 20 [.d [17,1],.d [124,25],.d [21,25],.d [13,21],.d [243,45],.d [22,171]],.d [122,139,1],.d [122,139,26],.d [122,22,1]],.d [12,236,20,26],.d [21,25,72,225]],.p 6 [.d [14,8,20,26],.p 3 [.d [8,20,26],.d [193,246,262],.d [8,20,2],.d [8,199,22],.d [8,4,20]],.d [224,4,135,155],.d [9,5,20,26]],.p 123 [.d [122,132,259,207],.p 20 [.d [124,1,142],.p 23 [.d [3,26],.d [259,207],.d [20,175],.d [122,21],.d [123,175],.d [3,4]],.d [15,259,265],.d [21,32,85]],.p 124 [.d [122,25,45],.d [139,1,260],.d [14,21,25],.d [17,26,46]],.p 21 [.d [17,174,34],.d [23,262,202],.d [124,14,23],.d [122,46,170],.d [23,249,2]],.d [10,21,25,105]],.p 12 [.d [4,20,114,249],.d [5,9,20,26],.d [10,14,20,26]],.p 8 [.d [122,3,20,26],.d [10,122,20,26],.d [122,5,20,97],.d [6,122,20,230]]],.p 8 [.p 3 [.p 1 [.d [0,17,21],.d [4,9,20],.d [23,5,17],.d [20,26,5],.d [3,4,20],.d [6,8,20]],.p 10 [.d [8,2,17],.d [12,9,0],.d [9,219,20],.d [12,117,1],.d [123,1,243]],.p 1 [.d [2,23,17],.d [4,9,20],.d [2,210,17],.d [20,210,77],.d [3,199,2],.d [62,8,2]],.p 4 [.d [61,26,17],.d [1,210,207],.d [12,23,0],.d [2,23,17],.d [62,61,88]],.p 6 [.d [1,14,224],.d [4,224,25],.d [8,9,25]]],.p 10 [.d [3,224,135,155],.d [125,54,69,162],.d [9,5,233,256],.p 12 [.d [97,246,160],.d [13,5,117],.d [13,117,162]],.p 5 [.d [216,123,191],.d [12,127,4],.d [216,4,123],.d [3,6,123],.d [8,0,123]]],.p 0 [.d [124,223,206,149],.d [61,224,248,203],.p 20 [.d [12,224,50],.d [2,263,241],.d [1,17,67],.d [13,123,2],.d [15,26,198],.d [0,1,25]],.d [124,7,20,154],.d [1,219,224,252],.d [3,7,20,55]],.p 6 [.d [1,5,236,253],.d [3,9,201,196],.d [9,224,61,248]],.p 13 [.p 12 [.d [86,4,122],.d [9,5,246],.d [13,10,136],.d [86,15,61]],.p 14 [.d [5,248,265],.d [6,9,15],.d [15,124,5],.d [12,20,71],.d [9,15,5]],.p 122 [.d [83,21,17],.d [15,124,83],.d [15,83,174],.d [9,15,21]],.d [12,122,45,262]]],.p 9 [.p 4 [.d [13,1,7,17],.d [13,1,17,59],.d [3,13,7,17],.d [1,5,125,243],.d [6,13,26,17]],.p 12 [.p 10 [.d [224,3,14],.d [8,238,141],.d [9,2,232],.d [12,13,213],.d [97,14,123]],.d [4,125,243,52],.d [126,5,20,94],.p 13 [.d [14,10,20],.d [10,249,265],.d [8,122,20]]],.d [6,8,14,200,256],.p 10 [.d [110,3,78,20],.d [8,110,2,20],.d [12,213,2,112],.d [110,20,50,209]],.p 13 [.p 12 [.d [4,122,52],.d [10,13,52],.d [14,242,251]],.p 14 [.d [17,97,232],.d [252,208,195],.d [12,233,250]],.p 122 [.d [233,97,21],.d [17,124,97],.d [123,97,24],.d [13,125,8]],.d [12,10,235,20],.p 8 [.d [1,94,137],.d [10,45,262],.d [137,213,37]]]],.p 3 [.p 13 [.d [12,224,169,174],.d [14,5,20,111],.p 123 [.d [122,5,22],.d [20,217,84],.d [124,5,23],.d [25,207,171],.d [224,15,21]],.p 12 [.d [5,20,219],.d [9,265,248],.d [14,10,20]],.d [8,122,20,217]],.p 8 [.d [13,1,7,17],.d [7,13,1,17],.d [6,9,104,25],.d [1,5,122,145]],.p 10 [.d [8,25,2,235],.d [9,12,165,196],.d [9,219,197,255],.d [12,117,69,198],.d [25,104,127,2]],.p 5 [.p 13 [.d [12,224,22],.d [14,2,20],.d [262,256,144],.d [5,10,20],.d [8,122,219]],.d [12,25,60,232],.d [60,25,13,189],.d [8,25,224,260],.d [12,0,225,260]],.p 1 [.d [13,206,17,75],.d [9,5,23,173],.d [4,0,13,17],.d [2,13,23,17],.d [6,8,9,25]]],.p 4 [.p 13 [.p 12 [.d [4,205,15],.d [88,15,24],.d [13,5,17],.d [110,263,253]],.d [14,224,20,24],.p 224 [.d [26,263,198],.d [3,5,115],.d [87,5,123],.d [7,225,21]],.d [12,224,20,24],.d [87,122,20,217]],.p 88 [.p 12 [.d [10,201,265],.d [4,13,224],.d [5,26,20],.d [13,10,26]],.d [13,42,17,59],.p 14 [.d [7,199,263],.d [13,17,7],.d [237,124,42],.d [12,122,26]]],.p 12 [.d [26,210,232,139],.d [88,13,26,82],.p 10 [.d [5,3,26],.d [87,26,17],.d [88,97,230],.d [127,26,254]],.d [13,5,26,17]],.p 3 [.d [42,7,13,17],.d [87,23,193,17],.d [42,69,219,17],.d [42,219,22,104]],.p 5 [.d [7,237,200,256],.d [3,7,13,24],.d [87,2,263,160],.d [12,107,2,135]]],.p 8 [.p 3 [.d [9,13,25,185],.d [9,80,197,255],.d [205,225,246,267],.d [1,13,207,17]],.p 9 [.d [13,112,75,206],.p 1 [.d [12,204,250],.d [12,68,195],.d [12,198,38],.d [3,4,13]],.d [1,13,112,59],.d [10,1,7,122]],.p 7 [.d [9,5,26,20],.d [224,4,0,241],.d [224,205,0,125],.d [9,114,0,236]],.p 9 [.d [4,122,208,20],.d [1,10,122,145],.d [7,10,1,111],.p 1 [.d [14,239,256],.d [14,0,239],.d [14,198,20],.d [3,4,14]]]]]
private noncomputable def cert1part6 : Tree := .p 19 [.p 14 [.p 16 [.p 13 [.d [12,224,21],.d [6,15,21],.d [18,232,24],.d [12,20,24],.d [16,8,20]],.p 13 [.d [12,243,174],.d [6,18,61],.d [258,263,56],.d [12,18,223],.d [16,8,18]],.d [8,18,232,24],.d [13,14,253,192]],.p 17 [.p 232 [.d [16,18,22],.d [3,10,24],.d [12,4,22],.d [20,257,209],.d [10,2,25],.d [16,13,219]],.d [12,9,18,22],.p 18 [.d [16,173,194],.d [19,232,25],.d [13,21,25],.d [20,93,209],.d [17,149,139]],.d [14,16,20,88],.p 10 [.d [3,20,24],.d [143,8,259],.d [9,98,20],.d [12,22,69]]],.p 6 [.d [9,224,24,135],.d [8,18,88,24],.d [3,9,18,24],.p 88 [.d [42,18,24],.d [4,17,97],.d [4,10,155],.d [14,16,17]],.d [8,18,24,40]],.p 19 [.p 22 [.p 19 [.z],.d [248,2,263],.d [3,170,20],.d [243,232,171],.d [17,248,265],.d [3,170,20]],.p 18 [.d [16,33,132],.d [17,21,33],.d [13,259,196],.d [92,67,77],.d [17,21,15]],.p 18 [.d [16,22,26],.d [17,21,0],.d [13,22,26],.d [248,264,196],.d [17,20,26]]],.p 12 [.d [13,7,24,162],.p 243 [.d [114,4,8],.d [4,22,145],.d [138,4,20],.d [114,139,4]],.d [110,139,262,195],.d [13,78,258,64]],.p 16 [.p 9 [.d [17,4,40],.d [12,23,217],.d [17,6,232],.d [17,7,23]],.p 9 [.d [17,4,21],.d [12,155,217],.d [17,6,21],.d [17,232,21]],.d [9,13,24,87]]],.p 16 [.p 13 [.p 12 [.d [4,17,219],.d [9,246,26],.d [13,10,26],.d [14,246,219]],.d [6,155,258,61],.p 18 [.d [16,132,26],.d [146,207,203],.d [152,174,112],.d [10,21,105]],.d [12,20,26,107],.d [16,8,20,26]],.p 18 [.p 14 [.d [17,258,190],.d [6,232,21],.d [19,232,33],.d [12,21,25],.d [16,17,241]],.d [13,14,207,203],.p 155 [.d [152,260,194],.d [12,9,21],.d [14,20,24],.d [16,9,20]],.d [10,14,20,26]],.p 14 [.p 232 [.d [3,10,24],.d [12,4,169],.p 260 [.d [3,75],.d [23,60],.d [5,26],.d [3,169],.d [4,5]],.d [10,23,2],.d [16,138,13]],.d [6,17,260,248],.d [19,21,17,33],.d [125,255,216,197],.d [16,9,133,23]],.p 13 [.d [12,8,21,209],.d [138,20,5,26],.d [18,8,138,185],.d [12,8,21,256]],.p 9 [.p 4 [.d [260,1,84],.d [12,232,21],.d [23,46,58],.d [24,256,56],.d [6,21,256]],.d [14,168,224,70],.d [12,17,21,204],.d [8,21,256,209],.d [21,94,117,256]]],.p 16 [.p 13 [.d [12,18,32,66],.d [6,18,0,136],.p 20 [.d [18,261,189],.d [21,17,0],.d [17,23,34],.d [17,43,202]],.d [12,18,21,0],.d [16,8,139,193]],.p 14 [.p 0 [.d [5,264,204],.d [224,23,219],.d [3,104,222],.d [19,140,24],.d [162,188,46],.d [260,68,191],.d [8,224,267]],.d [6,17,232,0],.d [19,17,21,232],.d [12,33,112,23],.d [16,9,33,132]],.p 18 [.p 14 [.d [17,21,232],.d [6,20,24],.d [19,20,171],.d [12,21,33],.d [16,17,21]],.d [13,14,23,0],.p 21 [.d [20,155,26],.d [155,26,243],.d [19,155,269],.d [14,170,1]],.d [21,10,140,174]],.p 13 [.d [12,18,8,22],.d [18,138,0,88],.d [8,20,138,263],.d [12,18,8,22]],.p 18 [.p 17 [.d [14,232,256],.d [12,158,192],.d [9,20,24],.d [18,9,15]],.d [13,21,9,0],.p 9 [.d [22,202,69],.d [14,6,23],.d [155,125,118],.d [6,23,104],.d [118,23,94]],.p 17 [.d [14,232,0],.d [125,137,264],.d [9,15,24]]]],.p 16 [.p 14 [.p 13 [.d [18,230,82],.d [6,18,193],.d [15,259,46],.d [12,18,223],.d [16,8,20]],.d [6,18,22,71],.d [12,18,22,71],.d [16,22,107,44]],.p 21 [.p 17 [.d [138,1,98],.d [18,22,1],.d [12,9,22],.d [170,232,1],.d [14,16,22],.d [18,10,22]],.p 20 [.d [12,170,224],.d [18,170,232],.d [18,21,13],.d [17,198,206],.d [243,33,155]],.d [18,22,125,104],.d [16,256,233,266],.p 20 [.d [13,22,171],.d [18,22,1],.d [246,45,269],.d [243,22,171]]],.p 18 [.p 170 [.d [21,256,196],.d [4,22,93],.d [23,192,217],.d [17,263,75],.d [4,22,82]],.d [21,13,17,204],.p 20 [.d [13,155,243],.d [21,23,155],.d [23,243,155],.d [155,33,268]],.p 20 [.d [13,174,262],.d [21,243,56],.d [10,76,195],.d [243,23,33]]],.p 13 [.d [12,18,8,22],.d [18,136,6,232],.p 8 [.d [243,249,3],.d [115,22,223],.d [243,33,249],.d [243,249,46]],.d [12,18,21,8]],.p 14 [.d [17,21,232,223],.d [18,6,22,71],.d [9,18,136,260]]],.p 14 [.p 13 [.d [12,21,0,137],.d [6,18,0,136],.p 0 [.d [5,17,26],.d [24,224,219],.d [8,3,24],.d [20,256,155],.d [3,26,17],.d [8,224,24]],.d [12,18,21,0],.d [16,8,20,26]],.p 16 [.p 22 [.d [21,194,31],.d [3,24,20],.d [232,24,265],.d [17,23,35],.d [3,24,20]],.d [21,232,0,242],.d [13,22,26,218],.d [14,17,232,0]],.p 16 [.d [6,17,232,0],.d [18,9,0,136],.d [13,111,24,248],.d [14,18,126,6]],.p 138 [.d [12,248,112,181],.d [12,21,0,112],.d [12,18,8,24]],.p 9 [.p 4 [.d [18,195,208],.d [12,7,18],.d [3,18,24],.d [77,5,20],.d [6,7,24]],.d [12,17,0,233],.d [6,155,0,257],.d [10,155,94,172]]]]
private noncomputable def cert1part7 : Tree := .p 13 [.p 14 [.p 17 [.p 20 [.p 19 [.d [259,204],.d [14,22],.d [21,25],.d [16,0]],.d [22,1,18],.d [13,259,158],.d [15,21,175],.d [22,1,18]],.p 12 [.d [4,10,21],.d [4,10,21],.d [13,9,22],.d [14,15,24]],.p 25 [.d [173,194,203],.d [261,5,265],.p 261 [.d [19,249],.d [24,16],.d [25,20],.d [209,201],.d [21,260]],.d [261,161,153],.d [173,47,194],.d [261,5,265]],.p 14 [.d [16,22,6],.d [19,9,266],.d [9,13,22],.d [12,144,21]],.d [15,173,242,224]],.p 15 [.p 16 [.d [11,7,21],.d [9,18,87],.d [15,13,9],.d [14,17,23],.d [19,9,23]],.d [6,10,251,260],.d [20,7,24,228],.d [14,114,258,74],.d [16,7,13,183],.d [17,7,255,260]],.p 19 [.p 21 [.d [15,1,24],.d [15,266,191],.d [20,13,24],.d [16,22,179],.d [22,1,18]],.p 20 [.d [17,0,232],.d [21,15,0],.d [21,13,0],.d [164,266,191],.d [15,1,24]],.p 22 [.d [21,0,15],.d [15,26,3],.d [0,257,75],.d [17,24,265],.d [15,3,26]],.d [16,178,229,196]],.p 13 [.d [11,15,21,5],.d [6,10,181,152],.d [6,233,150,259],.d [12,6,21,240],.d [6,225,246,267]],.p 12 [.p 21 [.d [19,4,242],.d [20,5,148],.d [4,254,196],.d [13,20,262],.d [138,202,208],.d [53,93,44]],.d [139,7,181,152],.d [7,11,21,70],.p 13 [.d [6,10,21],.d [11,5,21],.d [5,20,155],.d [15,5,21]]],.p 17 [.d [15,9,21,25],.d [12,144,21,217],.d [144,9,21,25],.p 9 [.d [16,10,1],.d [11,242,251],.d [16,6,10],.d [16,223,207],.d [12,11,226]]]],.p 16 [.p 5 [.p 0 [.d [19,20,6],.d [2,6,18],.d [255,197,216],.d [19,24,8],.d [20,8,256],.d [32,2,25],.d [5,161,204]],.d [2,8,255,263],.d [12,24,6,18],.d [2,8,255,263],.p 24 [.d [2,25,8],.d [4,25,8],.d [16,21,3],.d [263,17,8],.d [19,23,8]],.p 24 [.d [2,6,18],.d [4,0,18],.d [16,21,0],.d [17,23,36],.d [19,23,6]],.d [12,13,24,223]],.p 11 [.d [15,3,9,24],.d [13,9,24,162],.d [3,15,9,24],.p 12 [.d [232,6,24],.d [4,10,155],.d [13,10,4],.d [5,139,222]],.d [13,24,88,105],.d [16,19,6,132]],.p 8 [.d [15,21,0,6],.d [223,258,114,263],.d [15,0,21,6],.d [15,5,9,21],.d [105,11,5,21],.d [16,13,23,82]],.p 13 [.d [11,150,195,208],.d [18,251,6,195],.p 12 [.d [10,24,90],.d [249,9,268],.d [120,9,24],.d [15,24,90]],.d [122,139,260,191]],.p 8 [.d [14,24,3,223],.d [249,231,210,268],.d [15,9,33,84],.d [14,1,5,253],.d [15,122,223,24]],.p 19 [.d [8,21,260,88],.d [8,18,24,88],.d [14,21,8,256],.d [11,15,26,5]]],.p 11 [.p 6 [.d [16,4,10,25],.d [14,3,18,24],.d [16,25,4,10],.d [3,7,16,178],.d [3,9,15,24],.d [13,11,14,24]],.p 8 [.d [3,9,15,24],.p 7 [.d [0,9,18],.d [12,18,24],.d [6,18,24],.d [6,4,18],.d [8,0,18],.d [224,24,145],.d [12,14,18]],.d [0,109,249,257],.p 6 [.d [10,196,259],.d [1,7,18],.d [1,5,15],.d [7,1,243],.d [11,13,14]],.d [11,3,105,223],.d [13,9,24,248]],.p 8 [.p 16 [.p 0 [.d [19,20],.d [5,1],.d [24,224],.d [19,251],.d [20,24],.d [3,24],.d [8,5]],.d [15,21,0],.d [8,13,24],.d [14,150,24],.d [11,19,234]],.d [3,16,7,178],.d [3,16,7,178],.d [3,105,223,24],.d [13,3,24,248]],.p 12 [.p 16 [.d [114,193,203],.d [114,21,61],.d [13,8,232],.d [236,150,5],.d [11,120,19]],.d [16,139,69,202],.d [13,5,9,255],.d [10,14,210,268]],.p 13 [.d [122,6,20,10],.d [12,235,6,259],.d [8,14,123,24]],.p 19 [.p 18 [.d [16,10,26],.d [17,20,26],.d [13,20,114],.d [21,118,25],.d [17,258,190]],.p 20 [.d [18,261,189],.d [21,10,0],.d [13,18,21],.d [164,34,232],.d [145,259,224]],.d [21,110,224,239],.p 243 [.d [14,6,238],.d [8,193,209],.d [20,10,22],.d [16,21,10],.d [139,195,207]]]],.p 20 [.p 17 [.p 14 [.d [6,16,22],.d [19,25,235],.d [13,6,21],.d [12,15,21],.d [17,21,109]],.d [12,21,25,115],.p 249 [.d [18,261,124],.d [11,21,15],.d [246,261,24],.d [18,21,25],.d [13,21,8]],.d [14,24,221,239],.d [18,24,224,64]],.p 19 [.p 16 [.d [18,261,189],.d [11,15,0],.d [21,174,15],.d [13,8,24],.d [17,0,109],.d [18,19,11]],.d [151,238,229,38],.p 161 [.d [158,263,202],.d [21,15,25],.d [17,21,114]],.d [21,11,0,145]],.p 18 [.p 259 [.p 23 [.d [22,1],.d [20,15],.d [16,21],.d [18,175],.d [3,26]],.p 263 [.d [0,6],.d [16,21],.d [24,17],.d [23,0],.d [1,214]],.d [17,263,92],.d [168,38,57],.d [192,217,211],.d [18,24,11]],.d [19,15,235,1],.d [146,235,259,265],.d [150,10,259,265],.d [19,11,15,174]],.p 18 [.p 15 [.d [17,168,230],.d [21,8,79],.d [12,14,168],.d [13,16,22],.d [17,18,114]],.p 19 [.d [21,14,266],.d [151,34,177],.d [18,11,22]],.p 21 [.d [16,175,2],.d [19,14,175],.d [23,209,202],.d [16,22,45]],.d [21,132,224,218],.d [19,23,227,221]],.p 18 [.p 21 [.d [18,1,151],.d [22,43,202],.d [19,22,240],.d [16,46,269],.d [164,202,208]],.d [19,15,1,235],.d [21,0,233,239],.d [17,21,0,114],.d [19,15,11,25]]],.p 12 [.p 10 [.d [16,3,7,178],.p 8 [.d [3,16,178],.d [11,109,24],.d [5,7,16],.d [223,243,189],.d [10,227,84],.d [13,120,15]],.d [15,223,259,207],.p 2 [.d [21,9,15],.d [7,16,30],.d [15,24,1],.d [21,9,15],.d [9,58,3],.d [5,9,15]],.d [7,232,3,24],.p 17 [.d [15,97,230],.d [20,7,235],.d [18,7,22],.d [14,18,24]]],.p 5 [.p 17 [.d [14,249,0],.d [20,18,230],.d [24,15,230],.d [14,25,239],.d [10,18,0]],.d [24,3,9,15],.d [16,139,60,189],.d [24,3,9,15],.d [24,9,15,33]],.p 5 [.d [10,4,16,0],.d [11,127,266,191],.p 10 [.d [16,224,191],.d [97,11,127],.d [232,2,104],.d [11,17,2]],.d [10,4,16,25],.d [10,4,0,16]],.p 5 [.d [10,14,34,263],.d [235,7,65,178],.d [14,246,60,189],.d [10,24,131,65],.d [10,16,35,190]]],.p 11 [.p 14 [.d [17,4,262,244],.d [6,132,249,61],.d [19,132,4,173],.d [12,133,3,178],.d [17,109,3,248]],.p 6 [.d [14,104,175,166],.p 104 [.d [1,132,24],.p 10 [.d [3,78],.d [12,17],.d [9,7],.d [11,104],.d [17,243]],.d [5,240,248],.d [6,1,132],.d [11,10,223]],.d [14,227,24,199],.d [87,88,171,268],.p 14 [.d [17,262,204],.d [19,132,262],.d [12,1,79],.d [109,133,17]]],.p 104 [.d [133,6,10,0],.d [133,3,7,178],.d [10,133,6,0],.d [10,106,45,202]],.p 12 [.d [235,5,238,248],.d [235,10,6,259],.d [235,110,96,259]],.p 19 [.d [21,132,92,214],.d [18,230,259,87],.d [18,22,42,216],.d [18,110,193,87]]],.p 8 [.p 0 [.d [20,3,171,244],.p 5 [.d [10,263,202],.d [12,3,230],.d [259,211,196],.p 6 [.d [175,166],.d [3,103],.d [14,201],.d [4,79],.d [80,111]],.d [0,8,225]],.p 24 [.d [21,3,7],.d [23,191,224],.d [16,21,3],.d [263,17,2],.d [0,19,251],.d [30,45,97]],.p 19 [.d [18,21,3],.d [14,21,3],.d [11,18,1]],.p 20 [.d [161,24,3],.d [168,202,212],.d [15,24,3]],.p 24 [.p 168 [.d [20,254],.d [24,16],.d [2,26],.d [19,16]],.d [2,142,179],.d [168,22,122],.d [58,263,17],.d [30,22,1]],.p 5 [.d [8,24,42],.d [12,8,24],.d [2,61,220],.d [8,24,225]]],.p 10 [.d [15,3,24,97],.d [12,249,228,268],.d [15,223,259,207],.d [8,116,3,24],.p 17 [.d [15,97,230],.d [20,97,24],.d [18,97,22],.d [14,18,24]]],.p 11 [.d [6,249,251,61],.d [8,10,16,193],.d [12,122,224,259],.p 19 [.d [9,258,266],.d [18,0,9],.d [14,18,21],.d [18,0,230]]],.p 5 [.p 223 [.p 0 [.d [19,20],.d [19,24],.d [20,26],.d [3,26]],.d [7,25,55],.d [220,74,204],.d [8,103,7],.d [16,7,17]],.d [10,223,24,65],.d [0,119,230,239],.p 0 [.d [19,20,7],.p 4 [.d [24,153],.d [223,2],.d [11,78],.d [61,1],.d [223,7],.d [11,12]],.d [19,7,24],.d [20,7,55],.d [7,61,262]],.p 0 [.d [19,20,3],.d [2,6,195],.d [19,7,3],.d [20,7,24],.d [2,25,224]]],.p 223 [.d [97,33,45,84],.p 6 [.d [1,210,196],.d [103,63,24],.d [7,225,24],.d [5,64,196],.d [223,7,224]],.d [230,1,224,24],.d [16,6,98,49]],.p 11 [.p 6 [.d [10,1,24],.d [10,14,4],.d [3,201,196],.d [223,10,24]],.p 12 [.d [230,3,24],.d [3,17,41],.d [10,14,4]],.d [16,10,19,61]]]]
private noncomputable def cert1part8 : Tree := .p 17 [.p 14 [.p 16 [.p 15 [.d [7,256,262],.p 20 [.d [17,145],.d [19,261],.d [21,153],.d [18,21],.d [268,33]],.d [12,14,23],.d [16,13,22],.d [17,23,114]],.d [11,22,26,109],.p 21 [.d [18,24,1],.d [2,242,263],.d [20,13,24],.d [19,14,23],.d [18,22,1]],.d [22,26,120,218],.d [14,17,223,260],.d [19,261,234,220]],.p 13 [.d [5,9,18,22],.d [6,10,260,251],.d [6,167,264,225],.d [12,18,21,6],.d [21,241,224,214],.d [15,9,26,173]],.p 19 [.p 20 [.d [17,13,0],.d [21,0,153],.d [152,209,193],.d [13,23,34],.d [22,13,1]],.p 0 [.d [252,213,269],.d [24,7,13],.d [24,13,1],.d [20,24,160],.d [22,248,226],.d [7,24,13]],.d [13,143,188,207]],.p 21 [.p 20 [.d [17,6,23],.d [19,6,23],.d [21,13,123],.d [15,11,45],.d [22,18,6]],.p 6 [.d [262,1,11],.d [24,3,18],.d [13,24,231],.d [262,11,269],.d [11,7,24],.d [1,11,24]],.d [13,20,26,226],.d [22,138,6,159],.d [22,1,236,242]],.d [15,230,26,82,173],.p 17 [.d [13,9,22,26],.d [12,16,22,26],.d [9,13,261,196],.d [15,9,21,96]]],.p 20 [.p 19 [.d [14,262,127,192],.p 22 [.d [15,2,25],.d [21,15,3],.d [20,24,196],.d [17,172,145],.d [24,15,3]],.d [22,11,26,146]],.p 15 [.p 18 [.d [16,1,10],.d [20,21,37],.d [13,23,200],.d [17,15,26],.d [19,11,25]],.p 23 [.d [22,1,7],.d [24,1,7],.d [20,15,22],.d [260,21,244],.d [18,47,7],.d [25,4,241]],.p 20 [.d [18,22,45],.d [22,13,26]],.d [12,244,264,198],.p 16 [.d [14,23,8],.d [23,11,109],.d [21,8,260],.d [144,14,23],.d [19,145,8]],.d [17,161,1,231]],.p 18 [.p 16 [.d [21,13,25],.d [11,23,109],.d [21,263,204],.d [13,15,174],.d [17,14,23],.d [19,18,120]],.d [13,262,114,204],.p 15 [.d [23,10,103],.d [20,22,45],.d [12,23,14],.d [13,23,251],.d [18,161,17]],.d [17,262,114,49],.d [19,15,11,25]],.p 21 [.p 14 [.d [22,16,6],.d [19,21,175],.d [13,22,243],.d [12,15,22],.d [17,23,109]],.p 13 [.d [23,2,6],.d [18,2,124],.d [12,23,117],.d [14,11,23],.d [15,249,2]],.d [19,262,139,235],.d [22,13,143,179],.d [22,45,235,83]],.p 15 [.d [161,184,227,199],.p 21 [.d [14,0,10],.d [22,13,268],.d [19,22,14],.d [16,23,0],.d [13,195,209]],.d [12,14,32,192],.p 16 [.d [13,46,188],.d [21,0,11],.d [8,184,75],.d [144,14,251],.d [19,145,141]],.d [17,18,21,0]]],.p 12 [.p 15 [.p 16 [.d [14,4,10],.d [11,21,5],.d [9,13,24],.d [15,21,9],.d [17,14,23],.d [19,18,9]],.d [18,4,8,261],.d [20,7,169,80],.d [12,14,18,185],.d [145,8,4,172],.d [17,7,125,80]],.p 4 [.p 11 [.d [4,15,21],.d [9,15,24],.p 15 [.d [18,24],.d [10,23],.d [20,24],.d [12,114],.d [16,8],.d [17,18]],.d [18,3,24],.d [123,14,24],.d [19,10,16]],.d [26,110,239,256],.d [26,3,237,246],.d [11,15,261,189],.d [11,77,5,15],.d [18,222,261,78]],.p 127 [.d [5,26,112,122],.d [18,5,9,261],.d [20,5,9,169],.d [16,255,197,216],.d [17,10,21,211]],.p 14 [.p 7 [.d [9,18,0],.d [14,10,26],.d [15,9,26],.d [4,10,241],.d [95,96,26],.d [241,2,236]],.p 13 [.d [5,241,21],.d [120,261,70],.d [20,10,6],.d [14,11,261],.d [15,6,21]],.d [19,7,13,261],.d [110,241,236,178],.d [17,13,7,172]]],.p 15 [.p 16 [.p 14 [.d [261,9,66],.d [19,21,25],.d [13,22,26],.d [12,15,261],.d [17,144,155]],.d [9,13,22,26],.p 261 [.d [23,13,269],.d [20,242,269],.d [21,25,192],.d [25,2,13]],.d [144,21,25,102],.d [17,144,249,9],.d [19,155,260,113]],.p 18 [.d [11,25,7,21],.d [20,10,24,103],.d [10,169,125,263],.d [17,15,25,21],.d [19,10,149,25]],.p 20 [.p 19 [.d [14,18,24],.d [22,255,233],.d [22,246,26]],.p 18 [.d [10,24,1],.d [20,21,34],.d [23,13,200],.d [17,15,10],.d [19,149,175]],.p 23 [.d [22,259,204],.p 175 [.d [24,197],.d [26,46],.d [23,18],.d [82,64]],.d [176,175,235],.d [18,24,192],.d [175,73,206]],.d [18,1,24,233]],.p 12 [.d [14,18,5,185],.d [7,18,22,184],.d [7,18,22,184]],.p 145 [.d [116,246,22,26],.d [20,13,169,236],.p 249 [.d [13,22,184],.d [11,21,109],.d [22,218,43]],.d [19,11,203,85]],.d [17,139,10,169,184]],.p 14 [.p 144 [.p 16 [.d [8,209,257],.d [261,9,24],.d [144,9,13],.d [19,155,9]],.p 155 [.d [13,9,26],.d [13,20,9],.d [117,25,264],.d [16,19,117]],.d [20,9,260,196],.d [12,14,155,185],.d [16,233,255,197]],.p 16 [.p 261 [.d [22,25,13],.d [16,24,6],.d [20,25,7],.d [23,13,2],.d [21,260,3]],.d [9,144,155,261],.d [144,155,24,6],.d [249,261,223,214],.d [19,144,261,11]],.d [19,9,144,261,266],.p 9 [.d [144,6,2,256],.p 21 [.d [20,6,250],.d [22,24,155],.d [20,13,262],.d [16,24,6],.d [249,243,1]],.d [11,137,261,189],.d [16,6,117,178],.d [126,16,6,178]],.p 12 [.d [9,155,261,5],.d [7,11,21,70],.d [9,155,261,5]]],.p 10 [.p 242 [.p 261 [.d [14,16,2],.d [22,25,8],.d [16,24,3],.d [20,25,2],.p 1 [.d [20,3],.d [25,185],.d [192,6],.d [192,3],.d [23,42],.d [3,9]],.d [21,260,6]],.d [9,16,5,26],.d [24,143,3,237],.d [18,5,148,172],.d [12,10,21,204],.d [14,5,11,26]],.p 15 [.d [16,255,197,216],.d [20,169,242,7],.d [12,14,105,26],.p 16 [.d [14,26,234],.d [8,231,261],.d [223,259,207],.d [18,19,231]]],.p 18 [.p 15 [.d [20,16,26],.d [12,14,23],.d [13,23,218]],.d [20,11,131,26],.p 25 [.d [123,169,266],.d [23,123,5],.d [123,209,183],.d [20,123,33],.d [174,5,123]],.p 19 [.d [20,16,26],.d [14,22,171],.d [16,267,196]]],.p 9 [.p 7 [.d [2,13,194],.d [12,26,81],.d [9,14,26],.d [221,250,204],.d [4,209,8],.d [12,14,15]],.p 14 [.d [2,16,6],.d [19,2,13],.d [11,261,189],.d [12,15,2]],.d [2,113,150,105],.d [224,242,218,257],.d [12,11,250,204]],.p 11 [.p 115 [.d [14,16,4],.d [81,250,204],.d [18,20,8],.d [11,14,261],.d [15,150,6]],.d [9,3,16,26],.d [114,9,3,115],.d [3,243,216,251],.d [18,19,143,3]],.p 12 [.p 7 [.d [261,4,196],.d [9,14,26],.d [21,220,92],.d [5,26,104],.d [12,14,15]],.d [9,5,122,26],.d [15,7,110,207]]]]
private noncomputable def cert1part9 : Tree := .p 20 [.p 18 [.p 16 [.p 14 [.d [17,21,0],.d [21,0,6],.d [19,262,195],.d [13,22,231],.d [12,15,21],.d [17,16,0]],.d [11,0,23,109],.p 21 [.d [20,24,242],.d [13,2,25],.d [20,18,24],.d [19,13,262],.d [13,22,1]],.d [261,243,189,222],.d [17,13,23,0],.d [19,23,231,89]],.p 11 [.p 15 [.d [17,0,4],.d [22,4,8],.d [20,10,4],.d [12,14,169],.d [13,22,232],.d [17,18,0]],.d [25,251,224,230],.p 3 [.d [15,193,197],.d [15,197,202],.d [8,25,2],.d [8,2,25],.d [0,22,4],.d [0,22,6]],.p 12 [.d [114,268,210],.d [17,4,0],.d [235,4,127],.d [10,4,236]],.d [235,224,25,110],.d [19,18,117,269]],.p 20 [.p 15 [.d [17,23,0],.d [10,22,1],.p 20 [.z],.d [12,14,23],.d [13,22,45],.d [18,17,114]],.p 21 [.d [13,23,34],.p 22 [.d [15,23],.d [24,3],.d [19,21],.d [17,23],.d [23,165]],.d [19,22,137],.d [16,262,193],.p 23 [.d [22,45],.d [24,45],.d [18,45],.d [26,3]]],.d [168,232,240,190]],.p 13 [.p 16 [.d [11,21,15],.d [14,259,204],.d [13,21,174],.d [249,21,174],.d [18,19,155]],.d [174,145,266,226],.d [12,174,117,34],.d [11,14,174,34],.d [150,26,22,103]],.p 17 [.d [15,25,242,224],.d [12,158,263,115],.d [10,125,170,37],.d [150,10,92,196]],.d [19,15,25,235,226]],.p 17 [.p 14 [.p 16 [.d [15,0,155],.d [11,23,0],.d [21,260,194],.d [15,13,0],.d [17,14,23],.d [19,18,260]],.d [21,0,6,153],.d [19,22,13,1],.d [21,6,0,153],.d [12,21,15,0],.d [17,21,109,0]],.p 12 [.d [15,21,0,4],.d [4,15,21,0],.d [127,5,9,21],.d [14,10,0,23]],.p 15 [.p 18 [.d [10,16,25],.d [20,16,267],.d [249,26,240],.d [17,15,21],.d [19,11,25]],.d [10,21,25,95],.p 20 [.d [18,22,45],.d [22,13,192]],.d [12,14,23,0],.p 246 [.d [14,23,8],.d [21,9,25],.p 8 [.d [203,212],.d [13,0],.d [7,82],.d [0,9],.d [116,234]],.d [19,145,261]],.d [17,18,139,24]],.p 14 [.d [22,9,247,194],.d [16,22,1,7],.d [19,9,144,197],.d [21,9,137,0],.d [12,21,0,108]],.p 18 [.d [16,22,10,1],.p 22 [.d [24,11,1],.d [21,25,11],.d [19,14,23],.d [20,15,163],.d [21,183,11]],.d [22,1,113,217],.d [10,22,26,125],.d [19,16,10,1]]],.p 17 [.p 18 [.d [146,235,259,196],.d [0,133,114,177],.p 21 [.d [13,23,262],.d [14,23,0],.d [19,23,266],.d [14,249,262],.d [14,23,262]],.d [17,15,21,0],.d [19,133,264,220]],.p 12 [.d [18,21,0,4],.d [18,21,4,0],.d [13,9,260,194],.d [18,21,9,0]],.p 18 [.p 21 [.d [13,259,265],.d [16,25,2],.d [19,22,14],.p 262 [.d [24,209],.d [266,46],.d [18,180],.d [22,180],.d [0,6]],.d [16,24,1]],.d [15,21,11,25],.d [263,152,132,202],.d [17,249,10,25],.d [19,15,11,25]],.d [22,247,9,259,194],.p 21 [.d [14,16,10,0],.p 24 [.d [264,10,35],.d [262,226,193],.d [21,16,0],.d [19,251,10],.d [0,4,10]],.d [19,14,10,36],.d [22,16,24,10],.d [22,1,113,217]]],.p 17 [.p 15 [.p 18 [.d [22,16,10],.d [23,13,34],.d [15,17,34],.d [19,11,176]],.d [23,14,34,10],.d [22,241,114,215],.p 14 [.d [13,21,34],.d [16,7,22],.d [19,21,8],.d [13,138,22],.d [144,23,8]],.d [17,18,34,230]],.p 12 [.d [13,23,34,9],.d [4,34,125,118],.p 5 [.d [175,159,230],.d [10,34,23],.d [13,34,235],.d [24,9,33],.d [175,30,9],.d [23,224,227]],.d [13,9,23,34]],.p 22 [.p 21 [.d [14,175,149],.d [19,22,14],.d [24,246,13],.d [13,23,34]],.p 24 [.d [23,13,34],.d [175,131,226],.d [21,23,34],.d [19,26,13],.d [34,4,13]],.d [19,175,139,235],.d [175,13,204,206]],.p 14 [.p 21 [.d [22,24,9],.d [19,22,14],.d [16,266,84],.d [23,9,34]],.d [13,246,34,177],.d [19,21,9,13],.d [243,6,34,177],.d [12,144,34,108]],.p 15 [.p 16 [.d [14,176,10],.d [9,13,34],.d [21,23,13],.d [15,224,191],.d [18,19,259]],.d [18,235,7,268],.d [12,18,14,34],.d [18,251,115,263]]],.p 17 [.p 1 [.p 13 [.d [21,6,153],.d [14,26,5],.d [18,14,269],.d [12,6,117],.p 11 [.d [6,193],.d [133,104],.d [104,233],.d [12,26],.d [19,18]],.d [14,249,232]],.p 0 [.d [13,24,3],.d [25,13,2],.d [19,25,13],.d [22,32,140],.d [25,7,13]],.d [25,2,227,244],.d [25,2,227,244],.p 23 [.d [15,268,155],.d [22,4,13],.d [25,185,13],.d [21,184,4],.d [18,26,3]],.d [268,9,13,68]],.p 12 [.d [15,22,1,5],.d [15,22,1,11],.d [127,22,1,5],.d [13,22,1,7]],.p 15 [.d [18,1,24,233],.d [1,13,24,7],.d [12,14,1,24],.p 246 [.d [13,21,49],.d [234,1,24],.d [21,23,8],.d [19,145,234]],.d [17,18,139,1]],.p 22 [.d [21,144,25,9],.p 144 [.d [155,14,1],.d [23,251,14],.d [12,23,251],.d [14,23,8]],.d [19,21,25,144],.d [14,25,152,36]],.p 18 [.d [15,22,1,224],.p 22 [.d [21,25,11],.d [183,228,205],.d [19,21,25],.d [25,2,11]],.d [22,10,1,125],.d [19,16,25,10]]]]
private noncomputable def cert1part10 : Tree := .p 14 [.p 16 [.p 17 [.p 14 [.d [15,6,155],.d [13,243,267],.d [12,18,185],.d [15,9,264]],.p 20 [.d [158,263,202],.d [21,18,233],.d [15,268,200],.d [22,202,43]],.d [12,261,115,196],.p 18 [.d [13,24,229],.d [20,13,24],.p 24 [.d [21,22],.d [264,202],.d [25,34],.d [21,249],.d [19,161],.d [26,5]],.d [17,139,249],.d [19,149,264]],.d [14,16,22,252],.d [261,127,226,217]],.p 11 [.d [4,8,139,262],.d [13,9,256,196],.p 3 [.d [10,153,269],.d [8,139,181],.d [22,5,9],.d [0,15,9],.d [22,10,1],.d [22,10,6]],.d [4,8,139,262],.p 13 [.d [236,88,193],.d [123,14,21],.d [12,104,22],.d [122,6,22]],.d [19,16,18,22]],.p 21 [.p 20 [.d [18,22,1],.d [21,18,56],.d [17,185,67],.d [15,266,191]],.p 23 [.d [15,2,25],.d [24,15,171],.d [20,22,189],.d [162,26,233],.d [15,190,44]],.d [20,24,235,226],.p 22 [.d [14,23,2],.d [15,24,1],.d [20,170,185],.d [23,15,57],.d [23,15,0]]],.p 13 [.p 17 [.d [244,211,221],.d [20,134,91],.d [12,22,6],.d [6,267,192],.d [16,151,14],.d [15,150,261]],.d [124,256,144,262],.d [21,18,8,263],.p 12 [.d [249,8,4],.d [5,230,147],.d [120,249,5],.d [131,113,210]],.d [124,243,261,214]],.p 14 [.p 17 [.d [20,242,9],.p 12 [.d [232,223],.d [9,122],.d [13,80],.d [14,15]],.d [22,9,263],.d [15,150,9]],.p 15 [.d [8,22,231],.d [20,223,214],.d [14,12,22],.d [17,7,162]],.d [137,13,9,261],.d [128,108,195,262]],.p 19 [.d [11,17,204,100]]],.p 21 [.p 20 [.p 17 [.d [12,18,1],.d [22,13,1],.d [14,16,25],.d [15,25,224]],.p 21 [.d [22,18,1],.d [16,24,46],.d [18,269,206]],.d [22,13,45,143],.p 13 [.d [0,23,6],.d [18,0,117],.d [12,0,23],.d [14,11,0],.d [15,249,0]]],.p 22 [.p 13 [.d [23,2,6],.d [11,23,2],.d [21,20,155],.d [12,262,256],.d [14,11,262],.d [15,249,2]],.d [20,15,170,207],.p 17 [.d [20,257,209],.d [12,25,57],.d [14,16,25],.d [15,25,257]],.p 24 [.d [23,0,13],.d [197,237,216],.d [21,23,0],.d [19,151,26],.d [0,4,13]]],.p 20 [.p 17 [.d [12,262,115],.d [22,266,84],.d [14,16,262],.d [18,115,197]],.d [22,143,196,232],.p 18 [.d [15,23,0],.d [13,182,195],.d [23,196,200],.d [15,17,182],.d [19,16,182]]],.p 13 [.d [24,150,227,199],.d [16,10,195,76],.d [12,16,195,209],.d [14,11,180,269],.p 15 [.d [16,161,236],.d [10,23,223],.d [20,22,8],.d [14,12,23],.d [18,10,24]]],.p 13 [.p 1 [.d [262,8,57],.d [187,191,206],.d [26,230,82],.d [20,0,6],.d [2,23,42],.d [26,230,82]],.d [249,2,235,256],.p 12 [.d [191,187,206],.d [17,5,230],.d [235,5,230],.d [14,5,15]],.d [14,11,187,191],.d [16,187,191,206]]],.p 17 [.p 20 [.d [22,13,1,7],.d [146,9,260,194],.d [21,13,175,7],.d [21,13,0,9]],.p 12 [.d [172,237,267,231],.d [9,172,13,267],.d [21,239,224,70],.d [14,22,227,217]],.d [21,25,144,230,224],.d [14,22,16,97,178],.p 22 [.p 9 [.d [18,24,1],.d [16,2,124],.d [18,24,223],.d [18,24,6],.d [12,2,11]],.d [172,9,18,3],.d [20,15,9,257],.d [172,9,18,3]]],.p 17 [.p 20 [.d [22,124,1,134],.p 13 [.d [22,11,146],.d [18,6,22],.d [12,6,22],.d [6,16,22]],.d [21,161,227,214],.d [21,15,0,6]],.p 12 [.d [21,230,137,82],.d [22,4,226,248],.d [13,230,172,267],.d [14,139,7,11]],.p 21 [.d [20,24,108,212],.d [22,11,146,189],.d [20,13,24,226],.d [249,233,269,227],.d [24,243,1,122]],.d [14,126,22,16,6],.p 22 [.p 18 [.d [137,24,6],.d [13,170,207],.d [13,20,11],.d [123,264,25],.d [19,16,10]],.d [172,6,10,267],.d [20,137,242,257],.d [172,6,10,34]]],.p 12 [.p 139 [.p 20 [.d [13,22,1],.d [158,201,194],.d [21,13,175],.d [21,13,0]],.d [12,172,229,267],.d [13,172,4,37],.d [15,21,96,70]],.p 7 [.d [13,22,110,26],.d [13,110,172,267],.d [6,10,172,267],.d [0,21,95,96],.p 13 [.d [6,21,101],.d [10,21,103],.d [20,155,2],.d [12,10,230],.d [15,8,21]]],.d [139,7,11,21,70],.p 139 [.d [21,25,113,222],.d [21,25,113,222],.d [15,242,96,173]]],.p 13 [.p 6 [.d [15,21,9,5],.d [11,15,21,5],.d [15,21,3,9],.d [7,16,22,74],.d [16,22,1,5]],.p 11 [.d [6,15,21,193],.d [155,172,224,211],.d [16,9,3,178],.d [12,122,22,71],.d [19,9,143,33]],.p 20 [.d [17,145,109,269],.d [21,15,9,266],.p 18 [.p 15 [.d [233,103],.d [13,16],.d [17,18]],.d [16,175,49],.d [15,17,242],.d [19,11,23]],.d [15,22,108,201]],.p 12 [.d [21,241,4,226],.d [17,21,233,211],.d [11,21,132,5]],.p 21 [.p 20 [.d [17,145,109],.d [15,108,201],.d [22,109,220]],.p 109 [.d [225,74,32],.d [12,7,24],.d [16,124,250],.d [70,200,204],.d [7,116,24]],.d [151,254,103,266],.d [109,254,26,66]]]]
private noncomputable def cert1part11 : Tree := .p 0 [.p 17 [.p 14 [.d [22,151,26,5],.d [22,13,26,9],.d [22,124,26,5],.d [12,15,26,173],.d [17,151,26,5]],.p 20 [.d [161,1,5,246],.d [21,15,5,49],.d [22,161,234,213],.d [0,25,243,232]],.p 12 [.p 15 [.d [161,151,4],.d [25,4,8],.d [20,22,7],.d [12,14,25],.d [151,7,25],.d [17,161,7]],.d [124,5,15,26],.p 127 [.d [267,230,235],.d [10,25,227],.d [20,22,9],.d [151,25,103],.d [17,161,113]],.d [14,10,262,204]],.p 22 [.d [188,246,189,237],.d [24,25,144,226],.p 20 [.d [24,251,241],.d [21,161,5],.d [24,25,35]],.d [24,0,15,200]],.p 14 [.d [21,25,144,9],.p 151 [.d [252,223,201],.d [9,144,25],.d [24,144,261],.d [263,7,200]],.d [9,137,26,5],.d [12,151,25,108]],.p 161 [.d [15,267,224,191],.p 25 [.d [22,124,256],.d [124,1,5],.d [161,255,124],.d [255,0,174],.d [124,266,100]],.p 20 [.d [267,10,165],.d [15,22,178],.d [0,21,10]],.d [267,10,237,203]]],.p 24 [.p 21 [.p 14 [.p 151 [.d [15,267],.d [124,7],.d [21,24],.d [15,13],.d [14,17]],.d [22,151,6],.d [22,13,7],.d [12,22,244],.d [22,9,248]],.d [22,13,1,7],.p 20 [.d [173,243,222],.d [17,23,7],.d [0,161,188]],.d [24,151,262,7],.d [26,2,13,17]],.p 26 [.d [2,17,6,23],.d [25,189,243,222],.d [172,27,252,205],.d [2,6,17,23]],.p 21 [.p 14 [.d [22,189,222],.d [17,2,23],.d [13,17,2],.d [12,2,23],.d [151,7,256]],.d [20,151,58,217],.d [20,151,262,7],.d [26,151,139,227]],.p 22 [.d [17,58,244,175],.d [23,58,217,227],.d [23,172,237,216],.d [0,175,243,232]],.p 17 [.d [14,35,4,262],.d [172,161,82,211],.p 12 [.d [144,230,224],.d [5,124,15],.d [4,127,54],.d [4,5,14]],.p 14 [.d [21,144,4],.d [151,74,81],.d [151,98,93],.d [12,151,217]],.p 161 [.d [151,180,5],.p 124 [.d [66,7],.d [151,242],.d [10,4],.d [12,9],.d [14,235]],.d [20,263,10],.d [26,174,242]]]],.p 24 [.p 21 [.d [14,26,8,56],.d [22,26,235,218],.d [20,26,56,8],.d [24,13,262,204],.p 13 [.d [5,173,243],.d [161,22,124],.d [12,22,8],.d [14,193,226],.d [151,262,139]]],.p 17 [.d [22,14,4,8],.d [161,172,4,8],.p 12 [.d [5,15,1],.d [124,15,1],.d [4,127,84],.d [14,4,10]],.d [24,22,1,13],.p 14 [.d [21,144,9],.d [151,7,66],.d [151,6,257],.d [12,151,66]],.p 161 [.d [15,1,224],.d [180,222,226],.d [20,10,4],.d [26,10,237]]],.p 21 [.d [26,14,256,8],.d [20,26,151,3],.d [20,179,151,3],.d [2,13,23,17]],.p 22 [.d [17,26,66,244],.d [188,243,189,235],.d [23,172,131,60],.d [0,26,15,56]],.p 26 [.d [263,2,17,8],.d [25,2,13,215],.d [21,17,77,8],.d [2,17,41,13]]],.p 20 [.p 24 [.d [2,196,256,247],.p 161 [.d [204,251,207],.d [124,174,15],.d [20,4,147],.d [26,13,202],.d [174,17,13]],.d [172,242,39,236],.d [22,26,139,235],.d [26,256,5,144]],.p 17 [.d [14,22,202,166],.d [12,21,25,108],.p 22 [.d [24,15,191],.d [25,21,15],.d [20,188,255],.d [0,172,183]],.d [14,24,25,223],.p 24 [.d [22,161,28],.d [21,25,10],.d [25,151,10],.d [21,25,4]]],.p 21 [.d [161,178,14,46],.d [161,173,46,201],.d [46,161,246,201],.p 24 [.d [26,2,17],.d [173,161,192],.d [188,17,202]]],.p 1 [.d [182,144,164,78],.d [25,2,13,95],.d [2,17,185,13],.d [26,17,3,13],.d [26,268,17,8]]],.p 22 [.p 14 [.p 21 [.d [20,1,24],.d [22,262,151],.d [20,262,24],.d [266,256,191],.d [24,1,151]],.d [24,31,3,13],.p 24 [.d [22,21,124],.d [2,124,180],.d [21,151,256],.d [22,17,26],.d [26,30,124]],.d [12,15,24,3],.d [17,151,26,3]],.p 17 [.p 20 [.d [182,146,193],.d [262,146,193],.d [22,21,161]],.d [12,26,3,243],.d [22,24,13,207],.d [14,26,3,239],.d [161,172,210,231]],.p 24 [.d [2,158,248,263],.d [26,17,244,227],.d [22,173,26,256],.d [17,26,30,71]],.p 20 [.d [181,182,199,227],.d [158,172,267,210],.d [21,158,3,145]],.p 25 [.d [20,17,172,3],.p 1 [.d [20,183,58],.d [3,15,9],.d [172,26,3],.d [2,185,257],.d [2,15,210]],.d [68,161,191,246],.d [26,39,145,242]]],.p 24 [.p 22 [.p 2 [.d [1,14,5],.d [3,14,26],.d [1,5,14],.d [24,267,14],.d [5,21,26]],.d [2,17,262,8],.d [20,2,8,160],.d [24,25,7,13]],.p 5 [.d [2,3,17,13],.p 12 [.d [10,23,54],.d [4,17,8],.d [5,10,213],.d [7,17,13]],.d [7,158,202,263],.d [24,2,8,158],.d [3,7,83,182],.d [7,202,158,263]],.p 21 [.d [26,14,256,5],.d [20,26,151,256],.d [20,179,151,256],.d [1,151,5,139]],.p 22 [.d [17,26,84,244],.d [26,256,84,144],.d [20,26,84,71]],.p 2 [.d [26,17,13,71],.d [26,3,17,13],.d [21,4,17,8],.d [26,17,71,136]]]]
private noncomputable def cert1part12 : Tree := .p 11 [.p 16 [.p 14 [.p 21 [.d [20,4,147],.d [24,18,3],.d [20,13,267],.d [16,22,4],.d [22,18,1]],.d [17,21,3,7],.d [11,21,137,74],.d [12,6,256,152],.d [16,108,206,266]],.p 13 [.p 17 [.d [14,22,4],.d [18,172,3],.d [12,267,8],.d [22,178,8],.d [14,16,264],.d [18,15,3]],.d [11,17,23,90],.d [18,21,6,193],.p 12 [.d [155,6,193],.d [5,229,256],.d [11,155,227],.d [14,4,10]],.d [14,113,193,203],.d [16,6,15,193]],.p 11 [.p 15 [.d [14,22,4],.d [17,230,3],.d [20,22,8],.d [14,12,8],.d [16,13,229],.d [18,8,256]],.d [162,133,229,220],.d [12,18,32,66],.d [14,18,4,8]],.p 21 [.d [20,136,209,215],.d [18,22,6,28],.p 20 [.d [18,24,265],.d [22,202,221],.d [23,243,0]],.d [18,24,120,1]],.p 18 [.p 20 [.d [21,23,8],.d [21,18,120],.d [15,23,6],.p 0 [.d [24,1],.d [26,32],.d [202,42],.d [22,32],.d [204,67]]],.p 11 [.d [13,149,4],.d [120,149,3],.d [138,8,4]],.d [13,20,149,3],.d [174,246,262,225],.p 15 [.d [149,138,267],.d [67,77,92],.d [20,22,8],.d [138,12,8]]],.p 14 [.d [17,13,195,207],.p 15 [.d [8,18,4],.d [20,22,7],.d [14,121,91],.d [17,131,231]],.d [137,155,230,3],.p 12 [.d [13,9,3],.d [17,234,7],.d [11,231,6],.d [9,134,3]]]],.p 17 [.p 14 [.d [16,230,178,196],.d [22,6,18,71],.d [11,6,22,231],.d [12,22,18,8],.p 16 [.d [17,13,23],.d [17,21,106],.d [17,267,232]]],.p 20 [.d [21,15,9,25],.d [18,21,88,211],.d [13,181,9,66],.d [15,9,193,38]],.p 12 [.p 18 [.d [16,4,231],.d [11,15,5],.d [20,4,10],.d [145,26,133],.d [17,13,4]],.d [11,15,76,202],.d [18,246,191,78],.p 14 [.d [16,113,178],.d [9,120,162],.d [11,241,78],.d [17,9,16]]],.p 22 [.d [18,172,88,211],.d [24,18,3,9],.d [20,24,9,196],.d [24,3,15,9]],.p 14 [.p 155 [.d [16,178,105],.d [11,144,21],.d [20,13,263],.d [21,144,25]],.d [9,152,241,256],.d [11,16,6,231],.d [12,246,152,217]],.p 9 [.p 242 [.d [10,76,93],.d [16,24,243],.d [18,25,4],.d [12,8,209],.d [11,14,209]],.p 14 [.d [16,228,178],.d [223,234,65],.d [12,143,6]],.p 228 [.d [6,2,227],.d [243,223,1],.d [12,223,1],.d [14,243,10]],.p 223 [.d [0,26,131],.d [228,15,50],.d [6,72,204],.d [0,57,242],.d [7,228,8]],.p 11 [.d [12,18,224],.d [12,226,198],.d [14,10,6]]]],.p 16 [.p 13 [.d [14,8,172,266],.d [20,14,10,263],.d [21,155,231,210],.d [11,21,6,17],.d [16,8,257,266]],.p 18 [.p 20 [.d [21,10,25],.d [18,21,13],.d [15,268,200],.d [0,23,10]],.d [20,13,155,114],.p 155 [.d [14,22,26],.d [12,26,108],.d [22,26,118],.d [16,14,25]],.p 15 [.d [17,138,177],.d [10,174,103],.d [20,22,45],.d [14,12,23],.d [16,13,177]]],.p 21 [.d [24,1,145,224],.p 22 [.d [14,23,2],.d [15,155,3],.d [20,232,208],.d [23,15,57],.d [23,15,0]],.d [18,13,24,265],.d [24,1,145,224]],.p 13 [.p 149 [.d [138,22,5],.d [18,172,6],.p 12 [.d [229,220],.d [11,4],.d [13,111],.d [138,15]],.d [22,6,10],.d [18,15,256]],.d [18,21,8,263],.p 12 [.d [249,8,4],.d [111,84,193],.d [120,249,111],.d [131,227,193]],.d [11,249,42,216]],.p 14 [.d [17,230,195,262],.p 15 [.p 8 [.d [0,6],.d [13,82],.d [0,220],.d [223,189],.d [11,91]],.d [20,22,232],.d [14,121,131],.d [17,162,7]],.d [11,13,137,72],.p 12 [.p 109 [.d [231,1],.d [6,228],.d [7,218],.d [9,13]],.d [17,219,53],.d [11,4,103],.d [13,9,96]]]],.p 16 [.p 14 [.d [155,172,231,210],.d [17,21,3,230],.d [11,13,243,108],.d [119,18,66,32],.d [16,108,3,178]],.p 13 [.d [6,232,174,55],.d [18,21,8,193],.d [12,8,263,199],.d [11,119,104,256],.d [16,10,210,268]],.p 18 [.d [20,24,3,134],.d [20,24,107,219],.d [21,13,155,3],.d [21,13,174,209]],.p 18 [.p 20 [.d [21,23,10],.d [18,21,13],.d [23,246,224],.d [232,1,217]],.d [13,20,149,3],.d [174,246,224,262],.p 15 [.d [149,138,267],.d [8,114,55],.d [20,22,45],.d [138,234,3]]],.p 13 [.d [14,18,3,223],.d [21,8,14,256],.d [18,131,8,221],.d [11,18,119,8]]],.p 12 [.p 16 [.d [21,9,5,15],.d [120,17,7,23],.d [18,24,9,185],.d [18,229,193,220],.d [120,232,256,95]],.p 4 [.d [10,24,26,234],.d [221,236,202,257],.d [16,114,193,45],.d [10,234,267,269],.d [26,256,234,117]],.p 10 [.d [3,232,238,223],.d [4,8,117,243],.d [97,117,80,162],.d [9,5,207,246]],.p 120 [.d [229,21,96,144],.d [121,4,8,18],.d [121,20,4,219],.d [121,8,18,4]]],.p 14 [.p 13 [.d [8,21,17,193],.d [6,155,256,34],.d [12,18,21,6],.d [16,6,145,178]],.p 16 [.p 15 [.d [8,10,22],.d [6,256,34],.d [14,12,22],.d [16,13,22],.d [18,114,22]],.d [18,22,42,216],.d [18,22,42,216],.d [14,17,98,181]],.p 16 [.d [110,224,267,239],.d [243,9,136,174],.d [13,111,162,87],.d [14,18,232,223]],.p 12 [.d [138,139,4,86],.d [110,243,155,201],.d [138,139,6,71]],.p 9 [.d [143,4,155,40],.d [12,17,93,212],.d [143,155,222,40],.d [6,143,155,2]]]]
private noncomputable def cert1part13 : Tree := .p 20 [.p 17 [.p 14 [.d [13,4,25,143],.d [15,5,9,261],.d [19,7,25,122],.d [6,138,158,178],.d [12,244,257,266],.d [7,22,18,70]],.p 12 [.p 11 [.d [4,10,16],.d [9,5,18],.d [13,7,24],.d [3,16,7],.d [10,14,24],.d [19,10,25]],.d [9,13,260,194],.d [14,15,4,25]],.p 22 [.d [19,20,5,122],.p 24 [.d [2,161,246],.d [25,4,16],.d [263,2,242],.d [19,0,76],.d [168,223,236]],.p 25 [.d [24,3,7],.d [5,1,16],.d [5,26,16],.d [20,0,4],.d [174,6,248]],.d [19,14,85,205],.d [15,172,175,4],.p 0 [.d [24,25,7],.d [3,161,246],.d [2,161,246],.d [19,24,3],.d [20,25,172],.d [2,161,8]]],.p 14 [.d [9,13,261,194],.p 24 [.d [22,155,4],.d [155,191,212],.d [4,155,0],.d [16,21,25],.d [19,25,76],.d [2,155,6]],.d [19,9,25,96],.d [9,13,260,194],.d [12,144,24,108]],.p 15 [.p 18 [.d [19,10,25],.d [11,24,7],.d [20,10,237],.d [10,171,183],.d [19,16,10]],.p 16 [.d [14,24,8],.d [9,24,119],.d [261,8,4],.d [15,13,24],.d [18,8,24]],.d [20,10,16,4],.d [12,14,25,215],.p 7 [.d [10,25,4],.d [14,9,24],.d [10,6,24],.d [96,0,4],.d [9,131,24]]]],.p 19 [.p 18 [.d [15,0,4,21],.d [11,5,22,26],.d [20,13,4,37],.p 174 [.d [16,0,4],.d [25,16,7],.d [25,4,158],.d [20,16,24],.d [25,16,7]],.d [17,21,114,0],.d [19,11,7,259]],.p 14 [.p 13 [.d [8,259,207],.d [18,5,124],.d [20,18,5],.d [12,230,0],.d [14,5,11],.d [5,151,145]],.d [17,21,0,4],.d [172,230,267,220],.d [13,172,7,267],.d [12,15,21,0],.d [17,7,21,70]],.p 22 [.d [17,5,248,265],.p 21 [.d [14,24,207],.d [20,24,7],.d [20,161,24],.p 179 [.d [24,7],.d [262,46],.d [0,23],.d [161,262],.d [23,56]],.d [24,151,1]],.d [25,7,257,235],.d [20,15,26,5],.d [17,24,265,191],.p 0 [.d [24,25,7],.d [5,76,251],.d [2,265,8],.d [20,25,172],.d [188,8,207]]],.p 18 [.d [0,15,4,133],.p 0 [.d [13,22,4],.d [24,13,114],.d [24,7,13],.d [20,24,7],.d [24,31,3],.d [22,8,4]],.d [20,11,24,7],.d [11,26,22,5],.d [17,11,7,186]]],.p 1 [.p 25 [.d [22,5,16,26],.p 0 [.d [23,2,6],.d [1,7,16],.d [19,24,7],.d [20,25,1],.d [3,22,26],.d [5,26,16]],.d [17,5,23,31],.d [85,161,246,205],.d [20,0,92,16],.p 23 [.d [18,24,3],.d [259,3,7],.d [20,22,162],.d [26,67,70],.d [24,1,16]]],.p 0 [.d [25,4,8,21],.p 5 [.d [24,232,228],.d [2,6,16],.d [3,26,16],.d [25,2,6],.d [0,7,263],.d [12,2,8]],.d [19,5,23,31],.d [20,1,25,7],.d [30,31,22,16],.p 24 [.d [2,22,16],.d [26,3,16],.p 3 [.d [25,181],.d [2,84],.d [11,91],.d [1,23],.d [25,5],.d [4,8]],.d [25,17,168],.d [2,184,179]]],.p 2 [.d [22,16,191,224],.d [0,23,222,230],.p 3 [.d [22,7,168],.d [4,21,10],.d [2,0,22],.d [1,4,10],.d [25,6,21],.d [11,23,7]],.d [1,26,5,16],.d [0,3,21,9],.d [21,268,224,216],.d [5,21,231,232]],.p 20 [.d [25,4,131,226],.d [0,4,15,21]],.p 2 [.d [168,22,201,223],.p 0 [.d [25,4,251],.d [19,191,4],.d [2,22,251],.d [24,7,251]],.d [26,3,225,246],.d [0,22,4,16],.d [187,251,86,257],.d [30,36,114,152]],.p 3 [.d [191,256,68,95],.d [28,222,243,264],.d [11,21,85,31],.p 0 [.d [25,2,16],.d [5,22,26],.d [2,19,69],.d [2,212,235]],.d [25,42,21,215],.d [11,261,268,7]],.p 4 [.d [26,9,5,257],.d [11,21,31,85],.d [2,6,23,259],.d [26,72,184,227],.d [12,6,24,232]]],.p 13 [.p 14 [.d [18,22,223,201],.p 18 [.d [15,174,5],.d [19,141,4],.d [13,259,9],.d [23,262,9],.d [17,15,224],.d [19,16,4]],.d [19,22,7,201],.p 13 [.d [161,7,259],.d [6,259,10],.d [12,161,230],.d [161,5,11]],.d [15,119,201,209],.d [17,7,16,201]],.p 21 [.p 19 [.d [21,14,4],.d [151,0,4],.d [18,178,120]],.d [18,22,4,8],.d [19,14,4,8],.d [150,263,227,199],.d [16,24,1,7]],.p 21 [.p 19 [.d [21,18,14],.d [161,124,0],.d [178,10,265]],.d [5,264,243,222],.d [19,14,4,10],.p 5 [.d [24,262,11],.d [56,11,23],.d [24,56,11],.d [262,269,10],.d [0,81,263],.d [13,12,263]],.d [16,24,1,7]],.p 12 [.d [168,144,230,224],.d [11,161,97,176],.d [10,14,168,4]],.p 5 [.d [11,14,0,175],.d [10,14,168,4],.d [11,161,7,176],.d [11,21,25,79],.d [0,6,21,153]],.p 5 [.d [21,0,15,4],.d [18,24,3,7],.d [259,116,211,225],.d [6,21,15,65],.d [0,21,4,15]]],.p 15 [.p 17 [.d [12,251,164,266],.d [22,246,194,201],.p 9 [.d [45,24,7],.d [14,4,191],.d [16,4,191],.d [45,223,24],.d [117,259,204],.d [12,237,23]],.d [14,18,24,223]],.p 18 [.p 19 [.d [14,267,192],.d [21,34,4],.d [18,21,4]],.d [232,176,240,268],.p 23 [.d [183,7,67],.d [22,7,160],.d [21,175,75],.d [22,26,5]],.d [15,17,262,4],.d [19,11,99,176]],.p 22 [.p 21 [.d [13,23,2],.d [19,23,232],.d [19,22,14],.d [24,227,233],.d [16,23,5]],.d [175,251,4,10],.d [19,23,14,232],.d [17,23,232,208],.d [23,34,152,10]],.p 12 [.d [17,23,232,208],.d [23,82,139,251],.d [10,14,4,169]],.p 7 [.p 13 [.d [14,23,34],.d [23,34,6],.d [145,232,22],.d [12,8,22],.d [14,5,11]],.d [14,23,5,112],.d [13,158,263,202],.d [13,158,263,202],.d [232,109,176,196]],.p 17 [.d [12,18,7,22],.d [18,251,115,4],.d [14,18,203,193]]],.p 0 [.p 1 [.p 25 [.d [22,23,6],.d [17,24,6],.d [23,92,145],.d [5,26,16]],.p 0 [.d [26,3,16],.d [19,24,7],.d [22,31,202],.d [68,16,52]],.p 2 [.d [21,268,7],.d [0,171,9],.d [5,68,251],.d [1,21,7],.d [0,22,9],.d [5,24,54],.p 251 [.d [268,15],.d [9,43],.d [0,268],.d [15,13],.d [9,231]]],.d [28,243,222,264],.d [268,68,7,164],.p 4 [.d [23,259,6],.d [3,251,7],.d [259,268,8],.d [26,72,227],.d [12,6,251]]],.p 25 [.d [22,1,5,16],.p 5 [.d [3,259,242],.d [13,2,105],.p 6 [.d [193,41],.d [7,235],.d [5,25],.d [4,7],.d [198,1],.d [13,231]],.d [25,2,29],.d [0,6,259],.d [12,13,268]],.d [17,1,266,84],.d [23,266,145,200],.d [171,183,86,150]],.p 25 [.d [22,7,16,193],.d [1,5,16,31],.d [22,7,16,202],.d [18,24,68,7],.p 266 [.d [13,21,7],.d [19,22,139],.d [5,198,16],.d [171,183,8]]],.d [19,1,5,31,122],.d [1,22,30,31,16],.p 1 [.d [26,268,246,225],.d [25,2,223,236],.d [2,25,8,166],.d [43,182,185,259],.d [182,259,212,235]]]]
private noncomputable def cert1part14 : Tree := .p 17 [.p 14 [.p 13 [.d [4,8,18,22],.d [5,11,15,26],.d [21,145,224,214],.d [12,18,230,176],.d [14,5,11,20],.d [18,8,4,22]],.p 15 [.d [16,20,5,26],.d [18,4,8,22],.d [5,9,162,265],.d [12,14,7,20],.d [16,13,22,4],.d [17,114,21,6]],.p 19 [.d [22,7,18,70],.d [0,4,243,252],.d [16,20,7,70]],.p 13 [.d [21,7,124,134],.d [6,10,260,251],.d [11,5,15,26],.d [12,21,230,18],.d [21,5,11,161]],.p 12 [.d [139,21,110,5],.d [110,21,220,193],.d [13,22,26,113]],.p 17 [.d [7,16,22,70],.d [12,7,16,20],.d [144,9,21,25],.d [7,16,20,70]]],.p 4 [.p 24 [.p 22 [.d [19,20,2],.p 2 [.d [26,3],.d [4,109],.d [223,232],.d [26,21],.d [22,0],.d [4,24],.d [3,9]],.d [19,14,23],.d [20,15,2],.d [17,24,177],.d [25,257,7]],.p 21 [.d [14,0,23],.d [20,7,48],.d [20,13,262],.d [19,14,173],.d [24,16,7],.d [23,58,41]],.p 5 [.d [2,16,25],.d [13,25,7],.d [24,260,4],.d [3,16,7],.d [25,16,34],.d [12,13,25]],.d [17,21,169,5],.d [169,21,84,244],.p 4 [.d [21,25,112],.d [2,25,11],.d [2,263,92],.d [2,23,6],.d [12,2,11]]],.p 26 [.p 2 [.d [24,6,158],.d [26,5,9],.d [7,21,3],.d [26,1,5],.d [21,169,5],.d [4,24,109],.d [5,21,114]],.p 1 [.d [20,5,9],.d [21,25,8],.d [20,5,9],.d [26,2,184],.d [4,0,21],.d [0,21,6]],.d [18,5,9,261],.d [19,24,1,7],.p 25 [.d [23,100,60],.d [24,0,9],.d [17,24,100],.d [261,1,85],.p 93 [.d [77,100],.d [5,112],.d [3,14],.d [1,100],.d [14,40]]],.d [4,25,21,223]],.p 11 [.d [16,26,112,3],.d [18,3,7,172],.d [232,21,25,223],.d [4,12,112,21],.d [13,3,26,243],.d [19,18,3,7]],.p 1 [.p 20 [.d [19,3,7],.d [18,21,3],.d [23,191,215],.d [190,193,44]],.p 23 [.d [15,3,21],.d [25,21,7],.d [20,15,3],.d [260,6,151],.d [18,25,26]],.p 23 [.d [15,26,263],.d [3,26,46],.d [20,15,26],.d [184,185,16],.d [18,261,196]],.d [20,3,49,136],.p 3 [.d [261,50,213],.d [23,188,10],.d [261,0,254],.d [2,23,42],.d [25,2,11]],.d [26,3,21,9]],.p 24 [.p 22 [.d [19,20,7],.d [3,23,7],.d [19,14,25],.d [20,15,26],.d [17,24,171],.d [2,61,186]],.p 2 [.d [21,82,211],.d [3,26,71],.d [194,211,42],.d [3,26,21],.d [5,26,21]],.d [2,25,235,243],.d [17,260,21,7],.d [169,263,7,136]],.p 5 [.p 24 [.d [260,42,194],.d [23,6,0],.d [17,260,21],.d [19,59,188]],.d [25,21,232,228],.p 13 [.d [14,25,8],.d [73,21,25],.d [18,20,8],.d [5,74,21],.d [73,6,21],.d [15,21,25]],.p 3 [.d [25,260,251],.d [42,8,265],.d [260,2,190],.d [73,261,222]],.d [25,21,97,105],.d [74,6,117,269]],.d [12,11,21,25,99]],.p 12 [.p 20 [.d [11,22,5,26],.p 11 [.d [4,232,242],.d [9,18,5],.d [13,1,7],.d [18,3,7],.d [123,14,1],.d [19,10,16]],.p 11 [.d [4,125,118],.d [9,13,26],.d [18,215,191],.d [13,3,7],.d [10,14,26],.d [19,18,13]],.d [15,21,11,5],.d [21,11,25,7]],.p 20 [.d [19,9,13,269],.d [13,97,268,200],.p 4 [.d [9,23,259],.p 1 [.d [25,97],.d [26,227],.d [20,0],.d [21,97],.d [4,174],.d [9,26]],.d [9,26,3],.d [1,23,97],.d [5,9,77],.p 9 [.d [97,126],.d [11,211],.d [1,190],.d [97,6],.d [17,126]]],.d [127,22,9,26],.d [13,0,4,118]],.d [15,5,9,26,173]],.p 20 [.p 19 [.d [22,14,18,4],.p 161 [.d [15,21,25],.d [124,21,25],.d [20,13,4],.d [21,224,214],.d [17,15,21]],.d [11,21,25,7]],.p 22 [.p 21 [.d [14,18,1],.d [20,13,264],.d [19,22,14],.d [24,16,46],.d [249,5,185]],.d [24,18,1,7],.d [19,21,25,4],.d [20,15,170,196],.d [24,3,18,7]],.p 22 [.d [168,25,4,131],.d [24,13,3,7],.d [19,21,25,4],.d [20,15,24,45],.d [175,13,204,206]],.p 15 [.d [264,7,235,165],.d [18,21,4,8],.d [12,18,14,24],.d [145,7,176,268],.d [17,139,10,23]],.p 22 [.p 18 [.d [15,23,0],.d [13,0,4],.d [23,182,7],.d [17,15,0],.d [19,149,1]],.d [21,18,0,4],.d [19,14,1,5],.d [21,18,3,7]]],.p 14 [.p 20 [.d [19,261,9,13],.d [21,9,5,162],.p 21 [.d [22,24,9],.d [19,14,22],.d [16,24,98],.p 1 [.d [262,9],.d [0,9],.d [191,53],.d [20,173],.d [44,174],.d [192,76]]],.d [22,144,9,5],.d [155,0,4,115]],.p 16 [.d [144,5,26,173],.d [9,155,5,185],.d [155,261,24,6],.d [144,249,269,213],.d [19,234,187,65]],.p 19 [.d [9,5,248,265],.d [20,151,7,70],.d [20,9,26,5]],.p 9 [.d [16,20,98,70],.p 13 [.d [242,20,98],.d [11,20,98],.p 6 [.d [25,98],.d [11,98],.d [25,214],.d [5,219],.d [9,1]],.d [126,230,155],.d [16,20,5]],.d [16,20,98,70],.d [16,6,20,117],.d [126,16,98,20]],.d [12,144,173,26,108]],.p 15 [.p 18 [.d [16,20,5,26],.p 10 [.d [13,224,23],.d [15,5,26],.d [9,13,23],.d [115,7,3],.d [12,16,26]],.d [20,150,10,4],.d [19,10,4,141]],.p 20 [.d [19,4,8,141],.p 23 [.d [22,25,4],.d [24,227,199],.d [15,20,22],.d [16,24,197],.d [18,25,242],.p 26 [.d [25,45],.d [7,3],.d [19,24],.d [176,1],.d [4,7]]],.p 18 [.d [10,201,265],.d [13,23,262],.d [19,16,4]],.d [15,22,263,226],.d [21,25,4,8]],.p 10 [.p 22 [.d [19,20,7],.d [24,7,66],.d [25,7,21],.d [19,14,23],.d [172,7,183]],.d [18,22,5,122],.d [9,22,5,26],.d [7,11,22,184],.d [12,240,169,184]],.d [12,14,20,215,209],.p 16 [.d [14,20,10,4],.d [20,7,242,257],.d [20,242,7,24],.d [18,19,7,260]]]]
private noncomputable def cert1part15 : Tree := .p 17 [.p 14 [.p 13 [.d [15,21,0,4],.d [5,11,15,21],.d [20,5,155,94],.d [12,21,0,117],.d [14,5,11,176],.p 5 [.d [21,8,4],.d [10,21,0],.d [21,80,99],.d [6,21,30],.p 21 [.d [20,262],.d [24,262],.d [19,14],.d [24,16],.d [28,187]]]],.p 15 [.d [16,0,6,177],.p 7 [.d [26,5,9],.d [26,223,114],.d [223,220,233],.d [0,6,57],.d [12,14,15]],.d [20,22,5,9],.p 12 [.d [14,7,246],.d [14,7,234],.d [14,7,120]],.d [16,13,0,4],.d [17,114,0,6]],.p 19 [.d [22,26,5,146],.d [16,22,7,70]],.p 13 [.d [137,0,70,119],.d [6,0,114,155],.d [20,11,5,252],.d [12,230,240,0],.p 5 [.d [6,16,178],.d [6,10,16],.d [6,16,178],.d [11,30,175],.d [16,86,60]]],.p 12 [.d [139,0,4,233],.p 110 [.d [11,82,1],.d [138,226,208],.d [11,1,82],.d [7,11,191]],.d [4,0,116,242]],.p 17 [.d [20,7,16,70],.d [12,15,0,72],.d [22,7,16,178],.d [16,10,0,4]]],.p 20 [.p 18 [.d [15,21,0,4],.d [11,21,5,49],.d [20,13,4,262],.p 21 [.d [13,264,7],.d [24,1,7],.d [19,14,266],.d [16,22,179],.d [22,191,224]],.d [17,15,21,0],.d [19,11,23,5]],.p 21 [.d [14,0,4,249],.d [4,25,131,226],.d [19,14,262,4],.d [22,13,7,159],.d [22,13,1,7]],.p 15 [.d [16,7,268,200],.d [18,34,4,233],.d [12,18,14,34],.d [145,251,4,233],.d [17,7,23,80]],.p 18 [.d [15,22,1,5],.d [13,22,1,7],.p 23 [.p 1 [.d [25,75],.d [0,75],.d [26,3],.d [21,3],.d [23,268],.d [26,3]],.d [22,1,5],.d [21,25,75],.d [22,26,5]],.d [15,17,1,5],.d [19,11,1,99]]],.p 12 [.p 11 [.p 4 [.d [22,26,5],.d [9,22,5],.d [1,22,5],.d [24,3,71],.d [26,5,22]],.p 9 [.d [4,16,22],.d [14,0,10],.d [6,16,22],.d [111,22,5],.d [17,14,97]],.d [18,261,222,189],.p 3 [.d [8,25,164],.d [22,224,1],.d [10,22,29],.p 8 [.d [13,224],.d [10,82],.d [0,197],.d [5,9],.d [232,5]],.d [4,22,0],.d [22,0,6]],.d [232,245,223,262],.d [19,18,246,5]],.p 4 [.d [9,13,22,26],.d [13,22,97,1],.p 9 [.d [126,0,89],.d [97,13,22],.d [11,97,1],.d [11,2,91],.d [17,126,97]],.d [9,13,23,0],.d [9,13,180,29],.d [9,26,13,22]],.p 14 [.d [13,4,172,37],.d [4,22,248,226],.d [19,9,15,21],.d [13,110,158,194],.d [17,16,4,0]]],.p 24 [.p 22 [.p 261 [.d [14,149,0],.d [24,16,3],.d [20,25,2],.d [256,5,204],.d [22,168,4]],.d [19,14,25,2],.d [20,4,243,116],.p 172 [.d [14,25,149],.d [24,246,3],.d [20,0,256],.d [192,268,92]]],.p 25 [.p 22 [.d [19,14,3],.d [20,15,26],.p 197 [.d [0,3],.d [172,45],.d [3,25],.d [2,6],.d [0,8]]],.p 24 [.d [261,7,242],.d [19,0,23],.d [4,85,218]],.p 263 [.d [15,155,0],.d [20,18,5],.d [24,21,209],.p 4 [.d [45,209],.d [235,0],.d [24,170],.d [187,3],.d [12,3]],.d [25,3,164]],.p 18 [.d [23,5,147],.d [0,10,125],.d [20,263,13],.d [17,15,0],.d [19,149,5]],.d [20,261,85,219],.p 26 [.d [174,2,6],.d [19,24,29],.d [0,172,93],.d [0,174,198]]],.p 4 [.p 2 [.d [0,9,171],.d [5,9,68],.d [26,21,9],.d [22,0,264],.d [24,4,5],.d [1,232,231]],.p 11 [.d [9,149,3],.d [18,117,6],.d [232,6,55],.d [12,4,9],.d [13,3,7],.d [19,18,246]],.d [45,256,7,267],.d [24,259,82,211],.p 26 [.d [263,1,194],.d [2,6,35],.d [25,194,18],.d [24,19,194],.d [2,1,177]],.p 12 [.d [5,9,55],.d [11,15,91]]],.p 21 [.d [14,25,4,34],.d [20,16,4,84],.d [20,263,13,7],.d [19,22,14,249],.d [180,246,191,224]],.p 19 [.d [22,21,76,84],.d [16,26,84,256]],.p 0 [.p 26 [.p 189 [.d [20,180],.d [2,5],.d [263,4],.d [0,5],.d [215,111],.d [2,7]],.d [263,242,248],.d [25,2,21],.d [25,4,7]],.p 2 [.d [4,25,8],.d [5,1,114],.d [26,21,203],.d [0,22,263],.d [188,9,10]],.d [172,202,256,7],.p 22 [.d [256,31,203],.d [19,261,25],.d [20,172,25]],.p 2 [.d [4,5,47],.d [25,232,228],.d [261,5,26],.d [5,7,68]]]],.p 14 [.p 22 [.d [9,13,170,37],.d [261,9,13,66],.d [19,14,197,235],.d [20,144,9,5],.d [172,3,9,13]],.p 16 [.d [144,155,261,4],.d [22,223,234,44],.p 21 [.d [20,24,6],.d [23,0,6],.d [20,155,24],.d [14,19,180],.d [22,24,1]],.d [144,261,13,4],.d [19,155,261,4]],.p 19 [.d [151,26,5,108],.d [155,9,172,5]],.p 22 [.d [21,9,0,134],.d [9,13,0,23],.d [20,137,9,5],.p 9 [.d [13,98,3],.d [2,13,76],.d [16,2,124],.d [16,6,117],.d [126,2,16]]],.p 12 [.d [22,11,82,247],.d [9,13,22,194]]],.p 15 [.p 16 [.d [14,10,169,4],.d [9,22,119,263],.d [21,10,0,4],.d [15,242,261,263],.d [19,18,261,99]],.p 18 [.d [10,169,237,215],.d [20,13,4,37],.p 22 [.d [21,25,4],.p 26 [.d [174,197],.d [25,4],.d [7,55],.d [161,24],.d [251,264],.d [7,3]],.d [161,14,25],.d [15,20,240],.d [23,25,2]],.d [19,16,5,108]],.p 20 [.d [18,7,172,80],.d [10,21,34,4],.p 18 [.d [240,23,11],.d [10,48,179],.d [19,10,16]]],.d [12,22,162,233,215],.p 16 [.d [14,18,8,4],.d [18,22,7,80],.d [150,22,7,184],.d [19,134,261,7]]]]
private noncomputable def cert1part16 : Tree := .p 20 [.p 14 [.p 13 [.d [18,22,4,8],.d [5,173,243,222],.d [20,16,4,37],.d [12,18,230,197],.d [14,18,5,124],.d [18,8,22,4]],.p 17 [.d [12,21,25,98],.d [22,18,223,201],.d [14,16,25,4],.d [21,10,25,4]],.p 21 [.d [20,230,163,82],.p 18 [.d [15,24,230],.d [13,24,9],.d [20,21,13],.d [23,230,82],.d [17,15,262],.d [19,16,262]],.d [20,13,262,4],.d [22,18,230,82],.d [22,18,1,5]],.p 13 [.d [21,7,11,25],.d [6,172,10,267],.d [20,11,5,264],.d [12,18,21,230],.d [18,21,5,124]],.d [12,15,21,25,73],.p 17 [.d [12,7,16,22],.d [7,155,172,70],.d [15,9,21,25]]],.p 17 [.p 15 [.d [18,151,1,5],.p 23 [.d [22,1,5],.d [24,171,8],.d [20,15,22],.d [21,181,243],.d [18,25,75],.p 3 [.d [195,45],.d [8,57],.d [4,8],.d [22,181],.d [25,63],.d [5,11]]],.d [20,22,7,80],.d [12,14,268,200],.d [7,16,268,200],.d [17,18,7,1]],.p 12 [.d [14,22,1,5],.d [22,13,97,1],.d [15,5,9,173]],.p 14 [.d [21,4,135,37],.p 9 [.d [2,6,23],.d [16,1,124],.d [4,8,25],.d [1,7,24],.d [12,1,11],.d [17,14,16]],.d [13,7,24,1],.d [12,15,24,1],.d [17,144,9,24]],.p 22 [.p 21 [.d [14,24,1],.d [20,155,24],.p 9 [.d [95,191],.d [14,237],.d [16,46],.d [56,6],.d [46,117],.d [12,237]],.d [16,24,98]],.p 25 [.d [24,9,33],.d [5,9,26],.d [155,26,5],.d [20,261,85],.d [1,16,7]],.d [20,144,9,5],.p 23 [.d [144,155,0],.d [24,152,3],.d [21,24,3],.d [155,25,151],.d [16,36,207]]],.d [14,22,18,1,5]],.p 17 [.p 18 [.d [152,263,132,202],.p 15 [.p 11 [.d [227,214],.d [16,4],.d [10,4],.d [12,232],.d [13,4],.d [19,18]],.d [20,22,232],.d [12,138,91],.d [13,232,152],.d [18,17,7]],.d [13,23,262,7],.d [17,13,75,100],.d [19,15,11,171]],.p 12 [.d [14,18,22,5],.d [126,18,22,4],.d [13,9,262,195]],.p 14 [.p 21 [.d [22,18,4],.d [249,5,265],.d [24,16,1]],.d [13,259,9,37],.p 18 [.d [15,178,6],.d [13,178,7],.d [264,11,7],.d [17,139,238],.d [19,149,25]],.d [12,15,259,37],.d [17,13,7,178]],.p 22 [.d [21,155,9,5],.d [25,237,74,226],.d [20,144,175,9],.d [155,34,4,115]],.p 14 [.d [21,15,266,226],.d [22,9,146,5],.d [22,146,11,5],.d [12,261,72,196]]],.p 21 [.p 13 [.p 17 [.d [14,22,4],.d [12,16,6],.d [22,15,178],.d [14,239,164],.d [18,91,115]],.d [17,5,11,23],.p 12 [.d [240,249,4],.d [17,11,23],.d [14,10,4]],.d [14,5,11,23],.d [17,23,191,78]],.p 22 [.p 23 [.d [15,155,268],.d [22,4,160],.p 265 [.d [175,45],.d [195,208],.d [19,161],.d [23,268],.d [4,84]],.d [21,16,179],.d [18,24,7],.d [24,45,7]],.d [14,175,2,127],.d [14,175,57,164],.d [17,23,34,230]],.p 14 [.d [22,16,4,196],.d [17,138,195,207],.d [13,17,7,181],.d [12,138,195,209],.d [109,144,181,224]],.p 14 [.p 22 [.d [7,268,200],.d [17,23,57],.d [164,5,204]],.d [17,23,2,6],.d [13,17,23,2],.d [12,45,269,231],.d [15,109,26,82]]],.p 21 [.p 13 [.d [22,1,16,7],.d [18,22,1,5],.d [12,22,1,16],.d [14,5,11,1],.d [238,5,145,1]],.p 14 [.d [22,15,1,5],.d [17,230,181,220],.d [13,17,182,7],.d [12,15,182,57],.p 7 [.d [16,182,4],.d [15,241,0],.d [143,0,6],.d [143,53,196],.d [0,143,117]]],.p 22 [.d [16,24,46,7],.d [17,46,181,7],.d [14,23,35,40],.d [17,24,46,7]],.p 22 [.d [182,143,195,232],.d [14,23,35,40],.d [170,139,207,223],.d [17,25,230,236]]]]
private noncomputable def cert1part17 : Tree := .p 20 [.p 161 [.p 151 [.d [14,21,0,4],.d [124,0,23,109],.d [21,0,15,4],.p 13 [.d [0,23,6],.d [161,124,24],.d [161,20,8],.d [12,8,24],.d [124,244,5]],.d [14,0,23,221]],.p 124 [.d [13,24,3,7],.d [151,0,4,10],.d [3,13,24,7],.d [12,207,178,204],.d [4,14,0,10]],.p 20 [.d [13,24,1,7],.d [21,15,34,4],.d [21,240,267,219]],.p 174 [.p 22 [.d [252,15,267],.d [21,25,4],.d [20,15,177],.d [252,35,238],.p 24 [.d [23,25],.d [0,4],.d [23,25],.d [25,7]]],.p 26 [.d [25,45,7],.p 2 [.d [21,22],.d [4,47],.d [194,218],.d [26,21],.d [22,0],.d [24,77],.d [100,30]],.d [21,0,57],.d [0,73,90]],.d [21,0,4,133],.d [20,261,224,214],.p 24 [.d [21,22,193],.d [25,49,206],.d [25,22,49],.d [0,4,214]]],.p 17 [.d [14,22,26,10],.d [12,26,267,137],.d [15,26,173,5],.d [14,10,25,250]]],.p 17 [.p 14 [.d [22,151,26,5],.d [21,0,15,230],.d [21,124,0,15],.d [12,21,0,231],.d [17,21,7,267]],.p 12 [.d [124,24,1,7],.d [0,4,251,241],.d [14,15,0,4]],.p 22 [.p 24 [.p 0 [.d [24,1],.d [26,5],.d [25,2],.d [20,261],.d [22,180],.d [25,2]],.d [180,191,224],.d [21,0,76],.d [180,28,217]],.p 21 [.d [14,0,149],.d [20,161,3],.d [24,151,46],.p 0 [.d [24,25],.d [26,5],.d [1,5],.d [20,173],.p 173 [],.d [2,8]]],.d [20,15,26,5],.p 21 [.d [14,23,2],.d [20,34,161],.d [24,151,3],.d [23,7,40]]],.p 14 [.d [24,9,13,37],.p 21 [.d [22,151,26],.d [20,252,24],.p 179 [.d [24,180],.d [262,4],.d [7,46],.d [252,262],.d [7,46]],.d [24,151,6]],.d [21,9,0,134],.d [12,21,144,0]],.p 161 [.d [151,267,228,205],.d [15,21,124,0],.d [20,237,10,24],.d [15,21,25,4]]],.p 21 [.p 161 [.d [26,5,158,244],.d [13,17,0,4],.d [151,178,265,229],.d [150,26,139,267]],.p 161 [.d [151,22,26,5],.d [17,124,26,5],.d [13,252,23,0],.d [13,22,26,114]],.p 151 [.d [13,17,179,28],.d [161,0,230,246],.d [161,0,4,233],.d [150,14,235,0]],.d [24,161,1,7,120]],.p 17 [.p 14 [.d [21,13,34,4],.p 34 [.d [175,230,206],.d [178,230,265],.d [178,230,3],.d [22,267,230],.d [7,23,54]],.d [13,34,23,231],.d [12,15,34,73],.d [17,151,7,201]],.d [22,15,26,5,9],.p 15 [.d [161,34,151,268],.p 23 [.d [22,10,26],.d [24,233,220],.d [21,181,243],.d [161,34,75],.d [175,118,195]],.d [12,14,23,34],.d [246,34,131,4],.d [17,161,139,34]],.d [22,14,26,235,218],.p 22 [.d [21,161,34,4],.d [161,24,66,7],.d [161,24,3,7]]],.p 17 [.p 22 [.d [21,15,182,4],.d [14,24,1,127],.d [17,1,145,5],.d [24,14,1,127]],.p 12 [.d [124,1,24,7],.d [13,1,24,97],.d [14,15,1,5]],.p 22 [.p 21 [.d [14,24,1],.d [151,46,84],.d [24,191,224]],.p 25 [.d [24,35,208],.d [183,7,40],.d [161,1,85],.d [183,179,40]],.p 0 [.d [24,25,31],.p 1 [.d [25,265],.d [0,31],.d [2,222],.d [21,2],.d [183,191],.d [3,9]],.d [188,32,56],.d [188,8,56]]],.p 14 [.d [21,13,25,9],.p 151 [.d [252,144,178],.d [9,178,234],.d [21,23,56],.d [144,237,24]],.d [13,178,9,196],.d [12,144,178,46]],.p 161 [.d [151,25,10,4],.d [15,24,124,1],.d [15,23,266,191]]]]
private noncomputable def cert1part18 : Tree := .p 20 [.p 11 [.p 16 [.d [14,172,3,266],.d [144,267,191,224],.p 11 [.d [18,230,3],.d [114,193,262],.d [12,4,232],.d [13,14,3]],.p 21 [.d [20,24,3],.d [22,6,28],.d [20,18,24],.d [24,1,7]],.p 13 [.d [15,263,199],.d [11,18,246],.d [18,20,8],.d [12,8,263],.d [11,138,5]],.p 14 [.d [15,230,261],.d [17,196,199],.d [11,17,230],.d [12,15,6]]],.p 4 [.d [26,256,5,9],.p 1 [.d [20,2,8],.d [26,214,227],.d [207,223,165],.d [20,0,256],.d [26,21,8],.d [4,256,43],.d [6,192,211]],.d [256,9,5,264],.p 24 [.d [21,22,9],.p 0 [.d [26,5],.d [2,49],.d [20,2],.d [3,267],.d [2,215]],.d [16,256,2],.d [17,2,8]],.p 26 [.d [1,221,212],.d [0,6,57],.d [18,6,153],.d [1,2,263]],.d [11,12,25,99]],.p 18 [.d [4,15,133,25],.d [20,16,4,231],.d [16,26,118,267],.d [16,4,25,105]],.p 16 [.d [13,121,172,3],.p 18 [.d [20,13,3],.d [26,145,3],.d [17,174,8]],.d [21,256,8,209],.d [13,15,4,25],.d [14,8,4,158]],.p 12 [.d [16,114,193,262],.d [229,243,25,152],.d [139,235,211,196]],.p 4 [.d [13,256,7,200],.p 9 [.d [243,13,1],.d [12,17,6],.d [14,8,2],.d [110,6,10],.d [17,6,2]],.d [256,13,7,66],.d [230,224,25,152],.d [14,193,59,203]]],.p 17 [.d [14,18,22,1,5],.p 12 [.d [18,1,5,246],.d [11,21,97,267],.d [14,15,5,1]],.p 22 [.d [18,246,1,5],.d [21,11,183,7],.d [20,24,15,11],.d [21,0,11,59]],.p 14 [.d [155,246,1,5],.d [21,11,5,49],.d [21,9,135,267],.d [12,21,144,49]],.d [15,21,11,5,49]],.p 21 [.p 14 [.d [22,11,146,5],.p 17 [.p 12 [.d [9,5],.d [13,4],.d [14,7]],.d [22,178,9],.d [14,16,4],.d [18,9,5]],.d [13,17,31,77],.d [139,145,230,201],.p 16 [.d [18,7,234],.d [31,77,84],.d [21,11,109],.d [13,15,9]]],.p 13 [.d [16,22,6,28],.d [18,22,5,94],.d [12,16,22,191],.d [133,22,6,28],.d [11,5,173,137]],.p 24 [.d [179,13,17,206],.d [0,13,17,23],.d [22,13,76,100],.d [17,263,13,56]],.p 16 [.d [13,17,23,2],.d [13,17,26,28],.d [149,11,26,5],.d [26,137,5,229]]],.p 18 [.p 17 [.p 15 [.d [14,118,4],.d [114,208,215],.d [14,8,4],.d [18,17,138]],.d [12,181,99,66],.p 24 [.d [22,21,268],.d [23,11,5],.d [34,236,214],.d [21,23,84],.d [263,2,11]],.d [22,16,240,4],.d [18,15,22,235]],.p 13 [.d [21,14,4,10],.d [16,22,4,10],.d [12,240,22,73],.d [133,132,5,177],.d [238,23,116,223]],.p 145 [.d [11,175,131,49],.d [155,267,11,26],.d [12,14,22,26],.d [144,13,267,7]],.p 23 [.d [175,16,10,4],.d [22,26,11,5],.p 21 [.d [16,22,75],.d [11,84,31],.d [22,26,11]],.d [16,22,45,10]]],.p 18 [.p 0 [.d [15,24,1,11],.d [15,23,5,11],.d [15,23,5,11],.d [22,1,30,31],.d [267,158,11,203]],.d [0,13,155,268,114],.p 23 [.d [22,11,26,5],.d [155,0,11,186],.d [21,155,0,11],.d [26,155,11,5]],.p 15 [.d [17,267,11,99],.d [243,0,268,229],.d [12,14,0,268],.d [13,114,0,268]]]]
private noncomputable def cert1part19 : Tree := .p 17 [.p 14 [.p 13 [.d [5,15,9,21],.d [20,24,230,220],.p 10 [.d [5,15,9],.d [7,18,22],.d [7,232,24],.d [232,3,230],.d [12,13,5],.d [17,111,262]],.d [12,5,20,108],.d [14,10,20,24],.d [20,230,24,96]],.p 7 [.d [16,20,2,6],.p 16 [.d [15,6,24],.d [9,20,24],.d [8,261,179],.d [15,13,24],.d [14,17,9],.d [19,8,231]],.d [4,10,16,20],.d [15,0,6,117],.d [99,223,51,266],.d [12,14,20,24]],.d [19,230,144,224,262],.p 13 [.d [230,20,24,224],.d [6,20,24,101],.d [6,21,10,252],.d [12,5,20,133],.d [230,20,24,96]],.d [12,7,138,158,178],.p 17 [.p 15 [.d [16,22,10],.d [7,18,22],.d [20,241,114],.d [16,13,22],.p 17 [.z]],.p 144 [.d [16,20,117],.d [7,20,80],.d [173,194,218],.d [16,13,25]],.p 20 [.d [151,257,266],.d [22,161,1],.d [13,21,226],.d [15,259,242],.d [22,161,259]]]],.p 9 [.p 4 [.p 1 [.d [20,2,16],.d [23,2,6],.d [23,0,10],.d [20,26,10],.d [25,21,10],.d [4,25,10],.d [23,2,6]],.d [24,1,224,241],.p 3 [.d [22,10,16],.d [1,24,10],.d [23,197,216],.d [22,10,16],.d [2,23,6],.d [2,11,23]],.d [1,5,161,246],.d [24,1,7,18],.d [12,9,24,18]],.p 14 [.d [7,261,161,70],.d [19,7,25,122],.p 13 [.d [6,16,10],.d [7,16,25],.d [20,11,7],.d [12,230,5],.d [10,155,181]],.d [12,15,6,24],.d [17,9,145,42]],.p 11 [.p 4 [.d [6,10,23],.d [1,24,10],.d [2,6,18],.d [7,24,3],.d [12,9,11]],.p 13 [.d [14,8,24],.d [88,200,195],.d [20,18,8],.d [12,230,5],.d [11,14,6],.d [15,262,192]],.p 3 [.p 18 [.d [15,235],.d [19,23],.d [20,13],.d [25,158],.d [17,10],.d [11,19]],.d [8,18,24],.d [10,25,54],.d [2,25,164],.d [4,1,18],.d [5,18,219]],.d [12,9,4,18],.d [14,6,10,24],.d [19,10,16,25]],.p 1 [.d [20,6,16,10],.p 8 [.d [1,16,10],.d [6,16,10],.d [7,127,24],.d [7,5,16],.d [11,192,265],.d [15,13,24]],.d [6,16,0,10],.d [20,6,16,10],.d [6,2,246,161],.d [4,25,16,10]],.p 7 [.p 16 [.d [230,0,18],.d [15,259,207],.d [168,242,195],.d [15,13,24],.d [9,17,109],.d [19,108,25]],.d [2,15,25,104],.d [2,6,16,49],.d [8,2,243,25],.d [12,14,15,2]],.d [12,4,25,243,251],.p 17 [.p 14 [.d [16,117,22],.d [19,117,266],.d [11,22,70],.d [12,7,125]],.p 14 [.d [16,226,25],.d [19,15,25],.d [11,137,226],.d [12,7,125]]]],.p 20 [.p 19 [.d [18,261,222,189],.d [22,14,10,263],.d [10,178,244,37],.p 18 [.d [15,0,11],.d [0,13,9],.d [20,11,131],.d [11,26,267],.d [17,15,11]]],.p 22 [.p 24 [.d [4,25,10],.d [0,23,9],.d [21,25,9],.d [19,0,23],.d [4,5,16]],.p 21 [.d [14,1,10],.d [19,1,10],.d [20,13,262],.d [19,22,14],.d [24,46,10],.d [249,269,235]],.d [19,14,25,10],.d [20,15,9,196],.d [21,25,232,223]],.p 22 [.d [13,175,9,36],.d [21,268,231,210],.d [19,14,25,10],.d [20,21,15,34],.d [21,175,237,231]],.p 15 [.d [18,263,233,223],.d [23,251,227,217],.d [12,246,7,175],.p 13 [.d [246,14,116],.d [233,23,91],.d [145,8,265],.d [12,234,5],.d [14,116,23]],.d [17,175,244,229]],.p 22 [.p 21 [.d [13,24,1],.d [19,1,10],.d [19,22,14],.d [23,0,230],.d [24,246,232]],.d [25,251,10,36],.d [19,14,1,10],.p 1 [.d [25,2,246],.d [0,246,232],.d [4,251,10],.d [21,3,171],.d [2,23,208],.d [2,251,6]]]],.p 14 [.p 16 [.p 144 [.d [20,7,24],.d [22,235,218],.d [12,14,20],.d [16,20,116]],.d [9,20,24,119],.p 20 [.d [19,13,23],.d [168,117,190],.d [21,23,117],.d [144,22,133],.d [23,13,0]],.d [239,250,263,94],.p 19 [.d [261,11,24],.d [155,76,195],.d [14,155,22],.d [20,11,26]]],.p 9 [.d [20,24,117,6],.d [16,20,7,70],.d [223,1,24,232],.p 20 [.d [19,2,6],.d [2,6,23],.d [13,176,189],.d [22,144,259],.d [6,192,183]],.d [12,4,237,261]],.p 19 [.p 20 [.d [19,242,232],.d [21,117,267],.d [21,237,266],.d [144,178,242],.d [22,155,178]],.p 21 [.d [20,24,117],.d [22,194,218],.d [20,155,24],.d [16,117,0],.d [24,1,117]],.d [22,117,263,202],.d [16,22,221,227]],.p 13 [.d [20,24,108,212],.d [6,20,24,134],.d [155,6,117,24],.d [126,20,230,5],.d [16,20,117,6]],.p 12 [.d [9,144,261,266],.d [144,173,242,78]]],.p 15 [.p 20 [.d [19,263,142,223],.p 9 [.p 4 [.d [23,251],.d [24,11],.d [23,1],.d [259,193],.d [24,6],.d [12,9]],.d [14,1,24],.d [16,1,123],.d [251,6,260],.d [1,7,24],.d [12,1,11]],.d [18,251,263,233],.d [15,22,9,259],.p 23 [.d [22,9,259],.d [25,9,195],.d [16,25,195],.d [18,24,47],.d [25,73,206]]],.p 10 [.d [16,20,5,51],.d [20,7,11,24],.d [161,143,225,198],.d [18,7,3,24],.d [12,18,8,24]],.p 16 [.d [14,18,24,223],.d [18,22,8,184],.d [9,22,242,166],.d [15,127,137,150],.d [19,9,23,234]],.d [12,14,20,24,221],.p 20 [.d [19,142,235,218],.d [162,24,95,115],.p 251 [.d [22,215,191],.d [16,123,268],.d [19,9,34],.d [24,8,265]],.d [18,1,24,115]]]]
private noncomputable def cert1part20 : Tree := .p 20 [.p 17 [.p 14 [.d [13,9,22,26],.d [6,10,260,251],.d [19,9,15,25],.d [13,9,22,26],.d [12,7,21,25],.d [16,22,10,26]],.p 22 [.d [19,20,224,214],.p 2 [.p 0 [.d [24,25],.d [7,1],.d [19,24],.d [20,25],.d [22,2],.d [5,9]],.p 4 [.d [24,1],.d [26,11],.d [26,3],.d [24,2],.d [7,1],.d [12,26]],.d [5,9,26],.d [21,9,55],.d [22,0,9],.d [24,54,55],.p 7 [.d [9,26],.d [10,26],.d [4,199],.d [0,171],.d [12,14]]],.d [25,21,232,223],.d [19,14,10,197],.d [20,15,24,9],.p 172 [.d [14,24,3],.d [246,23,0],.d [20,24,3],.d [24,1,10]]],.p 14 [.p 13 [.d [117,262,204],.d [249,108,268],.d [155,20,117],.d [12,5,230],.d [14,117,25],.d [249,117,165]],.d [16,117,6,178],.d [19,261,117,266],.d [16,6,117,178],.d [12,144,21,25]],.p 15 [.p 16 [.d [14,25,235],.d [261,11,196],.d [9,170,185],.d [15,242,261],.d [18,19,261]],.d [18,7,261,80],.d [18,9,261,66],.d [12,14,18,184],.d [131,258,219,190]]],.p 19 [.p 14 [.d [172,13,9,37],.d [17,110,262,193],.p 7 [.d [18,2,6],.d [15,0,171],.d [0,4,10],.d [26,82,104],.d [0,9,171],.d [12,14,15]],.p 13 [.d [230,18,0],.d [230,201,194],.d [20,6,10],.d [12,18,5],.d [18,230,0]],.d [12,7,234,255],.d [17,241,0,122]],.p 161 [.d [144,174,230,224],.d [124,131,268,58],.d [20,13,24,9],.d [21,25,232,223],.d [139,232,186,223]],.p 0 [.d [5,11,22,26],.d [7,11,158,178],.d [26,11,35,56],.d [20,25,16,10],.d [16,188,202,10],.d [5,7,22,11]]],.p 18 [.p 15 [.d [17,1,118,181],.p 7 [.d [0,16,57],.d [14,26,8],.d [16,78,205],.d [0,223,171],.d [10,26,16],.d [12,15,14]],.d [20,22,10,16],.d [12,7,246,1],.p 116 [.d [5,9,26],.d [145,8,185],.d [7,13,1],.d [233,236,1],.d [12,119,5]],.d [17,18,244,1]],.p 11 [.d [13,3,9,26],.p 16 [.d [21,8,140],.d [21,242,260],.d [15,263,199],.d [17,13,9],.d [19,11,18]],.d [3,9,13,26],.d [12,232,202,263],.d [126,219,256,200],.d [19,18,16,1]],.p 20 [.d [13,22,45,114],.d [13,23,0,9]],.p 10 [.p 5 [.d [0,259,9],.d [13,25,2],.d [24,3,9],.p 2 [.d [21,183],.d [0,187],.d [202,221],.d [21,26],.d [262,0],.d [10,1]],.d [25,34,9],.d [12,13,10]],.d [15,263,227,199],.p 7 [.p 26 [.d [23,0],.d [0,6],.d [19,24],.d [2,25],.d [7,1]],.d [2,14,25],.p 26 [.d [23,2],.d [209,72],.d [19,59],.d [21,4]],.d [2,8,25],.d [12,15,2]],.p 11 [.d [4,8,25],.d [3,251,246],.d [12,232,3],.d [9,13,3],.d [18,118,19]],.d [12,13,25,72],.d [18,161,17,123]],.p 17 [.d [23,262,245,223],.d [15,173,26,112],.d [15,174,126,200]],.p 19 [.d [10,16,171,22],.d [10,23,152,0]]],.p 13 [.p 21 [.d [14,259,10,204],.d [19,22,226,235],.d [14,10,263,202],.d [16,139,41,52]],.p 5 [.d [259,0,6,10],.p 2 [.d [21,3,9],.d [0,217,230],.d [171,226,193],.d [21,259,1],.d [0,22,9],.d [5,259,54],.d [7,200,214]],.d [259,10,6,267],.p 25 [.d [10,22,174],.p 3 [.d [0,6],.d [1,234],.d [0,6],.d [4,63],.d [1,234]],.d [17,259,3],.d [18,3,9],.d [20,266,174]],.p 0 [.d [2,224,215],.d [3,7,203],.d [19,24,7],.d [20,25,7],.d [2,3,266]],.d [12,13,266,106]],.p 18 [.d [150,233,227,188],.p 23 [.d [22,9,193],.d [25,230,206],.d [20,15,11],.d [21,16,175],.d [175,235,49]],.d [10,249,26,158],.d [19,149,108,38]],.p 12 [.p 5 [.d [11,0,175],.d [10,69,54],.d [259,235,189],.d [11,262,203],.d [0,120,70]],.d [5,14,246,26]],.p 10 [.d [5,11,14,26],.d [104,238,241,269],.d [230,235,245,38],.d [104,14,193,209],.d [17,18,124,199]],.p 10 [.d [5,249,137,51],.p 16 [.d [18,144,97],.d [8,113,26],.d [21,23,7],.d [17,223,207],.d [18,19,11]],.d [7,127,191,211],.d [116,150,103,199],.d [17,18,8,269]]],.p 18 [.p 21 [.d [13,22,9,26],.d [259,150,233,265],.d [19,14,10,266],.d [158,179,111,66],.d [16,22,45,10]],.p 13 [.d [23,139,232,223],.d [21,15,5,11],.d [12,21,5,153],.d [21,132,6,153],.p 16 [.d [152,263,202],.d [11,176,102],.d [17,21,122],.d [18,19,8]]],.p 15 [.d [17,118,262,244],.p 21 [.d [13,22,7],.d [175,2,8],.d [19,14,262],.d [22,16,7],.d [22,26,230]],.d [12,7,21,175],.d [13,232,22,215],.d [18,17,161,123]],.p 17 [.d [15,23,238,221],.p 23 [.d [22,26,112],.d [175,176,4],.d [175,249,235],.d [175,176,4]],.p 22 [.d [23,250,140],.d [175,21,202],.d [161,23,250],.d [21,183,237]]],.d [19,23,127,226,217]],.p 18 [.p 15 [.d [17,21,0,232],.p 21 [.d [13,23,0],.d [22,16,268],.d [19,22,14],.d [24,46,7],.d [16,23,0]],.d [12,7,21,25],.d [13,23,251,33],.d [17,18,21,0]],.p 13 [.d [11,268,240,192],.d [21,0,234,70],.d [12,21,10,0],.d [126,168,190,219],.d [15,16,0,177]],.p 23 [.d [25,21,10,202],.d [21,0,4,10],.d [16,24,47,10],.d [21,4,0,10]],.p 17 [.p 21 [.d [13,22,1],.d [14,25,2],.d [161,182,230],.d [22,150,46],.d [22,14,268]],.d [15,22,26,112],.d [15,25,242,264]],.p 19 [.d [158,10,139,171],.d [21,10,25,202]]]]
private noncomputable def cert1part21 : Tree := .p 0 [.p 5 [.p 24 [.p 21 [.d [13,3,9],.d [20,3,9],.d [20,13,3],.d [19,14,175],.d [24,16,262],.d [262,9,193]],.p 2 [.d [0,4,175],.p 26 [.d [22,6],.d [1,18],.d [19,24],.d [2,21],.d [4,7]],.d [4,21,25],.d [0,4,109],.d [24,5,54],.d [4,10,22]],.d [21,256,209,244],.d [192,139,155,211],.d [19,0,263,9],.d [5,22,73,202]],.p 10 [.d [7,13,24,160],.d [18,22,223,201],.d [7,13,24,160],.d [13,3,9,24],.d [12,5,22,108],.d [13,17,255,89]],.p 2 [.d [4,10,21,25],.d [0,4,10,175],.p 10 [.d [7,22,1],.d [13,22,1],.d [2,7,25],.d [8,221,22],.d [5,12,13],.d [17,189,243]],.d [4,21,10,25],.d [0,4,55,262],.d [7,22,214,202]],.p 24 [.p 2 [.d [0,6,10],.d [4,10,21],.d [26,3,9],.d [0,21,54],.d [3,7,21]],.p 4 [.d [2,6,23],.d [9,22,26],.d [6,10,22],.d [3,72,263],.d [12,3,6]],.d [21,260,6,10],.d [17,263,60,93],.d [19,0,6,10]],.p 0 [.d [2,25,217,227],.d [7,202,263,158],.d [19,7,25,251],.d [20,24,86,225],.d [2,8,260,266]],.p 12 [.p 4 [.d [13,26,260],.d [24,9,13],.d [24,3,6],.d [3,24,13],.d [6,24,222]],.d [7,13,24,160]]],.p 7 [.p 14 [.d [13,246,267,205],.d [17,2,6,248],.d [19,21,6,10],.p 13 [.d [5,22,11],.d [18,195,208],.d [20,11,252],.d [12,5,230],.d [249,10,265]],.d [12,7,22,234],.d [17,9,262,195]],.p 9 [.p 4 [.d [24,15,1],.d [26,11,15],.d [26,3,15],.d [24,5,1],.d [7,6,260],.d [12,9,26]],.d [2,11,15,49],.p 1 [.d [20,2,6],.d [2,15,25],.d [0,6,15],.d [0,20,6],.d [6,21,15],.d [26,2,15]],.d [7,10,22,77],.d [12,2,8,243],.d [17,2,16,49]],.p 4 [.d [26,9,170,96],.d [22,49,96,88],.p 9 [.d [2,8,243],.d [6,190,10],.d [7,11,211],.d [4,12,58],.d [11,17,2]],.d [9,256,208,194],.d [24,72,224,42],.d [12,2,6,195]],.p 0 [.d [5,26,9,22],.d [19,5,9,261],.d [20,26,5,9],.p 26 [.d [24,223,224],.d [1,25,224],.d [25,8,162],.d [1,5,172]]],.p 26 [.p 4 [.d [9,2,23],.d [6,24,121],.d [190,29,170],.d [2,81,23],.d [97,9,24]],.p 6 [.d [4,25,231],.d [5,8,22],.d [5,190,205],.d [8,25,228],.d [98,11,25]],.p 25 [.d [45,238,248],.d [18,205,212],.d [17,24,118],.d [0,20,256],.d [5,174,22]],.d [19,0,189,244],.p 2 [.p 24 [.d [21,244],.d [17,263],.d [2,72]],.d [4,223,21],.d [5,27,224],.d [0,21,212],.d [24,4,5]]],.p 12 [.d [114,4,144,262],.d [5,9,15,26]]],.p 1 [.p 20 [.d [17,21,193,220],.d [13,9,260,194],.d [21,15,3,9],.d [0,21,25,9]],.p 26 [.d [24,6,10,153],.d [18,22,201,223],.d [19,0,24,6],.d [1,21,37,10],.d [7,41,263,158]],.p 2 [.p 21 [.d [24,13,3],.d [20,13,24],.d [19,262,4],.d [16,4,10],.d [1,2,26]],.p 5 [.d [4,13,22],.d [2,24,8],.d [3,203,225],.d [0,4,57],.d [12,8,262]],.d [1,21,26,10],.p 0 [.d [19,26,251],.d [1,20,10],.d [5,76,100]],.d [5,24,254,232],.d [4,262,8,253]],.p 0 [.d [19,20,26,9],.d [20,2,32,160],.d [20,5,7,256]],.p 26 [.d [21,201,223,68],.d [25,2,162,8],.d [0,19,24,9],.d [7,259,3,136]],.p 4 [.d [26,259,43,158],.d [42,256,68,215],.d [2,259,23,43],.d [26,42,195,10],.d [12,11,185,262]],.p 3 [.d [25,256,216,265],.p 2 [.d [21,191,212],.d [0,68,65],.d [4,254,169],.d [5,9,22]],.d [4,35,64,234],.p 0 [.d [19,2,26],.d [2,6,227]],.d [25,5,254,232],.d [6,80,254,261]]],.p 19 [.p 24 [.d [26,254,66,111],.d [14,10,202,263],.d [151,10,202,197],.d [17,21,204,207],.d [21,4,5,243]],.p 24 [.d [16,10,202,197],.d [22,4,16,10],.d [21,22,224,214],.d [17,11,204,100],.d [22,26,5,16]]],.p 20 [.p 17 [.p 1 [.d [20,14,10],.d [25,14,10],.d [202,14,191],.d [26,2,14],.d [77,185,14],.d [6,161,246]],.d [24,25,222,226],.d [14,169,1,117],.d [15,261,202,221]],.p 25 [.p 3 [.d [5,21,9],.d [202,10,21],.d [0,30,22],.d [1,23,10],.d [25,30,21],.d [219,235,257]],.d [22,174,6,10],.d [24,139,223,232],.d [26,202,18,22],.d [3,35,259,9]],.p 1 [.d [26,13,173,9],.d [25,21,4,10],.d [26,28,261,240],.d [21,25,4,10],.d [21,25,8,166]],.p 1 [.p 26 [.d [24,15,6],.d [25,18,9],.d [1,21,15],.d [23,41,7]],.d [202,144,191,164],.d [26,21,9,15],.d [4,144,182,226],.d [144,164,182,78]]],.p 2 [.p 24 [.d [22,4,168,10],.p 22 [.d [17,3,248],.d [25,16,10],.d [19,21,3],.d [20,256,151],.d [24,17,23]],.d [21,25,223,232],.d [22,30,4,168]],.p 1 [.d [20,180,198,225],.p 26 [.d [24,262,10],.d [202,23,248],.d [1,2,21],.d [25,222,226]],.d [2,26,172,251],.p 185 [.p 251 [.d [44,32],.d [20,21],.d [32,18],.d [44,254]],.d [3,169,254],.d [20,22,162],.d [21,24,244],.d [23,76,268]],.p 77 [.p 9 [.d [6,55],.d [251,55],.d [2,31],.d [12,77],.d [251,11]],.d [26,3,267],.d [2,24,267],.d [12,3,237]]],.p 30 [.p 32 [.d [10,6,144],.d [124,251,246],.d [1,204,13],.d [3,9,55],.d [222,93,149]],.d [2,24,222,267],.d [3,182,201,223],.p 12 [.d [4,218,241],.d [31,13,105]]],.p 1 [.d [20,26,3,9],.d [21,25,9,55],.d [26,21,44,268],.d [26,3,172,251]],.p 24 [.d [26,30,54,256],.d [30,4,21,47],.d [30,4,22,245]],.p 31 [.p 9 [.d [3,251,230],.d [1,32,204],.d [12,202,224],.d [17,251,3]],.p 10 [.d [3,13,162],.d [124,15,221],.d [12,30,223],.d [3,17,32]],.p 26 [.d [24,60,78],.d [4,204,262],.d [4,25,162]],.d [12,3,139,248]]],.p 5 [.p 2 [.d [24,3,7,251],.d [4,8,253,262],.d [26,3,21,9],.d [5,24,53,77],.p 3 [.d [269,10,183],.d [4,22,10],.d [1,4,22],.d [5,269,22],.d [22,73,235]]],.p 7 [.p 224 [.d [11,255,261],.d [7,26,13],.d [3,8,14],.d [12,11,60],.d [17,13,162]],.p 8 [.d [6,16,22],.d [1,226,22],.d [3,9,96],.d [9,6,22]],.d [26,224,223,22],.d [6,58,253,267],.d [12,6,247,181]],.p 2 [.p 7 [.d [8,4,14],.d [54,15,56],.d [8,26,56],.d [2,8,266],.d [12,8,14]],.d [24,1,7,158],.d [24,1,53,158],.d [24,8,77,158]],.p 3 [.p 7 [.d [8,14,256],.d [6,101,256],.d [8,26,64],.d [2,6,256],.d [82,81,6]],.d [25,4,8,254],.d [4,25,63,254],.d [25,7,11,181]],.p 12 [.d [97,202,13,22],.p 8 [.d [7,13,22],.d [11,144,262],.d [202,13,105],.d [3,10,95],.d [95,181,245]]]]]
private noncomputable def cert1part22 : Tree := .p 20 [.p 17 [.p 15 [.d [21,25,232,223],.d [18,7,172,80],.d [20,22,10,95],.d [12,14,18,268],.d [116,172,95,175],.p 17 [.p 22 [.d [230,206],.d [172,66],.d [172,3]],.d [14,25,235]]],.p 14 [.p 13 [.d [5,18,9],.d [11,84,266],.d [20,249,10],.d [12,18,5],.d [14,18,124],.d [249,10,178]],.d [172,7,18,70],.d [13,172,9,267],.d [12,7,172,18],.d [17,24,233,248]],.p 22 [.p 24 [.d [155,191,215],.d [155,5,31],.d [21,25,117],.d [19,0,263],.d [151,4,5]],.d [172,252,231,210],.d [20,144,196,257],.d [172,252,231,210]],.p 14 [.d [22,9,13,194],.d [22,146,224,214],.d [22,9,13,194],.d [12,22,7,178]]],.p 14 [.p 21 [.d [24,1,237,231],.d [20,18,189,222],.d [13,24,158,46],.d [13,22,26,9]],.p 17 [.d [22,178,230,248],.d [14,16,117,1],.p 18 [.d [15,242,1],.d [10,237,23],.d [20,21,13],.d [229,265,201],.d [19,16,259]]],.p 22 [.d [21,6,10,153],.p 7 [.d [0,171,10],.d [15,25,227],.d [26,224,211],.d [0,224,6],.d [9,197,193],.d [12,14,15]],.d [20,15,200,214],.d [17,23,7,40],.d [23,0,6,10]],.p 13 [.d [22,5,11,1],.d [6,18,22,101],.d [20,21,18,6],.d [12,5,22,1],.d [230,22,248,224]],.d [12,7,22,1,234],.p 17 [.d [246,264,225,198],.p 15 [.p 22 [.d [21,267],.d [23,165],.d [15,20],.d [33,207]],.d [7,16,22],.d [20,143,48],.d [22,13,1]]]],.p 18 [.p 13 [.d [21,15,9,266],.d [16,139,5,177],.d [18,124,131,263],.d [12,5,16,22],.d [133,10,6,22],.d [139,174,232,223]],.p 11 [.d [4,173,240,219],.p 16 [.d [21,13,266],.d [21,14,23],.d [13,144,262],.d [17,223,44],.d [19,18,11]],.p 10 [.d [5,9,22],.d [3,15,9],.d [3,7,230],.d [12,13,3],.d [18,17,3]],.d [12,4,232,254],.p 13 [.d [21,14,266],.d [8,22,88],.d [12,126,10],.d [122,8,232]],.d [19,18,16,22]],.p 13 [.d [21,10,175,202],.d [14,23,10,266],.d [12,5,23,230],.d [174,233,266,227],.d [14,10,23,266]],.p 17 [.p 13 [.d [21,14,266],.p 5 [.d [262,178],.d [10,6],.d [267,259],.d [262,218],.d [0,6],.d [12,13]],.d [12,5,108],.d [126,73,86],.d [15,249,108]],.d [15,25,235,226],.d [237,180,57,104]],.d [19,10,16,171,22]],.p 21 [.p 13 [.d [5,9,145,265],.p 18 [.p 11 [.d [4,86],.d [16,104],.d [8,233],.d [12,232],.d [13,14],.d [19,18]],.d [15,175,11],.d [17,23,10],.d [19,15,23]],.d [12,5,240,249],.d [139,11,23,98],.p 10 [.d [5,230,23],.d [15,97,153],.d [7,23,80],.d [11,199,263],.d [15,238,8]]],.p 22 [.d [17,232,195,208],.d [14,175,127,2],.d [17,175,57,138],.d [14,23,34,10]],.p 14 [.d [17,262,230,236],.d [16,24,6,10],.d [15,11,195,209],.d [12,138,7,24],.p 17 [.d [22,144,66],.d [18,36,76]]],.p 14 [.d [17,45,181,232],.d [23,243,2,90],.d [13,243,23,2],.d [12,7,23,234],.d [17,16,45,269]]],.p 21 [.p 13 [.d [22,1,5,16],.d [18,22,1,124],.d [12,5,22,1],.d [14,10,33,268],.d [15,33,9,186]],.p 14 [.d [17,0,145,230],.p 182 [.p 1 [.d [182,7],.d [0,6],.d [9,5],.d [21,178],.d [177,2],.d [9,5]],.d [0,170,10],.d [18,0,6],.d [22,1,7],.d [0,170,10]],.d [13,1,24,123],.d [12,15,182,229],.d [17,16,182,193]],.p 22 [.d [17,23,0,230],.d [14,24,46,10],.d [17,23,35,40],.d [14,24,249,46]],.p 22 [.d [17,182,195,230],.d [14,23,269,10],.d [17,24,246,232],.d [14,25,10,204]]]]
private noncomputable def cert1part23 : Tree := .p 20 [.p 17 [.p 14 [.d [21,0,15,230],.d [22,161,7,70],.d [13,22,9,26],.d [12,7,22,161],.d [17,151,31,93]],.p 22 [.d [24,10,196,251],.p 25 [.d [24,161,3],.d [0,161,6],.d [35,200,214],.d [20,26,68],.d [0,161,6]],.d [20,15,26,9],.d [161,197,9,193]],.p 14 [.d [172,237,267,231],.d [151,0,117,6],.d [151,0,6,117],.d [12,144,24,226]],.p 15 [.d [161,151,0,228],.p 10 [.d [24,7,3],.d [161,24,124],.d [2,25,8],.d [124,7,24],.d [12,240,24]],.d [20,22,9,26],.d [12,14,24,221],.d [251,0,134,236]]],.p 21 [.p 14 [.d [17,0,13,23],.d [151,0,6,10],.d [151,0,6,10],.d [12,244,7,178],.d [17,13,0,23]],.p 22 [.d [14,0,10,23],.p 0 [.d [24,230,3],.d [25,230,206],.d [25,2,8],.d [20,261,202],.d [22,254,267],.d [25,2,8]],.d [20,15,26,230],.d [17,24,1,232],.p 23 [.d [15,252,3],.d [24,3,230],.d [21,24,151],.d [161,25,230],.d [179,230,206]]],.p 20 [.d [22,161,45,234],.d [13,24,9,196]],.p 151 [.d [161,0,144,230],.p 124 [.d [179,227,233],.d [161,13,0],.p 179 [.d [24,23],.d [263,195],.d [46,7],.d [161,23],.d [4,0]],.d [12,4,237],.d [13,14,179]],.d [13,15,179,9],.d [17,265,118,201]],.p 24 [.p 26 [.d [1,262,10],.p 4 [.d [1,2],.d [124,7],.d [1,23],.d [24,2],.d [26,185],.d [12,124]],.d [161,186,34],.d [0,6,10]],.p 23 [.d [151,161,263],.d [22,5,9],.d [20,22,45],.d [161,26,5],.d [175,4,118]],.d [17,0,175,111],.p 263 [.d [151,161,0],.d [26,1,5],.d [1,214,224],.d [23,4,189]]]],.p 21 [.p 161 [.d [14,0,23,10],.d [13,178,9,265],.d [151,139,0,118],.d [150,178,132,207]],.p 161 [.d [151,22,26,10],.d [254,26,111,66],.d [13,23,0,9],.d [17,13,202,100]],.p 151 [.d [13,179,246,28],.d [263,226,75,131],.d [161,144,0,111],.d [17,13,23,0]],.p 24 [.d [161,45,269,234],.d [161,45,188,234],.d [17,263,0,13],.p 161 [.d [151,263,0],.d [4,218,85],.d [23,26,13],.d [17,139,0]]]],.p 22 [.p 17 [.d [22,14,26,10],.d [178,117,196,244],.d [161,14,24,223]],.d [21,34,145,268,9],.p 15 [.d [161,251,24,3],.p 24 [.d [23,34,9],.d [26,5,9],.d [21,23,34],.d [22,17,246],.d [175,34,4]],.d [12,14,24,3],.d [251,13,24,3],.d [17,161,34,110]],.p 17 [.d [14,175,251,117],.d [161,9,197,193]],.p 24 [.p 15 [.d [23,251,10],.d [4,100,32],.d [12,14,2],.d [251,13,3],.d [17,161,139]],.d [34,175,15,9],.d [21,15,3,9],.d [23,5,246,41]]],.p 1 [.p 268 [.d [161,144,185,230],.d [21,22,6,10],.d [1,265,24,207],.p 4 [.d [23,178,39],.d [1,193,83],.p 2 [.d [26,0],.d [214,227],.d [1,21],.d [0,22],.d [3,7]],.d [26,72,5],.d [12,59,124]],.p 24 [.d [23,4,5],.d [196,214,40],.d [21,23,5],.d [17,5,246]]],.p 0 [.p 26 [.d [24,3,9],.d [0,9,193],.d [25,161,8],.d [1,21,5],.d [41,31,84]],.p 25 [.d [22,23,7],.d [17,3,7],.d [26,161,202],.d [266,8,207]],.d [22,26,32,56],.d [182,178,204,10]],.p 25 [.p 22 [.d [17,23,191],.d [21,268,10],.d [17,25,57],.d [0,23,191]],.p 0 [.d [202,31,84],.d [22,26,3],.d [26,56,8]],.d [17,26,246,189],.d [161,202,191,153],.p 24 [.d [22,21,5],.d [23,5,219],.d [21,23,84],.d [26,3,218]]],.p 21 [.d [178,13,9,196],.d [22,268,226,222],.d [151,191,164,53]],.p 26 [.p 268 [.d [23,251,166],.d [21,251,22],.d [4,24,2],.d [44,193,83]],.d [0,4,23,10],.d [77,161,192,241],.d [23,178,196,44]],.p 26 [.d [4,164,8,182],.d [178,93,223,232],.d [23,178,93,145],.d [4,25,223,233]]]]
private noncomputable def cert1part24 : Tree := .p 20 [.p 17 [.p 14 [.d [21,11,15,25],.d [16,22,7,70],.d [13,9,181,194],.d [12,138,7,22],.d [17,11,241,269]],.p 22 [.p 21 [.d [139,207,223],.d [20,16,2],.d [20,18,230],.d [24,11,265],.d [16,26,10]],.d [24,10,37,152],.d [20,24,15,11],.d [24,37,10,152]],.p 14 [.d [16,117,178,37],.p 9 [.d [4,25,117],.d [16,7,25],.d [11,223,1],.d [108,2,25],.d [12,237,4]],.p 13 [.d [25,233,103],.d [155,11,256],.d [155,20,6],.d [126,119,5],.d [16,117,6]],.d [12,144,25,108]],.p 18 [.p 9 [.d [11,25,2],.d [14,237,25],.d [16,25,105],.d [11,203,85],.d [108,7,25],.d [12,237,4]],.d [15,25,224,230],.d [20,237,119,264],.d [15,11,26,267]]],.p 18 [.p 21 [.d [16,139,1,118],.d [24,158,11,1],.d [20,18,9,263],.d [16,24,46,118],.d [26,246,235,28]],.p 16 [.d [138,257,202,221],.d [11,21,267,102],.p 13 [.d [8,268,58],.d [18,20,21],.d [12,5,1],.d [11,14,24],.d [16,138,8]],.d [21,246,111,256],.d [17,21,135,190]],.p 20 [.d [11,144,45,181],.d [0,11,23,240]],.p 21 [.d [139,232,186,223],.d [16,22,26,118],.d [23,262,111,119],.d [16,118,196,92]],.p 17 [.d [21,11,131,49],.d [15,21,267,11],.d [14,152,267,235]]],.p 21 [.p 14 [.d [17,11,262,195],.p 7 [.d [0,26,11],.d [145,106,113],.d [26,10,76],.d [0,224,6],.p 9 [.d [4,204],.d [16,2],.d [8,56],.d [97,4],.d [98,17]],.d [12,14,15]],.p 13 [.p 230 [.d [1,5],.d [11,16],.d [6,226],.d [226,32],.d [9,13]],.d [18,6,101],.d [12,5,108],.d [16,145,6]],.p 12 [.d [15,201,76],.d [13,110,206]],.d [17,16,227,221]],.p 13 [.d [16,22,6,10],.d [18,22,191,215],.d [12,5,16,22],.d [133,10,22,6],.d [11,24,145,254]],.p 24 [.p 179 [.d [13,46,262],.d [0,13,4],.d [18,186,194],.d [97,73,91]],.d [0,13,23,9],.d [17,246,13,25],.d [263,13,202,53]],.p 16 [.d [18,246,111,269],.d [45,118,125,269],.d [234,26,243,28],.d [17,13,26,28]]],.p 18 [.p 22 [.p 17 [.d [22,15,178],.d [152,241,224],.d [18,14,235]],.d [21,267,232,223],.d [23,165,233,223],.d [17,24,11,196],.p 34 [.d [24,175,11],.d [265,232,93],.p 2 [.d [76,118],.d [3,204],.d [21,152],.d [24,183],.d [45,7]],.d [5,7,11]]],.p 13 [.d [21,15,9,266],.d [16,22,227,217],.d [12,16,5,22],.d [133,132,6,177],.p 22 [.d [14,127,249],.d [21,230,220],.d [230,175,193],.d [17,249,178],.d [23,34,230]]],.p 145 [.d [155,11,262,49],.d [11,158,7,263],.d [12,14,22,26],.d [13,22,232,26]],.p 17 [.d [15,267,11,204],.d [175,243,264,222],.d [22,237,119,263]]],.p 18 [.p 0 [.d [15,23,5,11],.d [15,23,11,2],.d [23,144,224,230],.d [1,144,181,11],.d [267,7,11,203]],.p 0 [.d [268,237,58,104],.d [25,237,2,104],.p 13 [.d [21,14,25],.d [16,5,229],.d [12,5,16],.d [133,139,193],.d [15,25,111]],.d [22,1,13,67],.d [1,5,7,16]],.p 23 [.d [22,16,26,118],.d [0,16,118,268],.d [21,181,119,220],.d [16,0,4,118]],.p 17 [.d [22,11,240,1],.d [15,22,11,178],.d [15,25,11,49]]]]
private noncomputable def cert1part25 : Tree := .p 9 [.p 4 [.p 17 [.d [14,20,3,24],.d [20,2,6,16],.d [19,2,6,23],.d [19,2,6,23],.d [9,19,23,222],.d [15,19,1,224]],.p 11 [.d [9,3,20,24],.d [3,13,17,26],.d [10,20,24,222],.d [3,13,17,26],.d [3,16,20,26]],.p 11 [.d [9,5,19,23],.d [1,5,124,246],.d [10,19,23,222],.d [124,214,23,104],.d [1,5,138,253]],.d [11,20,24,97,91]],.p 7 [.p 2 [.d [11,17,0,21],.d [224,14,20,24],.d [1,24,237,113],.d [3,14,20,24],.d [4,5,14,20],.d [9,7,24,20]],.p 10 [.d [2,11,15,49],.d [14,20,26,8],.d [7,9,2,232],.d [232,19,60,213],.d [12,97,11,117],.d [11,101,20,26]],.d [4,14,20,220,58],.p 26 [.d [0,6,17,21],.d [19,1,5,123],.d [19,8,25,141],.d [5,11,17,23],.d [19,1,2,123]],.d [9,224,19,23,52],.d [12,114,6,19,23]],.p 17 [.p 14 [.d [22,26,218,235],.p 15 [.d [20,8,24],.d [7,16,20],.d [16,22,26],.d [12,14,7],.d [125,23,154],.d [16,114,20]],.d [11,15,70,58],.d [12,125,7,19],.d [9,17,23,87]],.p 20 [.p 17 [.d [24,8,18],.d [9,14,25],.d [15,25,224]],.p 19 [.d [18,22,8],.d [14,26,8],.d [158,8,178],.d [11,16,22]],.p 1 [.d [25,8,21],.d [259,196,62],.d [20,0,248],.p 192 [.d [5,114],.d [2,16],.d [17,24],.d [0,85],.d [9,7]],.d [4,23,43],.d [9,70,26]],.d [168,190,240,219],.d [22,232,26,143],.p 1 [.d [23,0,6],.p 23 [.d [15,25],.d [22,26],.d [16,25],.d [18,67],.d [1,4]],.d [21,25,8],.d [4,25,43],.d [9,23,70]]],.p 19 [.p 16 [.d [14,24,8],.d [15,21,25],.p 8 [.d [1,60],.d [13,82],.d [15,97],.d [7,5],.d [9,1],.d [11,203],.d [16,15]],.d [15,13,24],.d [9,17,14],.d [19,11,23]],.d [20,24,8,171],.d [14,22,18,8],.p 151 [.d [14,21,0],.d [15,190,191],.d [21,181,242],.d [15,237,0],.d [9,14,17]],.d [24,26,120,65]],.p 19 [.p 20 [.d [19,25,8],.d [22,1,16],.d [22,13,194],.d [15,21,175],.d [22,1,18]],.p 16 [.d [14,261,8],.d [15,155,0],.d [24,261,8],.d [15,13,25],.d [17,9,14],.d [19,155,260]],.d [14,20,26,8],.d [22,178,242,220],.d [11,20,26,147]],.d [9,14,20,24,220],.p 15 [.d [20,24,113,222],.d [16,20,95,207],.d [16,10,22,26],.d [12,14,7,20],.d [20,114,169,203]]],.p 11 [.p 4 [.p 8 [.d [1,3,17],.d [6,17,120],.d [7,19,107],.d [7,5,17],.d [11,3,17],.d [120,15,24]],.d [1,5,112,151],.d [6,7,17,23]],.p 6 [.d [10,19,125,23],.d [1,5,112,151],.d [1,5,125,17],.d [4,90,7,17],.d [11,1,14,24]],.p 6 [.d [114,210,249,268],.d [1,10,125,19],.d [1,5,112,151],.d [4,7,124,149],.d [11,13,224,1]],.p 8 [.d [3,13,17,26],.d [6,14,20,24],.d [10,125,1,124],.d [104,7,1,124],.d [237,201,246,207]],.p 6 [.p 8 [.d [1,16,60],.d [6,13,17],.d [10,95,20],.d [7,213,106],.d [13,15,24]],.d [13,1,17,82],.d [8,20,217,207],.d [4,8,17,40]]],.p 7 [.p 11 [.d [4,112,86,151],.d [112,13,0,23],.d [124,102,198,246],.d [6,10,110,20],.d [114,111,193,262]],.p 2 [.d [8,20,26,113],.d [10,19,82,23],.d [1,11,112,151],.d [8,26,113,20],.d [4,5,112,251]],.p 4 [.d [114,19,23,52],.d [6,51,112,49],.d [6,10,19,23]],.p 8 [.d [224,1,227,24],.d [6,224,0,23],.d [81,62,246,251],.d [224,205,0,111]],.d [12,110,2,20,89]],.p 11 [.p 4 [.d [1,14,235,253],.d [70,2,16,20],.d [7,126,3,20]],.p 10 [.d [2,14,20,69],.d [7,126,20,218],.d [11,8,20,24],.d [12,97,232,19],.p 17 [.d [237,143,26],.d [126,127,26],.d [126,127,159],.d [126,127,200]]],.d [114,16,20,26,61],.p 6 [.d [13,41,243,194],.d [8,124,23,217],.d [13,3,81,93],.d [4,7,13,124]],.p 14 [.p 13 [.d [6,8,133],.d [16,259,207],.d [12,126,10],.d [8,232,21]],.p 17 [.d [16,140,266],.d [232,24,171],.d [232,242,173],.d [10,20,24]],.p 19 [.d [16,17,171],.p 20 [.d [17,118],.d [19,171],.d [21,190],.d [237,18],.d [232,243],.d [1,22]],.d [155,33,136],.d [155,0,136]],.d [12,114,125,23]]]]
private noncomputable def cert1part26 : Tree := .p 11 [.p 4 [.p 17 [.d [15,19,2,6],.d [20,2,6,16],.d [19,23,2,6],.d [19,23,2,6],.d [9,19,23,222],.d [15,19,2,6]],.p 1 [.p 23 [.d [3,15,19],.d [5,17,21],.d [20,3,15],.d [3,16,92],.d [3,24,18]],.p 20 [.d [3,24,18],.d [17,77,3],.d [17,77,3],.d [23,17,5],.d [1,17,5]],.p 20 [.d [70,19,68],.d [17,201,227],.d [17,70,0],.d [23,17,34],.d [1,17,5]],.p 3 [.d [23,70,0],.d [2,25,19],.d [2,5,17],.d [0,254,246],.d [5,11,17]],.d [20,77,214,206],.d [9,20,3,24]],.p 1 [.d [23,222,189,238],.d [6,2,256,144],.p 20 [.d [26,8,184],.d [17,26,8],.d [17,26,13],.d [23,17,34],.d [1,17,7]],.d [3,7,259,255],.d [20,3,7,136],.d [6,20,26,229]]],.p 9 [.p 6 [.d [7,126,256,200],.d [1,5,17,125],.d [5,1,237,245],.d [4,26,8,14],.d [20,126,217,207],.d [11,1,7,17]],.p 6 [.p 1 [.d [17,23,2],.d [8,20,26],.d [202,17,206],.d [25,251,243],.d [4,20,3]],.d [13,19,2,105],.d [82,20,16,64],.d [4,7,20,16],.d [11,14,20,2]],.p 7 [.d [10,20,26,111],.p 112 [.d [110,1,235],.d [15,1,24],.d [15,19,1],.d [15,19,1],.d [10,19,1]],.d [4,6,10,19],.d [224,20,111,52],.d [12,8,110,20]],.p 14 [.d [2,19,90,105],.d [17,2,227,151],.p 1 [.d [2,8,23],.d [6,20,2],.d [20,3,136],.d [8,21,25],.d [20,8,26],.d [4,20,3]],.d [11,6,2,20],.d [12,7,125,19]]],.p 10 [.p 3 [.d [5,1,18,22],.p 5 [.d [8,19,25],.d [0,6,17],.d [4,2,8],.d [3,218,25],.d [83,224,19],.d [12,8,0]],.d [2,17,234,213],.d [4,23,13,17],.d [212,202,235,257],.d [11,10,1,82]],.p 2 [.d [7,13,17,1],.p 8 [.d [3,13,17],.d [5,1,15],.d [5,7,1],.d [9,227,0],.d [11,10,3],.d [0,122,145]],.d [7,13,17,77],.d [206,13,17,60],.d [4,5,15,19],.d [9,10,19,125]],.p 9 [.p 6 [.d [13,17,26],.d [5,237,1],.d [5,3,125],.d [4,7,13],.d [9,8,19],.d [11,1,112]],.d [7,112,70,151],.d [7,126,1,18]],.p 11 [.d [2,8,124,246],.d [2,8,117,256]],.d [12,97,232,19,1],.p 127 [.d [17,230,2,256],.d [2,13,19,23],.d [2,13,23,19],.d [8,2,16,20]]],.p 10 [.p 5 [.d [124,40,225,246],.p 13 [.d [6,16,20],.d [6,17,21],.d [12,5,10],.d [11,126,20],.d [8,122,20]],.d [4,2,8,17],.d [3,6,159,259],.d [224,124,1,246],.d [12,10,13,19]],.p 3 [.d [224,232,19,1],.d [8,205,260,139],.d [224,232,1,19],.d [4,23,206,17],.d [1,5,232,19]],.p 9 [.d [3,20,121,78],.d [7,3,112,151],.d [7,3,126,20]],.d [12,97,232,3,19],.p 127 [.d [17,230,2,220],.d [2,8,19,23],.d [2,8,23,19],.d [13,236,60,194]]],.p 13 [.p 122 [.d [124,232,6,55],.p 6 [.p 20 [.d [17,26],.d [124,25],.d [1,24],.d [13,123],.d [23,232],.d [1,24]],.d [13,1,24],.d [9,139,201],.d [3,20,24],.d [4,224,20],.d [9,8,20]],.d [124,17,23,6],.d [13,124,232,1],.d [9,222,161,260]],.p 8 [.d [3,230,246,251],.d [10,14,202,263],.d [7,124,1,149],.d [9,5,124,246],.d [13,110,122,1]],.p 6 [.p 14 [.d [123,195,208],.d [6,17,21],.d [17,2,248],.d [12,125,114],.d [9,122,26]],.d [9,124,224,201],.d [14,5,123,1],.d [4,14,224,191],.d [9,8,179,165]],.d [12,10,6,20,249],.p 8 [.d [122,230,3,20],.d [10,122,6,20],.d [5,97,122,20],.d [9,124,55,246]]],.p 16 [.p 13 [.d [6,17,21,61],.p 14 [.d [232,202,208],.d [9,224,249],.d [19,149,201],.d [12,125,114],.d [9,16,201]],.d [12,10,20,210],.d [8,16,20,2]],.p 232 [.p 14 [.d [9,224,20],.d [19,23,2],.d [12,125,114],.d [9,16,252]],.d [10,82,155,1],.p 17 [.d [16,19,2],.d [18,2,135],.d [57,68,84],.d [16,9,22],.d [10,18,224]],.d [9,10,20,219],.d [13,16,2,162]],.p 19 [.p 20 [.d [18,246,1],.d [19,1,260],.d [256,171,154],.d [18,13,259],.d [21,153,233],.d [21,165,202]],.p 18 [.d [17,20,2],.d [13,20,24],.d [174,171,154],.d [17,10,45]],.d [14,18,170,1],.p 18 [.d [17,77,31],.d [13,21,0],.d [20,263,2],.d [17,20,10]]],.p 17 [.d [14,232,18,24],.p 23 [.d [76,135,56],.d [21,67,193],.d [20,232,246],.d [18,24,47],.d [4,3,163]],.p 18 [.d [19,23,2],.d [13,261,226],.d [174,200,196],.d [17,149,112]],.d [16,9,133,246],.d [143,24,224,1]],.p 13 [.d [149,88,202,206],.d [8,232,168,139],.d [12,8,18,126]],.p 9 [.d [6,155,258,71],.d [14,6,18,54],.d [14,10,258,263]]]]
private noncomputable def cert1part27 : Tree := .p 9 [.p 7 [.p 2 [.d [14,20,24,3],.d [224,14,20,77],.d [17,21,191,212],.p 26 [.p 21 [.d [13,17],.d [1,14],.d [13,17],.d [19,173],.d [14,20]],.d [1,19,88],.d [19,25,141],.d [0,237,246],.d [4,6,7]],.d [4,5,14,20],.d [9,7,3,19]],.p 10 [.d [2,14,20,8],.d [3,13,171,159],.d [7,9,2,232],.p 11 [.d [9,232,19],.d [232,6,124],.d [110,253,263]],.d [12,97,3,13],.d [126,18,60,43]],.p 4 [.p 6 [.d [14,185,68],.d [26,69,222],.d [26,69,14],.d [9,26,220],.d [1,11,17]],.d [2,6,20,121]],.p 0 [.d [78,205,237,246],.d [20,8,14,24],.d [5,19,1,142],.d [26,5,20,76],.d [19,1,5,142],.d [19,20,210,2]],.p 9 [.d [11,2,20,91],.d [6,224,227,190],.d [224,16,20,52]],.d [12,125,3,171,159]],.p 11 [.p 6 [.d [1,10,19,125],.d [20,16,213,205],.d [13,19,25,114],.d [4,7,13,17],.d [9,90,1,224],.p 11 [.p 14 [.d [13,124],.d [122,20],.d [17,21],.d [12,125],.d [9,95]],.d [8,14,20]]],.p 10 [.d [2,6,20,16],.d [224,232,19,70],.d [9,7,19,201],.d [12,97,232,19],.p 127 [.d [17,230,220],.d [6,19,23],.d [18,236,6],.d [8,20,260]]],.p 13 [.d [124,104,149,199],.d [6,14,256,34],.d [14,8,123,199],.d [12,10,235,20],.p 126 [.p 20 [.d [17,3],.d [32,66],.d [124,201],.d [127,124],.d [124,201]],.d [127,249,3],.d [9,122,222]]],.p 6 [.p 1 [.d [3,17,26],.p 20 [.d [207,195],.d [19,25],.d [13,17],.d [18,34],.d [1,18]],.d [3,8,17],.d [20,3,8],.d [4,20,43],.d [9,6,20]],.d [125,17,213,205],.p 5 [.d [8,17,193],.d [3,10,20],.d [4,201,24],.d [224,25,206],.d [12,10,13]],.d [4,87,26,17],.d [9,41,18,63]]],.p 1 [.p 8 [.p 1 [.d [6,17,23],.d [20,33,148],.d [26,17,206],.d [4,3,17]],.d [6,17,23,120],.d [7,3,17,21],.d [7,5,17,23],.p 11 [.d [104,17,23],.d [6,104,114],.d [10,106,248]],.d [120,3,15,124]],.p 6 [.d [5,17,26,125],.p 5 [.d [8,20,24],.d [3,20,26],.d [4,201,24],.d [7,175,159],.d [12,8,20]],.d [4,7,17,40],.d [11,14,20,26]],.p 20 [.p 19 [.d [17,111,0],.d [152,209,193],.d [20,197,242],.d [14,0,18],.d [178,207,204],.d [11,0,16]],.p 17 [.p 14 [.d [227,151],.d [19,22],.d [6,11],.d [12,125],.d [9,17]],.d [124,192,153],.p 24 [.d [22,168],.d [0,218],.d [25,16],.d [19,0],.d [4,25]],.d [9,14,223],.d [15,173,224]],.d [17,0,125,118],.p 17 [.d [14,23,34],.d [15,34,66],.d [19,175,15],.d [9,14,239],.d [19,23,107]],.d [1,202,246,158]],.p 8 [.d [6,0,17,120],.d [7,3,19,127],.d [7,5,124,149],.d [11,68,191,195],.d [120,3,15,124]],.p 20 [.d [8,25,2,19],.d [8,17,26,65],.d [8,17,26,65],.d [47,8,17,2]],.d [4,23,17,227,219]],.p 6 [.p 1 [.d [7,112,23,191],.d [7,19,25,232],.d [7,112,3,251],.d [20,7,40,136],.d [4,20,213,148]],.p 7 [.d [26,112,5,125],.d [2,13,19,105],.d [4,6,8,26],.d [224,227,27,144],.d [12,8,110,2]],.p 5 [.d [7,218,20,207],.d [3,7,112,151],.d [4,218,24,86],.d [2,8,25,19],.d [12,2,230,25]],.p 4 [.d [51,19,23,218],.d [5,112,50,151]],.d [11,7,230,20,59]],.p 6 [.p 1 [.d [26,237,3,246],.d [8,14,20,26],.d [14,202,192,64],.d [2,14,25,235],.d [4,20,126,100]],.p 8 [.d [1,14,5,253],.d [7,10,16,20],.d [7,227,3,250],.d [11,20,61,91],.d [237,213,144,205]],.p 5 [.p 14 [.d [13,24,190],.d [17,232,0],.d [159,175,33],.d [6,70,11],.d [12,82,125]],.d [2,10,14,25],.d [4,2,14,25],.d [7,218,25,126],.d [12,97,102,25]],.d [4,7,126,20,209],.p 11 [.p 10 [.d [5,51,16],.d [7,3,16],.d [11,8,20],.d [12,97,13],.d [3,17,240]],.p 8 [.d [1,10,125],.d [7,13,124],.d [7,10,237],.d [10,124,246]],.p 13 [.d [14,16,3],.p 3 [.d [25,21],.d [8,1],.d [226,205],.d [205,31],.d [4,1]],.d [12,126,10],.d [8,16,20]]]]]
private noncomputable def cert1part28 : Tree := .p 9 [.p 11 [.p 9 [.d [3,7,20,126],.d [1,110,224,239],.d [1,7,260,161]],.p 1 [.d [3,7,13,17],.d [20,3,7,126],.d [6,23,10,19],.d [3,7,13,17],.d [20,42,77,10],.d [9,20,3,103]],.p 10 [.d [3,224,14,20],.d [15,19,88,200],.d [9,2,19,23],.d [12,232,5,1],.d [97,127,1,19]],.p 3 [.d [13,124,224,1],.d [13,23,124,224],.d [10,1,124,125],.d [224,1,13,124],.d [6,23,124,206]],.p 3 [.d [6,126,18,71],.d [6,14,23,0],.d [10,1,16,82],.d [62,2,14,23],.d [224,1,14,118]]],.p 1 [.p 3 [.p 23 [.d [15,19,25],.d [20,8,260],.d [19,184,8],.d [16,22,26]],.p 1 [.d [6,17,77],.d [25,256,265],.d [26,17,206],.d [9,6,0]],.d [17,21,212,193],.d [17,212,21,30],.d [19,25,222,226],.p 11 [.d [13,159,171],.d [6,10,14],.d [224,232,21]]],.p 6 [.d [20,3,26,16],.d [5,20,26,16],.d [4,69,20,16],.d [9,1,23,19],.d [11,14,20,26]],.p 20 [.p 23 [.d [15,19,25],.d [16,123,0],.d [20,15,48],.d [184,265,242],.d [26,246,235]],.p 17 [.d [23,237,245],.d [124,263,153],.d [25,246,251],.d [9,14,23],.d [15,173,224]],.d [17,23,0,13],.p 17 [.d [14,190,191],.d [15,34,66],.d [19,175,15],.d [9,14,239],.d [19,235,142]],.d [1,164,144,182]],.p 3 [.p 0 [.d [20,256,8],.d [25,19,213],.d [7,19,54],.d [26,24,8],.d [3,19,159],.d [7,19,61]],.d [23,213,2,17],.d [23,2,212,17],.d [6,23,0,17],.d [11,23,0,17]],.p 20 [.d [23,43,2,19],.d [3,17,26,227],.d [174,17,43,2],.d [3,17,21,103]],.d [9,6,20,33,148]],.p 11 [.p 6 [.d [1,10,19,125],.d [19,23,226,208],.d [5,125,17,23],.d [4,69,26,125],.p 11 [.d [14,256,34],.d [3,14,20]]],.p 6 [.d [1,224,124,246],.d [10,125,19,23],.d [5,124,205,246],.d [4,69,26,17],.d [11,13,224,23]],.p 3 [.d [8,14,256,200],.d [13,23,17,0],.d [8,14,23,2],.d [8,2,14,23],.d [70,14,23,197]],.p 6 [.d [3,16,20,26],.d [13,17,23,82],.d [213,219,17,23],.d [4,3,7,16]]],.p 11 [.p 1 [.d [7,112,3,13],.d [6,20,2,148],.d [7,20,218,207],.d [3,7,112,13],.d [3,7,112,13]],.p 1 [.d [51,124,218,246],.d [6,20,2,148],.d [3,7,112,251],.d [8,23,39,112],.d [20,7,218,207]],.d [6,112,2,23,104],.p 10 [.d [213,111,42,156],.d [8,2,112,23],.d [12,213,230,3],.d [97,3,127,242]]],.p 11 [.p 1 [.p 10 [.d [2,14,69],.d [7,3,126],.d [11,8,21],.d [12,97,3],.d [3,17,13]],.d [6,10,20,16],.d [10,14,23,0],.d [10,14,23,0],.d [20,2,126,100]],.p 10 [.d [3,14,235,194],.d [7,232,1,19],.d [12,97,232,1],.d [8,126,18,40]],.p 6 [.d [3,13,26,243],.d [1,213,122,156],.d [1,13,81,124],.d [4,1,7,13]],.p 14 [.d [13,243,50,190],.d [17,232,50,190],.p 19 [.d [16,17,1],.d [3,20,26],.d [155,1,211],.d [155,1,158]],.d [12,114,125,1]]]]
private noncomputable def cert1part29 : Tree := .p 4 [cert1part25,cert1part26,cert1part27,cert1part28,.p 9 [.p 11 [.d [70,20,24,97,121],.d [70,20,24,97,121],.d [3,71,20,24,126],.p 13 [.d [14,224,20,24],.d [70,71,124,199],.d [5,17,21,94],.d [12,126,10,20],.d [5,122,20,55]],.d [70,14,224,20,24]],.p 2 [.p 5 [.d [24,190,219,257],.d [2,20,107,138],.p 70 [.d [1,207,13],.d [5,3,17],.d [9,1,63],.d [11,14,263]],.d [70,3,17,21],.d [71,190,235,257],.d [12,97,13,17]],.p 71 [.d [77,5,20,16],.p 24 [.p 77 [.d [19,123],.d [70,20],.d [23,194],.d [19,24],.d [2,1]],.d [5,0,17],.d [17,19,23],.d [170,25,235],.d [0,17,111]],.d [9,2,24,20],.d [12,114,14,24]],.p 3 [.d [23,224,19,211],.p 1 [.d [23,224,19],.d [70,77,20],.d [24,228,232],.d [2,77,20],.d [9,70,20]],.d [2,0,222,238],.d [5,20,114,16],.p 11 [.d [224,24,232],.d [70,14,24],.d [36,253,262]]],.p 77 [.d [1,5,244,257],.d [70,187,251,257],.d [1,5,19,123],.d [1,5,17,177]],.p 3 [.d [23,19,213,222],.d [1,5,22,16],.d [214,188,227,236],.d [11,5,22,269]],.d [9,71,232,30,187]],.p 11 [.p 70 [.d [77,213,17,234],.d [1,24,224,145],.d [1,13,17,207],.d [11,1,5,14]],.p 70 [.p 3 [.d [10,23,19],.d [1,8,17],.d [256,48,265],.d [10,45,82],.d [70,2,107]],.d [1,10,125,19],.d [1,217,19,232],.d [11,1,5,125]],.p 1 [.d [8,14,23,2],.d [70,14,20,77],.d [3,13,24,162],.d [8,14,39,25],.d [8,20,77,14]],.p 70 [.d [213,77,16,20],.d [1,13,17,207],.d [8,2,25,133]]],.p 11 [.p 71 [.d [2,112,13,202],.d [10,20,24,103],.p 8 [.d [1,227,3],.d [70,0,112],.d [11,10,50],.d [232,0,139]],.d [12,114,110,20]],.p 71 [.d [2,112,193,219],.d [10,50,244,266],.p 3 [.d [23,112,193],.d [8,1,104],.d [10,2,82],.d [2,112,56],.d [5,87,112]],.d [12,114,8,110]],.d [70,10,110,20,24],.p 10 [.d [3,71,111,20],.d [232,226,193,209],.d [12,230,118,24],.d [71,80,256,240]]],.p 11 [.p 2 [.d [14,20,211,224],.d [71,24,126,20],.d [3,14,24,20],.d [1,10,14,24],.d [3,14,24,20]],.p 10 [.d [8,14,20,24],.d [71,3,232,19],.d [12,97,3,232],.d [2,5,126,18]],.p 70 [.d [1,213,122,156],.d [8,2,235,156],.d [3,13,124,184]],.p 14 [.d [13,50,246,267],.d [17,213,50,248],.d [218,155,193,206],.d [12,71,125,24]]]],.p 9 [.p 11 [.p 9 [.p 6 [.d [14,256,200],.d [1,5,14],.d [1,5,91],.d [11,1,17]],.d [7,232,259,242],.p 8 [.d [1,3,19],.d [6,237,49],.d [7,10,19],.d [7,5,19],.d [11,3,235],.d [120,15,26]]],.p 224 [.d [7,13,19,54],.d [2,5,14,20],.d [7,5,26,17],.d [11,3,26,17],.p 26 [.d [99,245,254],.d [6,19,99],.d [18,160,136],.d [194,99,33],.d [2,1,19]]],.p 224 [.d [7,3,20,126],.d [2,5,14,20],.d [7,3,26,17],.d [3,26,99,139]],.p 6 [.d [1,13,194,260],.d [8,217,20,59],.d [3,13,217,124],.d [9,1,13,124]],.p 14 [.p 13 [.d [6,222,18],.d [17,190,265],.d [12,126,5],.d [8,16,20]],.p 16 [.p 23 [.d [1,260],.d [3,20],.d [232,243],.d [16,20],.d [260,20]],.d [17,19,232],.d [23,159,192],.d [13,87,260],.d [9,14,17]],.p 19 [.d [171,154,164],.d [17,260,248],.d [16,139,171],.d [16,139,193]],.d [12,125,7,139],.d [9,222,155,257]]],.p 6 [.p 1 [.d [7,238,251,260],.d [3,7,20,16],.p 7 [.d [26,39,222],.d [0,10,16],.d [17,193,83],.d [9,0,43],.d [12,0,8]],.d [2,43,19,25],.d [9,6,20,53]],.p 5 [.d [7,13,19,25],.d [2,20,107,138],.d [6,3,7,17],.p 8 [.d [3,1,83],.d [7,83,17],.d [6,9,1],.d [3,89,26],.d [0,232,139]],.d [12,224,126,263]],.d [82,26,20,16,64],.p 9 [.d [2,20,81,111],.d [1,7,126,59]],.d [11,14,26,20,63]],.p 11 [.p 1 [.d [7,23,13,17],.d [6,7,19,200],.d [3,7,20,136],.d [49,8,184,254],.d [20,2,8,160]],.p 1 [.d [3,7,17,21],.d [6,7,249,158],.d [7,238,251,260],.d [3,7,124,149],.d [3,20,7,136]],.d [6,224,14,20,211],.p 224 [.d [2,17,87,193],.d [2,78,16,20],.d [78,16,20,93],.d [7,26,16,20]]],.p 6 [.p 1 [.d [11,2,23,112],.d [11,2,112,151],.d [11,39,112,151],.d [26,89,226,144]],.p 11 [.d [78,112,50,151],.d [2,13,81,19],.d [6,8,110,2],.d [10,94,190,258]],.p 89 [.d [5,26,112,125],.d [5,50,112,151],.d [3,26,111,20]],.p 110 [.d [2,111,20,81],.d [13,2,19,105],.d [13,112,50,190],.d [12,7,112,233]]],.p 6 [.p 1 [.d [7,11,23,178],.d [7,11,45,160],.d [94,126,192,253],.d [2,11,20,91]],.d [7,89,126,20,59],.d [89,5,91,26,20],.p 7 [.d [2,125,193,243],.d [8,26,113,20],.d [5,8,26,20],.d [12,82,14,26]]]]]
private noncomputable def cert1part30 : Tree := .p 10 [.p 5 [.p 17 [.d [126,127,2,25],.d [20,2,6,16],.p 19 [.d [24,6,33],.d [20,24,3],.d [126,22,18],.d [161,2,6],.d [0,11,24]],.p 19 [.d [20,242,2],.d [102,193,208],.d [20,126,2],.d [20,24,3],.d [20,11,2]],.d [126,20,24,3],.d [10,19,25,54]],.p 4 [.d [13,17,0,23],.d [2,13,19,25],.d [113,193,237,203],.d [13,17,23,0],.d [3,13,97,17]],.p 13 [.d [2,6,20,16],.d [10,6,20,24],.d [2,6,239,256],.d [11,126,20,2],.d [6,20,2,16]],.d [13,97,19,25,105]],.p 97 [.p 127 [.d [126,2,20,8],.d [17,2,13,23],.d [17,2,13,23],.p 239 [.d [52,266,256],.d [16,52,202],.d [20,16,2],.d [20,126,24]],.d [10,20,24,228]],.p 9 [.d [2,126,20,8],.d [11,127,0,187],.d [127,19,25,104],.d [97,10,2,230],.d [8,216,20,58]],.p 4 [.d [127,19,214,200],.d [9,127,19,53],.d [11,127,179,197],.d [213,3,76,127],.d [5,2,127,19]],.p 5 [.d [6,20,101,24],.d [4,13,19,54],.d [6,127,19,60]],.d [10,9,19,51,25]],.p 11 [.p 4 [.d [17,0,6,23],.d [9,3,20,24],.d [213,17,23,30],.d [5,260,238,251],.d [97,3,24,20]],.p 9 [.d [4,8,19,25],.d [97,126,20,80],.p 6 [.d [20,16,26],.d [5,13,1],.d [5,1,17],.d [4,97,208],.d [11,13,1]],.d [10,97,211,19],.d [126,8,20,24]],.p 10 [.d [9,3,20,24],.d [127,19,104,25]],.p 13 [.d [6,17,0,21],.d [5,126,20,76],.d [6,17,21,0],.d [8,126,20,24]],.p 16 [.d [13,126,246,0],.p 127 [.d [126,18,0],.p 246 [.d [20,24],.d [16,18],.d [18,0],.p 12 []],.d [13,16,80],.d [10,107,20]],.p 19 [.d [18,0,136],.p 22 [.d [126,127],.d [21,154],.d [3,75],.d [19,126],.d [127,20],.d [17,170],.d [3,2]],.d [126,20,147],.d [20,76,93]],.p 246 [.d [18,193,203],.d [127,258,263],.d [20,24,209],.p 12 []],.d [13,127,80,76],.d [126,24,223,20]]],.p 97 [.p 9 [.d [2,13,19,25],.d [97,13,17,77],.d [11,20,102,24],.d [8,216,20,58],.p 126 [.p 19 [.d [16,17],.d [18,24],.d [0,21],.d [126,20],.d [0,21],.d [11,16]],.d [13,17,26],.d [237,22,26],.d [11,213,20]]],.p 2 [.d [0,17,216,21],.d [9,4,13,0],.d [126,20,24,220],.d [13,58,3,162],.d [5,4,126,20]],.p 9 [.d [17,31,213,120],.d [2,11,17,49],.d [2,8,19,25],.d [2,126,89,20]],.d [5,9,51,238,248]],.p 11 [.p 4 [.d [13,117,0,23],.d [9,2,13,19],.d [3,13,117,162],.d [5,2,117,256],.d [97,13,24,162]],.d [9,3,13,24,162],.p 3 [.d [8,126,20,24],.d [126,216,20,76],.d [8,2,117,256],.d [211,0,117,23],.d [5,219,117,256]],.p 13 [.d [104,126,24,134],.d [5,16,31,257],.d [104,133,245,262],.d [232,3,259,150]]],.p 127 [.p 17 [.p 13 [.p 18 [.d [127,235],.d [17,0],.d [19,25],.d [13,227],.d [20,26],.d [11,19]],.d [5,126,18],.d [126,249,0],.d [11,20,213],.d [127,126,8]],.p 13 [.d [16,262,193],.d [5,126,258],.d [18,20,126],.d [11,161,213],.d [127,126,8]],.p 238 [.d [149,173,194],.d [97,112,13],.d [13,261,66],.d [11,20,213]],.d [9,13,19,25]],.p 13 [.p 126 [.d [97,9,19],.p 20 [.d [17,18],.d [19,25],.d [21,0],.d [13,18],.d [127,240],.d [22,1]],.d [11,13,213],.d [9,17,21]],.d [5,235,162,94],.p 18 [.d [17,146,196],.d [235,25,34],.d [235,264,196],.d [11,21,25]],.d [11,126,20,24],.d [127,8,19,25]],.p 13 [.p 126 [.d [97,9,18],.d [18,236,0],.d [11,13,22],.d [9,17,21]],.d [5,18,22,222],.p 20 [.d [17,18,34],.p 21 [.d [18,124],.d [20,34],.d [22,189],.d [240,19],.d [235,149],.d [2,23]],.d [161,45,260],.d [161,1,260]],.d [11,126,23,0],.p 127 []],.p 8 [.p 3 [.d [18,22,122],.d [11,4,20],.d [22,18,122],.d [4,18,122],.d [5,18,122]],.d [5,13,19,68],.d [11,9,20,24],.d [5,97,16,20],.d [9,18,86,24]]]]
private noncomputable def cert1part31 : Tree := .p 13 [.p 126 [.p 127 [.p 19 [.d [17,2,23],.d [20,3,26],.d [0,21,134],.d [126,20,2],.d [0,21,134],.d [16,20,2]],.d [97,16,20,3],.p 16 [.d [17,23,2],.d [9,11,23],.d [258,3,266],.d [127,232,239],.d [239,126,23],.d [11,23,258]],.d [13,19,80,51],.d [10,17,21,211]],.p 9 [.d [17,97,1,260],.d [11,17,97,21],.d [17,97,1,260],.d [10,111,213,20],.d [126,97,20,3]],.p 17 [.p 19 [.d [21,3,134],.p 0 [.d [97,24],.d [2,227],.d [19,26],.d [20,24],.d [261,262],.d [5,97]],.d [20,26,3],.d [11,20,24]],.p 16 [.d [127,25,2],.d [9,11,22],.d [24,18,3],.d [127,13,25],.d [126,17,9],.d [19,11,25]],.p 20 [.d [19,22,235],.d [24,200,165],.d [13,21,25],.d [22,127,259],.d [259,0,235]],.d [126,9,237,22],.d [10,20,54,134]],.p 13 [.d [5,238,11,21],.d [10,6,19,173],.d [238,6,2,248],.d [11,127,21,213]],.p 9 [.p 4 [.d [19,201,212],.d [11,213,20],.p 19 [.d [17,16],.d [20,26],.d [21,0],.d [24,0],.d [11,228]],.d [5,2,19],.d [78,3,19]],.p 11 [.d [4,16,20],.d [13,10,19],.d [10,122,20],.d [3,155,135]],.d [213,19,54,92],.d [97,19,232,262]]],.p 5 [.p 4 [.d [19,23,216,225],.d [2,6,239,256],.d [24,20,113,222],.d [24,70,20,222],.d [3,24,97,20]],.p 2 [.p 24 [.d [16,262,188],.d [4,17,19],.d [16,186,66],.d [263,80,258],.d [17,21,30]],.d [19,25,208,218],.d [4,9,19,25],.d [222,238,189,260],.p 30 [.d [3,262,239],.d [1,19,142],.d [3,24,20],.d [1,19,60]],.d [9,10,19,25]],.p 97 [.p 3 [.d [6,17,23],.d [0,8,17],.d [4,227,17],.d [0,2,6],.d [4,33,34],.d [8,224,33]],.d [126,3,20,111],.d [10,6,260,247],.d [4,54,238,248],.d [10,6,0,239]]],.p 10 [.p 11 [.d [4,127,227,124],.d [9,127,3,19],.d [127,223,207,259],.d [13,126,193,200],.d [8,133,241,2]],.p 97 [.d [9,20,3,26],.p 126 [.d [127,6,19],.d [11,17,21],.d [13,238,3],.d [9,19,3]],.d [9,20,26,3],.d [5,9,0,238]],.p 8 [.p 3 [.d [117,0,23],.d [11,4,117],.d [22,118,1],.d [4,0,117],.d [5,6,117]],.d [11,9,20,205],.d [5,97,117,207],.d [9,246,124,205],.d [13,232,2,19]],.p 11 [.d [127,4,19,86],.d [8,235,2,241],.d [13,126,3,216],.p 127 [.d [126,3,18],.p 3 [.d [2,20],.d [8,2],.d [0,260],.d [4,20],.d [5,6]],.d [16,18,3],.d [13,8,2]]]],.p 17 [.p 126 [.d [9,127,19,3],.p 127 [.d [235,191,212],.d [10,227,252],.d [20,155,2],.d [13,237,120],.d [10,17,208]],.d [13,11,21,213],.d [9,17,21,3]],.p 235 [.p 127 [.d [10,227,21],.d [20,24,3],.d [13,237,120],.d [10,17,255]],.d [11,90,161,2],.p 18 [.d [17,20,3],.d [19,3,141],.d [67,77,92],.d [17,10,23],.d [11,19,227]],.d [10,11,21,222],.d [17,126,3,168]],.p 20 [.p 0 [.d [97,21,25],.d [227,2,25],.d [19,24,3],.d [20,191,193],.p 25 [.d [3,22],.d [261,6],.d [17,22],.d [161,261],.d [30,3]],.d [5,97,22]],.p 19 [.d [18,21,3],.d [21,126,25],.d [178,34,160],.d [18,11,56]],.d [19,127,175,2],.p 19 [.d [18,30,43],.d [126,22,1],.d [21,266,3],.d [18,21,0]]],.p 18 [.d [127,235,19,25],.p 24 [.d [85,141,66],.d [22,76,201],.d [21,235,249],.d [19,25,58],.d [5,4,169]],.p 19 [.d [20,24,3],.d [126,264,229],.d [178,207,204],.d [18,155,118]],.d [17,10,161,249],.d [149,25,227,2]],.p 126 [.d [155,224,191,211],.d [9,235,173,145],.d [13,9,19,235]],.p 10 [.d [97,161,261,80],.d [127,9,19,64],.d [127,11,261,266]]],.p 11 [.p 126 [.d [127,19,69,54],.d [6,17,2,244],.d [238,69,54,248],.d [9,235,262,156]],.p 126 [.d [230,20,133,3],.d [17,227,262,193],.d [230,238,21,3],.d [6,19,225,173]],.d [104,124,214,149,199],.p 126 [.d [133,3,20,78],.d [9,224,3,20],.d [6,133,20,61],.d [9,3,20,155]]],.p 20 [.p 18 [.d [8,19,25,2],.d [127,16,25,2],.d [127,16,26,3],.d [10,150,92,262],.d [11,127,25,225]],.p 17 [.d [126,249,103,2],.d [19,232,54,148],.d [127,249,259,0],.d [126,239,0,88],.d [10,161,256,54]],.p 17 [.d [126,249,103,2],.d [127,168,190,219],.d [19,127,25,2],.d [126,239,102,261],.d [10,19,263,54]],.p 17 [.d [126,127,249,2],.p 22 [.d [21,8,183],.d [175,2,8],.d [126,19,230],.d [17,175,57],.d [24,63,222]],.d [19,175,122,102],.d [126,259,8,209],.d [127,19,142,192]],.p 127 [.d [126,25,8,168],.d [17,23,8,2],.d [232,239,1,260],.d [10,18,0,184]]]]
private noncomputable def cert1part32 : Tree := .p 10 [.p 97 [.p 127 [.p 126 [.d [13,0,246],.d [97,19,107],.d [0,6,21],.d [13,19,2],.d [9,17,0]],.d [17,0,6,23],.d [17,0,23,6],.d [13,239,8,2],.d [10,20,6,260]],.p 9 [.d [2,126,20,69],.p 8 [.d [0,11,127],.d [5,97,0],.d [9,213,227],.d [10,210,126],.d [11,34,160]],.d [8,6,260,161],.d [97,10,2,230],.p 127 [.d [126,17,248],.p 19 [.d [17,16],.d [20,26],.d [0,118],.d [126,237],.d [0,252],.d [16,113]],.p 16 [.d [126,120],.d [17,23],.d [24,33],.d [127,232],.d [113,23]],.d [8,237,211],.d [10,17,113]]],.p 4 [.p 127 [.d [126,20,24],.p 17 [.d [263,134],.d [19,235],.d [19,25],.d [126,9],.d [127,10]],.d [17,244,262],.d [13,239,8],.d [10,20,24]],.d [9,127,208,19],.d [6,127,210,19],.d [42,211,240,194],.d [5,2,127,193]],.d [8,69,19,85,132],.p 10 [.d [9,13,19,51],.d [8,2,117,29],.d [9,220,20,51]]],.p 13 [.p 11 [.d [4,126,8,20],.p 9 [.d [4,126,20],.d [97,17,21],.d [8,126,20],.d [10,97,230],.d [6,16,20]],.d [10,3,126,20],.p 13 [.d [104,235,259],.d [34,160,170]],.d [8,246,214,199]],.p 11 [.d [227,4,17,21],.p 9 [.d [4,235,52],.d [97,237,245],.d [227,211,235],.d [10,97,111],.d [126,90,253]],.d [10,3,19,78],.d [13,235,230,245],.d [104,133,241,259]],.p 126 [.p 127 [.d [20,227,249],.d [18,104,263],.p 13 [],.d [10,17,103]],.d [97,17,70,244],.d [104,241,254,263],.d [9,20,235,220]],.p 11 [.d [127,19,214,199],.d [8,238,251,260],.d [10,8,122,20],.d [249,216,42,158]]],.p 97 [.p 9 [.d [2,20,102,221],.d [97,126,20,80],.d [0,17,120,70],.p 112 [.d [230,127,0],.d [111,20,26],.d [34,160,170],.d [58,85,66],.d [10,102,113]],.d [8,126,20,26]],.p 2 [.d [126,8,20,24],.d [9,4,33,175],.d [101,20,26,230],.d [237,205,27,246],.d [5,4,126,20]],.p 9 [.p 101 [.d [0,17,205],.p 97 [],.d [10,210,11],.d [13,232,1],.d [8,220,237]],.d [2,11,17,49],.d [2,6,112,151],.d [2,8,126,20]],.d [5,9,51,238,248]],.p 11 [.p 4 [.p 117 [.d [232,126,24],.d [235,26,135],.d [159,33,175],.d [25,170,34],.d [235,9,19]],.d [9,20,50,209],.p 3 [.d [256,239,262],.d [8,23,117],.d [2,23,117],.d [5,221,23]],.d [5,2,117,256],.d [97,88,260,161]],.p 8 [.d [9,219,161,260],.d [5,97,117,162],.d [210,235,202,66],.d [9,13,232,3]],.p 13 [.p 3 [.d [25,243,251],.d [8,117,193],.d [0,117,21],.d [4,117,207],.d [5,6,117]],.p 126 [.d [232,3,124],.d [9,97,3],.d [117,3,248],.d [9,235,3]],.d [8,232,124,199]],.p 3 [.d [118,216,22,42],.d [8,88,118,193],.d [0,6,118,143],.d [4,118,219,243],.d [5,25,133,208]]],.p 127 [.p 17 [.d [8,126,18,24],.d [8,161,221,261],.d [238,8,18,24],.d [9,122,33,175]],.p 8 [.d [20,210,16,216],.d [9,19,23,219],.d [5,97,235,162],.d [9,149,124,39],.d [127,13,89,147]],.p 8 [.p 3 [.d [18,0,6],.d [11,235,4],.d [2,18,6],.d [4,22,18],.d [5,22,23]],.d [11,9,196,176],.d [5,97,18,22],.d [9,18,22,41],.p 127 []],.p 13 [.p 126 [.d [97,9,18],.d [18,22,6],.d [13,11,255],.d [9,17,136]],.p 235 [.d [17,21,90],.d [120,3,161],.d [19,23,90],.d [17,237,160]],.d [11,126,34,263]]]]
private noncomputable def cert1part33 : Tree := .p 5 [cert1part30,cert1part31,cert1part32,.p 4 [.p 10 [.p 13 [.d [97,17,80,21],.d [10,19,23,223],.d [97,17,21,80],.d [11,126,20,2],.d [238,222,260,189]],.p 11 [.d [4,216,159,259],.d [8,2,17,23],.d [10,8,19,23],.d [13,6,124,2],.p 133 [.d [127,118,54],.d [19,2,23],.d [13,18,2],.d [24,260,171],.d [9,20,26]]],.p 13 [.d [97,20,16,207],.d [97,230,239,207],.d [11,97,17,23],.d [97,127,80,259]],.d [13,2,117,23,89],.p 13 [.d [127,2,238,256],.p 127 [.d [17,2,23],.d [18,235,2],.d [263,53,202],.d [13,120,237]],.d [11,126,2,20],.d [8,2,18,157]]],.p 9 [.d [24,70,97,20,121],.p 10 [.d [97,11,24,127],.d [24,225,241,40],.d [9,97,11,24],.d [13,24,60,162],.d [11,8,24,20]],.p 70 [.d [1,13,17,59],.d [4,1,10,24],.d [5,3,13,24],.d [11,126,24,20]],.p 2 [.d [97,13,112,1],.d [112,59,120,201],.d [97,24,20,219],.d [97,24,1,13]],.p 10 [.d [97,80,126,24],.d [11,237,24,1],.d [8,11,24,20],.d [13,24,105,40]]],.p 2 [.p 10 [.d [11,97,127,21],.d [3,17,78,21],.d [2,9,13,19],.p 13 [.d [8,117,199],.d [227,117,199],.d [11,126,20],.d [232,216,21]],.d [11,127,3,21]],.p 24 [.d [10,0,6,16],.d [235,19,6,148],.d [170,13,97,3],.d [17,11,97,263]],.p 24 [.d [10,26,20,16],.d [235,19,6,148],.d [170,10,6,34],.d [17,0,11,21]],.p 24 [.d [55,0,6,260],.d [55,0,21,6],.d [36,55,260,6],.d [17,11,202,263]],.d [24,97,3,20,230]],.p 2 [.p 3 [.d [25,21,228,232],.d [13,23,193,17],.d [2,13,23,17],.d [5,30,64,70],.d [11,1,22,222]],.d [3,13,71,77,17],.p 24 [.d [77,3,20,113],.d [77,3,13,17],.d [77,235,22,113],.d [17,0,13,23]],.p 24 [.d [55,1,22,16],.d [55,1,16,22],.d [36,23,113,237],.d [77,17,120,201]],.d [3,24,71,20,230]],.p 2 [.p 6 [.d [1,13,97,17],.d [9,13,26,22],.d [5,3,13,26],.d [9,1,90,19],.d [11,79,126,263]],.p 24 [.d [6,10,0,16],.d [6,10,19,23],.d [170,235,78,64],.d [17,13,171,204]],.p 24 [.d [97,222,263,257],.d [97,1,13,17],.d [97,170,235,1],.d [26,17,97,193]],.d [3,26,53,13,17],.p 9 [.d [97,24,126,217],.d [6,24,222,20],.d [211,1,24,233],.d [6,24,120,190]]]],.p 10 [.p 13 [.d [79,127,19,25,104],.d [79,127,19,25,104],.d [79,127,227,21,25],.d [79,104,127,19,25],.p 6 [.d [20,79,3,16],.d [11,4,216,20],.d [122,211,259,196],.d [3,20,16,26],.d [79,80,228,20]]],.p 11 [.p 4 [.p 24 [.d [235,26,135],.d [2,17,19],.d [235,19,25],.d [170,203,148],.d [17,30,23]],.d [2,19,25,107],.p 3 [.d [1,18,22],.d [80,23,30],.d [2,23,17],.d [10,11,1]],.d [88,217,19,48]],.p 80 [.d [6,30,235,257],.d [3,201,16,196],.d [10,11,223,20],.d [3,13,9,127]],.d [80,224,19,25,233],.p 13 [.p 3 [.d [160,170,34],.d [80,25,124],.d [30,122,208],.d [4,25,122]],.p 3 [.d [230,23,245],.d [80,126,25],.d [30,126,246],.d [4,126,25]],.d [80,122,43,245]],.p 3 [.d [6,133,248,257],.d [80,30,88,243],.d [6,30,260,250],.d [4,25,243,251]]],.p 13 [.p 79 [.d [9,3,20,26],.p 2 [.d [24,3,20],.d [9,4,19],.d [50,17,26],.d [30,21,17]],.d [4,126,20,187],.p 12 []],.p 79 [.d [30,216,17,21],.d [2,126,18,193],.d [9,3,26,238],.p 12 []],.p 11 [.d [4,126,25,168],.d [79,80,20,133],.d [10,80,79,214],.d [3,9,20,249]],.d [79,80,127,19,25]],.p 11 [.d [4,13,19,25,105],.p 9 [.d [4,2,13,117],.d [79,13,117,162],.d [80,19,25,233],.d [6,235,121,200]],.p 80 [.d [3,124,201,246],.d [6,124,215,149],.d [13,232,124,25]],.p 13 [.d [80,88,118,243],.d [80,88,259,243],.d [232,216,201,150]]],.p 13 [.p 127 [.d [17,3,89,21],.d [221,161,201,211],.d [240,60,149,216],.d [13,80,221,236]],.p 127 [.d [17,3,21,89],.d [18,60,216,251],.d [221,161,201,211],.d [13,80,237,25]],.p 11 [.d [4,126,216,18],.d [80,88,123,193],.d [3,133,230,20]],.p 80 [.d [30,122,70,145],.d [11,9,20,249],.d [9,3,259,196]]]],.p 10 [.p 13 [.p 126 [.p 0 [.p 259 [.d [20,189],.d [4,24],.d [13,20],.d [17,175],.d [201,2],.d [227,19]],.d [97,19,20],.d [8,19,20],.d [20,24,77],.d [19,25,201],.d [2,3,19]],.d [97,127,19,70],.p 127 [.d [17,0,23],.d [17,0,23],.d [13,8,239],.d [10,16,20]],.d [13,6,238,201],.d [9,127,19,262]],.p 10 [.d [97,11,159,175],.d [232,3,259,242],.p 11 [.d [3,6,19],.d [8,88,19],.d [13,6,124],.d [16,0,241]]],.p 127 [.p 126 [.d [97,225,19],.d [0,249,257],.d [13,6,132],.d [9,17,21]],.p 17 [.p 24 [.d [2,263],.d [4,21],.d [235,249],.d [17,21],.d [263,21]],.d [18,20,235],.d [24,165,200],.d [126,223,263],.d [10,127,18]],.p 20 [.d [34,160,170],.d [18,263,251],.d [17,34,118],.d [17,118,201]],.d [13,237,8,18],.d [10,225,161,260]],.p 11 [.d [4,127,19,198],.d [6,235,0,241],.d [10,104,126,20],.d [6,133,0,257]],.p 8 [.p 3 [.d [201,16,22],.d [103,4,20],.d [0,122,53],.d [4,20,122],.d [8,10,20]],.d [11,225,0,249],.d [6,230,0,16],.d [10,11,0,239]]],.p 97 [.p 2 [.d [11,24,20,225],.d [4,9,33,175],.d [222,189,238,260],.d [11,225,20,26],.d [10,97,86,19]],.p 0 [.d [9,201,18,22],.d [225,3,19,20],.d [8,20,24,126],.d [8,19,159,175],.d [2,3,19,20]],.p 4 [.d [6,0,17,23],.d [223,2,220,20],.d [222,238,260,189],.d [6,3,159,259]],.p 10 [.p 2 [.d [9,205,19],.d [4,0,117],.d [9,205,19],.d [9,22,118]],.d [2,8,240,29]]],.p 13 [.p 2 [.d [8,24,126,20],.d [97,8,17,21],.d [4,0,230,239],.d [9,28,260,266],.d [21,17,220,29]],.p 227 [.d [3,18,201,223],.d [3,113,90,21],.d [6,0,17,21],.d [8,0,17,21]],.p 11 [.d [227,4,126,20],.d [6,2,20,133],.d [10,3,6,232],.d [104,118,126,2]],.p 127 [.d [126,2,20,249],.d [230,17,0,23],.d [230,239,0,23],.d [10,102,18,2]]],.p 97 [.d [2,13,117,29,89],.p 9 [.d [2,4,13,117],.d [8,88,260,161],.d [8,11,159,175],.d [11,237,60,189]],.p 4 [.d [6,60,24,237],.d [2,9,13,19],.d [29,117,227,136],.d [6,29,117,67]]],.p 97 [.p 2 [.d [8,235,22,26],.d [4,8,262,245],.d [222,198,243,264],.d [3,26,237,246]],.p 8 [.d [101,3,89,20],.d [11,0,240,148],.d [104,0,105,48],.d [9,89,0,238]],.p 4 [.d [6,101,24,18],.d [2,9,13,19],.d [11,60,99,26],.d [3,6,99,19]]]]]
private noncomputable def cert1part34 : Tree := .p 14 [.p 13 [.p 5 [.d [15,19,2,6],.d [10,0,6,16],.d [4,0,15,21],.d [2,15,19,25],.d [7,20,16,77]],.p 10 [.d [5,11,15,21],.d [7,11,17,21],.d [7,11,15,21],.d [116,2,19,104],.p 11 [.d [2,86,235],.d [8,2,19],.d [13,14,86],.d [2,18,29]]],.p 15 [.d [14,18,52,193],.p 17 [.d [235,0,177],.d [18,20,2],.d [19,25,2],.d [14,235,95],.d [15,18,96]],.d [7,18,235,30],.p 20 [.d [246,34,177],.d [17,145,2],.d [17,145,34],.d [17,145,1]],.d [13,131,120,0],.d [10,16,208,202]],.d [11,132,21,0,70],.p 20 [.d [222,19,25,206],.p 17 [.d [14,15,2],.d [19,122,2],.d [222,21,25],.d [14,16,2],.d [15,150,222]],.d [17,8,2,23],.d [15,19,142,219],.d [19,222,25,206]]],.p 19 [.p 17 [.p 16 [.d [15,2,25],.d [9,11,0],.p 18 [.d [19,261],.d [11,21],.d [13,20],.d [21,0],.d [17,15],.d [16,11]],.d [15,13,24],.d [17,14,95],.d [11,19,2]],.p 20 [.d [19,25,2],.d [246,25,2],.d [13,21,0],.d [15,22,26],.d [246,266,191]],.d [14,20,24,95],.d [10,16,20,26]],.p 20 [.p 17 [.p 261 [.d [22,25],.d [246,235],.d [20,25],.d [24,1],.d [21,3]],.d [14,16,25],.d [15,242,96]],.p 19 [.d [14,22,18],.d [0,21,241],.d [11,172,266]],.p 0 [.d [5,18,22],.d [18,22,222],.d [19,24,1],.d [20,25,2],.d [202,44,210],.d [5,7,261]],.p 13 [.d [5,22,222],.d [18,0,117],.d [14,11,0],.d [15,249,222]],.d [21,34,132,153],.p 21 [.d [18,1,24],.d [19,14,182],.d [22,16,46],.d [22,145,268]]],.p 26 [.p 4 [.d [9,256,178],.d [11,2,23],.d [260,194,42],.d [5,256,264],.d [7,26,222]],.p 1 [.d [20,2,6],.d [0,6,57],.d [4,9,25],.d [20,0,248],.d [26,21,201],.d [4,23,191],.d [9,227,25]],.d [160,241,249,2],.d [19,244,193,34],.p 21 [.d [23,248,262],.d [24,1,158],.d [20,13,262],.d [19,14,262],.d [24,23,150]],.p 4 [.d [1,98,217],.d [2,95,236],.d [1,7,264],.d [7,24,193]]],.p 14 [.d [9,21,193,220],.d [11,21,0,70],.d [17,9,21,0]],.p 20 [.p 17 [.p 161 [.d [15,235],.d [13,10],.d [13,20],.d [26,267],.d [17,139]],.d [14,22,151],.d [15,24,96]],.p 21 [.p 202 [.d [0,222],.d [124,4],.d [26,161],.d [20,0],.d [4,30],.d [110,227]],.d [20,13,24],.d [22,151,46],.d [22,202,166]],.d [22,235,248,226],.p 15 [.d [161,151,178],.d [7,23,32],.d [13,151,178],.d [17,161,115]],.p 0 [.d [22,5,1],.d [22,227,222],.d [178,182,204],.d [22,5,7]]],.p 0 [.d [5,11,20,26],.d [11,20,26,111],.d [11,22,26,111],.d [20,11,26,111],.d [5,7,20,11]]],.p 7 [.p 9 [.d [4,10,246,0],.d [10,16,20,6],.p 10 [.d [5,17,1],.d [11,2,17],.d [9,7,110],.d [11,2,8],.d [15,2,19]],.d [7,112,70,151],.d [14,10,16,20]],.p 15 [.d [9,139,0,23],.d [4,17,244,262],.d [13,144,4,0],.d [10,4,20,169]],.d [15,95,5,26,173],.p 10 [.d [5,15,19,51],.d [13,17,0,229],.d [116,11,117,0],.d [0,6,249,257]]],.p 15 [.p 17 [.p 19 [.p 20 [.d [17,33],.d [19,2],.d [21,0],.d [21,13],.d [15,34],.d [22,1]],.d [18,195,208],.d [161,181,191],.d [16,0,26]],.p 16 [.d [9,11,21],.p 22 [.d [19,20],.d [21,0],.d [23,0],.d [15,20],.d [17,246],.d [24,3]],.d [15,13,0],.d [14,17,9],.d [19,121,23]],.p 16 [.d [9,11,20],.d [20,242,2],.d [15,13,24],.d [14,17,144],.d [19,121,23]],.d [14,9,131,22],.d [15,96,242,259]],.p 7 [.d [4,10,21,144],.d [96,20,26,211],.d [9,139,0,21]],.p 17 [.p 19 [.d [16,255,2],.d [20,22,16],.d [151,267,191],.d [241,0,21]],.p 20 [.d [19,158,192],.d [161,2,184],.d [13,23,34],.d [161,2,184]],.p 22 [.d [19,20,57],.p 0 [.d [24,208],.d [25,227],.d [19,24],.d [20,172],.d [22,2],.d [7,182]],.d [172,66,266],.d [172,3,266]],.d [14,246,131,0],.d [15,143,240,0]],.p 13 [.d [144,6,21,0],.d [116,144,21,0],.d [144,8,248,265],.d [14,11,20,2]],.p 10 [.p 5 [.d [20,3,24],.d [13,8,22],.d [2,20,215],.d [6,20,260],.d [7,8,20]],.d [13,236,22,220],.d [7,9,18,22],.d [236,2,8,18]]],.p 13 [.d [5,11,15,26,173],.p 139 [.d [6,10,138,20],.d [19,6,10,195],.d [19,6,10,195],.p 19 [.d [18,6,135],.d [22,6,192],.d [20,6,24],.d [11,18,135]]],.d [11,132,21,0,70],.p 11 [.d [139,4,103,262],.d [110,139,244,87],.d [236,6,10,20],.d [6,139,101,193]]],.p 9 [.p 4 [.p 15 [.d [151,257,266],.d [7,16,20],.d [16,22,1],.d [13,19,23],.d [17,10,23]],.d [11,6,15,0],.d [3,16,20,26],.d [2,16,20,217],.d [7,6,19,173]],.p 11 [.d [4,15,19,52],.d [13,96,246,77],.d [10,20,26,61],.d [222,55,155,29]],.p 6 [.d [15,19,54,25],.d [11,4,15,0],.d [13,1,5,19],.d [5,219,19,132],.d [95,4,16,20]],.p 7 [.d [8,143,26,173],.d [4,10,16,20],.d [8,113,20,26]]]]
private noncomputable def cert1part35 : Tree := .p 9 [.p 4 [.p 2 [.d [15,19,214,200],.d [5,10,19,1],.p 15 [.d [14,20,24],.d [17,21,213],.d [7,17,21],.d [17,21,213],.d [144,13,23],.d [10,20,228]],.d [0,17,6,23],.d [4,5,15,19],.d [7,9,24,20]],.p 11 [.d [9,15,19,3],.d [10,13,19,1],.d [96,50,32,155],.d [13,124,55,213],.d [116,139,202,208]],.p 2 [.d [15,19,213,50],.d [5,10,19,23],.d [3,213,15,19],.d [213,17,23,30],.d [4,206,3,77],.d [71,9,3,19]],.p 5 [.p 70 [.d [77,15,36],.d [5,1,13],.d [5,217,1],.d [9,25,15],.d [1,11,14]],.d [2,213,15,19],.p 13 [.d [14,24,1],.d [10,24,1],.d [24,222,18],.d [11,14,70],.d [144,256,262]],.p 3 [.d [24,201,15],.d [30,222,48],.d [2,30,260],.d [217,80,201]],.d [71,70,96,0]],.p 7 [.d [2,222,256,266],.d [5,15,26,227],.d [9,10,26,20]]],.p 11 [.p 4 [.d [20,26,3,16],.p 1 [.d [17,8,21],.d [6,20,77],.d [3,20,16],.d [0,23,219],.d [20,26,2],.d [9,6,20]],.d [2,20,16,217],.d [7,6,20,16]],.p 10 [.d [2,13,17,29],.d [7,20,16,70],.d [7,9,2,13],.d [11,116,60,194],.p 8 [.d [3,13,19],.d [5,235,135],.d [7,5,13],.d [9,104,112],.d [15,86,19]]],.p 10 [.d [2,6,15,19],.d [7,3,20,236],.d [7,9,2,116],.d [3,216,20,236]],.p 13 [.p 104 [.d [3,124,15],.d [7,107,124],.d [13,123,168],.d [7,0,15],.d [9,6,15]],.d [14,6,20,61],.d [104,233,256,266],.p 14 [.d [116,124,148],.d [139,56,265],.d [9,222,122]]],.p 6 [.d [222,243,194,198],.d [13,17,78,191],.d [219,5,240,261],.d [4,7,17,204],.d [9,15,200,46]]],.p 1 [.p 8 [.d [1,15,19,60],.d [5,13,17,23],.d [7,107,19,23],.d [7,5,15,19],.d [10,227,210,244],.p 13 [.d [14,204,259],.d [10,11,21],.d [20,16,262],.d [11,14,70]]],.p 6 [.d [4,11,15,25],.d [5,13,17,26],.d [5,20,94,93],.d [4,7,19,25],.d [11,14,20,26]],.p 20 [.p 0 [.d [20,3,242],.d [5,19,15],.d [26,15,3],.d [1,20,19],.d [19,25,2],.d [7,5,19]],.p 17 [.d [131,3,245],.d [19,15,3],.d [15,24,3],.d [9,14,95],.d [107,22,242]],.d [0,13,17,118],.p 34 [.d [175,19,213],.d [17,26,3],.d [19,2,23],.d [7,5,19]],.d [1,15,19,25]],.p 0 [.p 20 [.d [8,18,22],.d [8,17,21],.d [8,17,23]],.d [213,15,191,266],.d [202,8,17,265],.d [19,32,2,25],.d [7,5,19,251]],.p 20 [.d [2,8,25,19],.d [0,17,94,21],.d [2,8,17,26],.d [2,8,17,26]],.p 4 [.d [20,26,8,65],.d [6,20,211,121],.d [2,20,8,160],.d [6,7,26,20]]],.p 7 [.p 2 [.d [8,112,216,21],.d [10,5,246,251],.d [8,112,216,21],.d [8,216,246,254],.d [4,5,112,251]],.p 4 [.d [10,19,208,23],.d [6,10,227,211],.d [10,1,211,19],.d [10,211,26,20]],.p 8 [.d [10,6,33,251],.d [10,227,52,244],.d [5,11,112,151],.d [10,6,210,111]]],.p 14 [.p 13 [.d [94,5,19,132],.d [96,70,21,144],.p 6 [.d [1,240,249],.d [11,4,240],.d [5,240,191],.d [7,4,94],.d [13,11,14]],.d [14,20,235,65],.d [94,16,20,70]],.p 17 [.p 6 [.p 1 [.d [21,160],.d [94,20],.d [202,254],.d [2,20],.d [4,20]],.d [4,11,20],.d [13,5,22],.d [5,20,64],.d [7,4,94],.d [14,11,226]],.p 16 [.d [15,19,6],.d [19,6,23],.d [15,13,151],.d [11,203,254]],.p 16 [.d [144,19,6],.d [19,6,23],.d [144,13,151],.d [11,20,24]],.d [10,16,20,6]],.p 15 [.p 91 [.d [1,22,18],.d [121,4,20],.d [131,5,22],.d [5,20,64],.d [7,4,94]],.d [7,10,16,20],.p 16 [.d [17,19,91],.p 91 [.d [1,24],.d [121,4],.d [235,216],.d [5,64],.d [7,4]],.d [15,144,116],.d [19,121,23]],.d [8,20,216,169],.d [10,16,20,91]],.p 11 [.d [4,13,19,40],.p 10 [.d [2,116,19],.d [7,216,16],.d [11,104,116],.d [17,256,262]],.d [10,13,124,50],.p 13 [.d [6,8,233],.d [233,46,259],.d [94,16,20]]]]]
private noncomputable def cert1part36 : Tree := .p 10 [.p 5 [.p 14 [.d [13,2,19,25],.d [15,2,19,25],.p 17 [.d [19,2,236],.d [2,227,242],.d [20,2,8],.d [14,9,131],.d [10,15,24]],.d [13,139,216,0],.d [9,19,25,206]],.p 13 [.d [2,6,20,16],.d [10,14,20,208],.d [14,2,18,90],.d [20,227,2,249],.d [14,6,20,2]],.d [14,20,71,80,187],.p 2 [.d [6,24,20,101],.d [4,9,19,25],.d [6,101,260,161],.d [30,6,131,246],.d [79,9,10,71]],.d [96,14,20,63,100]],.p 11 [.p 4 [.d [13,3,17,26],.d [9,13,206,19],.d [213,17,23,120],.d [2,5,14,20],.d [7,3,13,26]],.p 9 [.d [4,13,17,40],.d [6,20,121,211],.d [7,10,2,110],.p 13 [.d [14,16,20],.d [5,94,19],.p 19 [.d [235,17],.d [150,265],.d [20,147],.d [14,240],.d [21,0],.d [11,227]],.d [11,14,6],.d [8,15,211]]],.p 10 [.d [7,9,3,13],.d [15,3,242,259]],.p 6 [.d [219,124,246,199],.d [13,78,17,191],.d [5,219,124,246],.d [7,217,26,20],.d [9,124,41,246]],.p 13 [.p 104 [.d [3,246,202],.d [13,246,254],.d [7,5,246],.d [9,6,246]],.d [14,5,20,62],.d [14,104,18,168],.p 14 [.p 20 [.d [145,17],.d [19,259],.d [21,153],.d [15,145],.d [32,43]],.d [15,21,117],.d [9,15,249]]]],.p 7 [.p 9 [.d [14,20,26,94],.d [2,11,17,49],.d [2,110,20,69],.d [2,6,16,20]],.p 5 [.d [9,19,51,25],.d [9,13,19,51],.d [4,0,14,187],.d [2,6,131,246]]],.p 11 [.p 4 [.d [14,20,24,89],.d [9,2,20,236],.d [3,117,213,162],.d [2,5,14,20],.d [7,79,14,26]],.p 9 [.d [2,8,14,20],.d [110,89,20,211],.p 8 [.d [1,161,260],.d [3,13,19],.d [7,5,206],.d [13,116,3]]],.d [13,216,3,117,162],.p 14 [.p 13 [.d [5,94,246],.d [117,193,67],.d [8,116,139]],.p 116 [.p 3 [.d [248,203],.d [104,219],.d [2,0],.d [4,22],.d [219,5]],.d [246,3,162],.d [13,219,22]],.p 19 [.d [3,118,24],.d [117,138,3],.d [117,138,3],.d [117,138,0]],.d [9,3,241,247]]],.p 15 [.p 17 [.p 236 [.d [15,24,104],.d [11,3,20],.d [14,19,8],.d [18,8,22],.d [15,131,148]],.p 19 [.d [18,8,22],.d [222,261,189],.d [14,236,25],.d [0,57,179],.d [11,18,22]],.p 18 [.d [15,19,235],.d [20,8,24],.d [13,19,25],.d [161,8,23],.d [11,20,111]],.d [9,14,20,220]],.p 14 [.p 13 [.d [5,19,23],.d [18,8,263],.d [14,11,20],.d [15,122,147]],.p 236 [.d [17,19,8],.d [11,3,255],.d [227,255,147],.d [15,13,163]],.d [11,13,213,172],.d [9,17,23,220]],.p 14 [.d [132,19,23,80],.p 18 [.d [17,20,105],.d [19,105,23],.d [132,20,90],.d [21,104,25],.d [11,19,21]],.d [132,11,22,213],.d [9,17,23,220]],.p 13 [.p 18 [.d [17,244,257],.p 20 [.d [19,142],.d [21,153],.d [13,18],.d [0,198]],.d [13,19,90],.d [20,196,260],.d [11,20,111]],.d [14,5,94,18],.p 131 [.d [236,57,262],.d [9,17,21]],.p 11 [.d [122,18,3],.d [8,123,157],.d [6,34,256]]]]]
private noncomputable def cert1part37 : Tree := .p 7 [cert1part34,cert1part35,cert1part36,.p 4 [.p 14 [.p 13 [.d [5,222,19,23],.d [10,6,19,23],.d [90,240,24,199],.d [14,11,20,24],.d [6,222,20,249]],.p 6 [.p 26 [.d [241,1,24],.d [19,249,1],.d [202,253,263],.d [19,2,23]],.d [4,11,20,84],.d [13,5,19,23],.p 5 [.d [19,205,184],.d [10,208,25],.d [4,25,19],.d [7,96,53]],.d [9,227,24,135],.d [14,13,113,23]],.p 15 [.p 17 [.d [19,6,195],.d [16,6,22],.d [246,6,146],.d [14,9,131],.d [15,10,24]],.p 17 [.d [19,236,266],.d [20,241,24],.d [22,6,178],.d [14,246,131],.d [15,143,240]],.d [13,144,23,80],.d [10,20,6,24]],.p 13 [.d [6,15,19,210],.p 10 [.d [5,15,19],.d [7,79,110],.d [11,116,117],.d [245,195,262]],.d [132,21,227,117],.d [11,139,262,204]],.p 9 [.d [4,15,19,208],.d [11,15,70,173],.d [15,227,24,199],.d [7,6,10,16]]],.p 9 [.p 11 [.d [4,14,26,8],.d [10,6,20,16],.d [10,6,121,20],.d [222,55,124,246],.d [6,14,55,20]],.p 8 [.d [1,15,19,60],.d [6,15,210,19],.d [7,95,5,15],.d [96,210,227,26],.d [13,53,17,49]],.d [7,10,110,26,20],.p 2 [.d [15,19,70,200],.d [10,79,26,16],.p 6 [.d [26,1,15],.d [4,113,20],.d [79,94,171],.d [79,205,15],.d [113,14,235]],.d [26,205,15,259],.d [4,79,26,15]]],.p 11 [.p 9 [.d [6,20,211,121],.d [7,10,110,26],.d [94,26,246,254]],.d [10,14,26,20,211],.d [10,8,14,26,20],.p 6 [.d [13,3,171,159],.d [222,26,217,20],.d [13,217,26,117],.d [9,8,26,20]],.p 14 [.d [13,26,139,3],.d [16,26,3,20],.d [15,26,117,210],.d [9,222,143,26]]],.p 6 [.p 14 [.d [13,3,171,159],.p 3 [.p 19 [.d [17,111],.d [26,20],.d [22,193],.d [14,22],.d [26,76],.d [11,227]],.d [1,222,19],.d [10,69,23],.d [51,0,23],.d [6,220,22],.d [10,222,22]],.p 15 [.d [17,3,21],.d [265,17,67],.d [13,23,144],.d [10,23,45]],.d [6,11,15,173],.d [9,15,19,3]],.d [26,69,222,20,110],.p 69 [.p 26 [.d [1,14,76],.d [25,15,19],.d [49,17,265],.d [208,19,15]],.d [208,10,14,25],.d [7,95,96,206]],.d [95,26,3,20,111],.p 1 [.d [13,26,228,198],.d [222,26,227,112],.d [49,3,13,17],.d [208,11,15,192]]],.p 2 [.p 5 [.d [24,6,20,121],.d [2,78,15,19],.d [222,26,20,110],.d [3,14,26,20],.d [7,53,6,96]],.d [10,14,24,20,63],.p 5 [.d [78,15,21,31],.d [24,222,20,110],.d [3,24,14,20],.d [7,53,6,96]],.p 208 [.d [3,26,14,20],.d [3,24,14,20],.p 24 [.d [26,14,20],.d [26,235,36],.d [187,30,14],.d [14,200,256]]],.d [7,9,10,26,20]]],.p 5 [.p 14 [.p 13 [.d [5,15,19,210],.d [8,19,132,25],.d [227,132,24,43],.d [14,6,20,24],.p 20 [.d [150,259,265],.d [0,139,141],.d [139,201,244],.d [15,19,142],.d [0,139,43]]],.p 227 [.p 0 [.d [61,196,192],.d [20,26,3],.d [19,29,159],.d [19,20,53]],.d [4,6,20,121],.d [13,33,159,175],.d [95,6,20,24],.d [8,20,228,24]],.p 15 [.p 17 [.d [19,8,266],.d [16,262,57],.d [246,266,222],.d [14,95,131],.d [15,96,24]],.p 17 [.d [19,236,266],.d [20,241,24],.d [22,227,184],.d [14,95,131],.d [15,96,143]],.p 13 [.d [5,8,144],.d [96,144,220],.d [145,236,22],.d [14,6,20]],.d [96,22,227,242]],.p 13 [.d [5,15,11,173],.d [96,6,19,173],.d [132,6,19,222],.d [103,139,199,214]],.p 95 [.d [4,15,19,208],.p 11 [.d [4,6,15],.d [13,96,19],.d [96,104,124],.d [16,259,196]],.d [6,15,19,173]]],.p 96 [.p 0 [.d [11,225,189,261],.d [220,14,20,53],.d [8,14,20,26],.d [19,8,28,25],.d [19,8,159,175]],.p 11 [.d [4,0,6,15],.d [95,15,206,19],.d [78,13,0,17],.d [14,53,18,29]],.p 0 [.d [8,14,53,18],.d [19,53,135,263],.d [8,3,14,20],.d [8,19,29,28],.p 8 [.d [5,210,13],.d [11,95,20],.d [95,89,20],.d [13,15,19]]]],.p 0 [.p 6 [.d [13,26,17,39],.d [4,113,90,22],.d [5,69,13,25],.d [95,90,41,22],.p 11 [.d [95,8,139],.d [96,13,22],.d [96,8,29],.d [19,15,259]]],.d [19,20,78,225,205],.p 6 [.d [15,227,24,44],.d [4,220,14,20],.d [5,69,227,15],.d [8,26,91,20],.d [103,26,20,76]],.p 19 [.d [14,220,192,202],.d [26,227,244,158],.d [35,220,49,235],.d [11,15,49,269]],.d [20,14,61,220,58]],.p 4 [.p 53 [.d [24,8,14,20],.d [4,95,210,15],.d [28,17,21,211],.d [210,26,14,20]],.p 95 [.d [0,11,15,187],.d [78,15,24,190],.d [225,24,241,40]],.p 53 [.d [78,210,15,19],.d [78,24,210,15],.d [78,24,222,20]],.p 53 [.p 61 [.d [193,211,14],.d [23,131,245],.d [53,211,14],.d [96,0,227]],.d [24,61,14,20],.d [24,211,14,20]]],.p 6 [.p 220 [.p 14 [.d [13,26,17],.p 26 [.d [241,21],.d [4,201],.d [25,19],.d [0,24],.d [53,201]],.d [15,26,117],.d [6,13,139],.d [95,15,19]],.d [96,0,13,187],.d [13,0,17,205],.d [8,225,0,187]],.d [4,8,25,19,132],.p 95 [.d [4,53,91,25],.d [8,91,113,25],.d [63,41,235,241]],.p 8 [.d [103,41,226,37],.d [95,227,0,15],.d [96,227,0,48],.d [11,3,17,28]]]],.p 9 [.p 4 [.p 10 [.d [2,14,69,20],.d [11,15,26,36],.d [11,101,26,20],.d [14,18,1,24]],.p 10 [.d [2,69,113,20],.d [13,3,171,159],.d [116,221,124,200],.d [11,60,131,194]],.p 10 [.d [51,69,14,20],.d [11,17,23,90],.p 11 [.d [9,116,19],.d [213,13,117],.d [8,14,118]],.p 3 [.d [229,25,251],.d [101,227,0],.d [51,0,14],.d [69,220,14]]],.p 2 [.d [5,14,55,20],.d [3,14,24,20],.d [5,10,26,14],.d [5,10,1,14]]],.p 10 [.p 5 [.d [113,0,116,187],.d [6,15,210,19],.d [2,4,8,14],.d [6,101,260,161]],.p 2 [.d [8,14,20,24],.d [8,14,26,20],.d [13,205,17,27],.d [4,5,14,20]],.p 2 [.d [116,205,56,194],.d [116,205,21,194],.p 116 [.d [191,250,260],.d [14,0,112],.d [14,0,112],.d [8,14,20]],.d [4,5,116,19]],.p 11 [.d [4,8,14,18],.d [2,6,123,243],.d [2,8,14,20]]],.p 8 [.p 10 [.d [5,20,212,229],.d [2,11,112,151],.d [8,11,2,112],.d [2,89,110,20]],.d [5,1,13,105,19],.d [11,210,1,112,151],.d [10,110,52,144,49]],.p 10 [.p 5 [.p 0 [.d [15,210,76],.d [8,226,1],.d [15,26,3],.d [1,19,15],.d [2,19,20]],.d [8,6,260,161],.d [2,4,15,19],.d [6,15,19,48]],.p 2 [.p 11 [.d [4,6,227],.d [10,8,117],.d [6,14,20],.d [104,116,76]],.d [11,15,27,269],.d [113,131,205,27],.d [4,5,15,104]],.p 8 [.d [11,2,116,49],.d [5,11,105,192],.d [11,131,210,191]],.p 2 [.p 17 [.d [14,15,159],.p 18 [.d [15,235],.d [17,159],.d [19,209],.d [104,131],.d [20,26],.d [11,16]],.d [143,124,160],.d [143,25,124]],.p 17 [.d [14,15,1],.d [1,18,24],.d [143,1,124],.d [143,1,123]],.d [205,27,143,123],.d [4,5,16,20]]]]]
private noncomputable def tree1 : Tree := .p 12 [.p 11 [cert1part0,cert1part1,cert1part2,cert1part3,cert1part4,cert1part5,cert1part6],.p 19 [cert1part7,cert1part8,cert1part9,cert1part10,cert1part11,cert1part12],.p 19 [cert1part13,cert1part14,cert1part15,cert1part16,cert1part17,cert1part18],.p 19 [cert1part19,cert1part20,cert1part21,cert1part22,cert1part23,cert1part24],cert1part29,cert1part33,cert1part37]
theorem checkRoot1 : check rows masks syndrome logical 8 28837347269772695372832157527497677747408655074796599959505421878706996566953984 2 134217728 tree1 = true := by
  decide +kernel

private theorem columnsFromMasks : ∀ i : Fin 54, syndrome i.val =
    gatherBits (List.range 270) (fun r => (masks r).testBit i.val) := by
  decide +kernel

private theorem masksFromRows : ∀ r : Fin 270, masks r.val =
    gatherBits (rows r.val) (fun _ => true) := by
  decide +kernel

private theorem synBound : ∀ i : Fin 54, baseSyn i.val < 2 ^ 27 := by decide +kernel
private theorem logBound : ∀ i : Fin 54, logical i.val < 2 ^ 2 := by decide +kernel


private theorem fullBound : ∀ i : Fin 54, syndrome i.val < 2 ^ 270 := by decide +kernel

private theorem selectedFinite : ∀ (i : Fin 54) (r : Fin 270),
    (syndrome i.val).testBit r.val = pickParity (picks r.val) (baseSyn i.val) := by
  decide +kernel

private theorem selectedVerified (i : Fin 54) (r : Nat) :
    (syndrome i.val).testBit r = pickParity (picks r) (baseSyn i.val) := by
  by_cases hr : r < 270
  · exact selectedFinite i ⟨r, hr⟩
  · have ha : picksData[r]? = none := Array.getElem?_eq_none_iff.mpr (by
      change 270 ≤ r
      omega)
    have hb : (syndrome i.val).testBit r = false :=
      Nat.testBit_lt_two_pow ((fullBound i).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [picks, ha, hb, pickParity]

private theorem prefixPicks : ∀ r : Fin 27, picks r.val = [r.val] := by decide +kernel

private theorem syndromeZero (s : Finset Nat) (h : ∀ i ∈ s, i < 54) :
    foldBits syndrome s = 0 ↔ foldBits baseSyn s = 0 :=
  zeroEquivalent baseSyn syndrome picks synBound selectedVerified prefixPicks s h

private theorem maskCorrect (i : Fin 54) (r : Nat) :
    (masks r).testBit i.val = true ↔ i.val ∈ rows r := by
  by_cases hr : r < 270
  · rw [masksFromRows ⟨r, hr⟩, gatherBits_test]
    simp
  · have ha : rowsData[r]? = none := Array.getElem?_eq_none_iff.mpr (by
      change 270 ≤ r
      omega)
    have hb : masksData[r]? = none := Array.getElem?_eq_none_iff.mpr (by
      change 270 ≤ r
      omega)
    simp [rows, masks, ha, hb]

private theorem rowCorrect (i : Fin 54) (r : Nat) :
    i.val ∈ rows r ↔ (syndrome i.val).testBit r = true := by
  rw [columnsFromMasks i, gatherBits_test, List.mem_range, maskCorrect]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  by_contra! hr
  have ha : rowsData[r]? = none := Array.getElem?_eq_none_iff.mpr (by
    change 270 ≤ r
    omega)
  simp [rows, ha] at h

private theorem baseMasks : ∀ r : Fin 27, matXBits r = masks r.val := by decide +kernel

private theorem checkCoefficients : ∀ (r : Fin 27) (i : Fin 54),
    maskRow (checks r) i = bitZ ((baseSyn i.val).testBit r.val) := by
  intro r i
  have he : maskRow (checks r) i = bitZ ((matXBits r).testBit i.val) :=
    (congrFun (congrFun matchChecks r) i).symm
  rw [he, baseMasks r]
  apply congrArg bitZ
  have h : (masks r.val).testBit i.val = (syndrome i.val).testBit r.val :=
    Bool.eq_iff_iff.mpr ((maskCorrect i r.val).trans (rowCorrect i r.val))
  rw [h, selectedVerified i, prefixPicks r]; simp [pickParity]

private def logMask (r : Fin 2) : Nat :=
  matFullBits (finSumFinEquiv (Sum.inr r))

private theorem logColumns : ∀ i : Fin 54, logical i.val =
    gatherBits (List.range 2)
      (fun r => if hr : r < 2 then (logMask ⟨r, hr⟩).testBit i.val else false) := by
  decide +kernel

private theorem logCoefficients : ∀ (r : Fin 2) (i : Fin 54),
    maskRow (logs r) i = bitZ ((logical i.val).testBit r.val) := by
  intro r i
  have he : maskRow (logs r) i = bitZ ((logMask r).testBit i.val) := by
    have h := congrFun (congrFun matchFull (finSumFinEquiv (Sum.inr r))) i
    simpa [Matrix.submatrix_apply, Matrix.fromRows, logMask, matFull, binaryMatrix, binaryRow] using h
  rw [he, logColumns i]
  apply congrArg bitZ
  apply Bool.eq_iff_iff.mpr
  rw [gatherBits_test, List.mem_range]
  simp [r.isLt]

theorem _root_.solution
    (v : BBCode.Qubit 27 1 → ZMod 2)
    (hlog : BBCode.IsZLogical WalkingCat.q54A WalkingCat.q54B v)
    (hanchor : v (Sum.inr 0) ≠ 0)
    (hmin : ∀ w : BBCode.Qubit 27 1 → ZMod 2,
      BBCode.weight w < BBCode.weight v → ¬ BBCode.IsZLogical WalkingCat.q54A WalkingCat.q54B w) :
    10 ≤ BBCode.weight v := by
  let e := qubitIndex 27 1
  let f := grpIndex 27 1
  let X := (HX q54A q54B).submatrix f e
  let Z := (HZ q54A q54B).submatrix f e
  let M : Matrix (Fin 27 ⊕ Fin 2) (Fin 54) (ZMod 2) :=
    Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))
  have hrX : (HX q54A q54B).rank = 26 := by
    rw [← Matrix.rank_submatrix _ f e, matchX, rank_matX]
  have hrZ : Z.rank = 26 := by
    simp only [Z, Matrix.rank_submatrix, ← hz_from_hx, hrX]
  have hrM : M.rank = 28 := by
    rw [← Matrix.rank_submatrix _ finSumFinEquiv.symm (Equiv.refl (Fin 54))]
    change ((Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))).submatrix
      finSumFinEquiv.symm (Equiv.refl (Fin 54))).rank = _
    rw [matchFull, rank_matFull]
  have hK : rowSpace Z = LinearMap.ker M.mulVecLin := by
    apply rowEqualsKernel Z M
    · change (Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))) *
        ((HZ q54A q54B).submatrix f e)ᵀ = 0
      rw [matchZ]
      exact orthogonal
    · rw [hrM, hrZ, Fintype.card_fin]
  have characterize (w : Fin 54 → ZMod 2) :
    X *ᵥ w = 0 ∧ w ∉ rowSpace Z ↔
    (∀ i, maskRow (checks i) ⬝ᵥ w = 0) ∧ (∃ j, maskRow (logs j) ⬝ᵥ w ≠ 0) := by
    have hx : X *ᵥ w = 0 ↔ ∀ i, maskRow (checks i) ⬝ᵥ w = 0 := by
      rw [show X = _ from matchX.trans matchChecks]
      exact ⟨fun h i => congrFun h i, funext⟩
    have hm : w ∈ rowSpace Z ↔ (∀ i, maskRow (checks i) ⬝ᵥ w = 0) ∧
        (∀ j, maskRow (logs j) ⬝ᵥ w = 0) := by
      rw [hK, LinearMap.mem_ker]
      change M *ᵥ w = 0 ↔ _
      constructor
      · intro h
        exact ⟨fun i => congrFun h (Sum.inl i), fun j => congrFun h (Sum.inr j)⟩
      · rintro ⟨a, b⟩
        funext q
        rcases q with i | j
        · exact a i
        · exact b j
    rw [hx, hm]
    constructor
    · rintro ⟨h, hn⟩
      refine ⟨h, ?_⟩
      by_contra! he
      exact hn ⟨h, he⟩
    · rintro ⟨h, i, hi⟩
      exact ⟨h, fun h' => hi (h'.2 i)⟩
  let z := v ∘ e
  have hzW : weight z = weight v := weight_equiv e v
  have hh := (characterize z).mp ((indexZ q54A q54B v).mp hlog)
  have ha : z (27 : Fin 54) ≠ 0 := by
    change v (e (27 : Fin 54)) ≠ 0
    rwa [show e (27 : Fin 54) = Sum.inr 0 by decide]
  by_contra! hlt
  have hcard : weight z ≤ 8 + 1 := by omega
  apply reducedLower checks logs rows masks syndrome baseSyn logical rowCorrect maskCorrect
    syndromeZero checkCoefficients logCoefficients synBound logBound 27 8 tree1 checkRoot1
    z ha hcard hh.1 hh.2
  intro a hal hA hL
  let w := a ∘ e.symm
  have he : w ∘ e = a := funext fun i => congrArg a (e.symm_apply_apply i)
  have hw : IsZLogical q54A q54B w := by
    apply (indexZ q54A q54B w).mpr
    change X *ᵥ (w ∘ e) = 0 ∧ (w ∘ e) ∉ rowSpace Z
    rw [he]
    exact (characterize a).mpr ⟨hA,hL⟩
  exact hmin w (by rw [show weight w = weight a from weight_equiv e.symm a, ← hzW]; exact hal) hw

end BBCode
