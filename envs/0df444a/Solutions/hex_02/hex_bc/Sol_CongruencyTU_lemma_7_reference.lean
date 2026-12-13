-- Prove2me | solution 1 for CongruencyTU.lemma_7_reference
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-12-13T08:33:56.037496+00:00
-- url     : https://prove2.me/submissions/c899edab-6baa-4292-bca2-e187b5e1ac61

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_c0.hex_a5.Def_CongruencyTU_Appendable
import Definitions.hex_8f.hex_c5.Def_CongruencyTU_Lemma7Flat

open Matrix CongruencyTU CongruencyTURam.M01F

section -- Lean/Proofs/M04_Signing.lean
/-! A parity form of column signing for a totally unimodular matrix.
Eliminate a column participating in an even row. If there is no such
pivot, an arbitrary odd column can be removed and reinserted with sign +1. -/
namespace CongruencyTUProof
open Matrix
set_option autoImplicit false

variable {I J : Type*}

def Small (z : ℤ) : Prop := -1 ≤ z ∧ z ≤ 1

theorem small_of_sign {z : ℤ} (h : z ∈ Set.range (SignType.cast : SignType → ℤ)) :
    Small z := by
  obtain ⟨s,rfl⟩ := h
  cases s <;> unfold Small <;> decide

theorem sign_of_small {z : ℤ} (h : Small z) :
    z ∈ Set.range (SignType.cast : SignType → ℤ) := by
  have : z = -1 ∨ z = 0 ∨ z = 1 := by unfold Small at h; omega
  exact this.elim (fun e => ⟨.neg,e.symm⟩) fun h' =>
    h'.elim (fun e => ⟨.zero,e.symm⟩) (fun e => ⟨.pos,e.symm⟩)

variable {A : Matrix I J ℤ} {i : I} {j : J}

theorem pivot_unit (tu : A.IsTotallyUnimodular) (nz : A i j ≠ 0) :
    A i j = -1 ∨ A i j = 1 := by
  obtain ⟨hl,hu⟩ := small_of_sign (tu.apply i j)
  omega

/-- Schur complement with the newly zero row and column left in place.
Keeping the index types fixed lets us induct on the odd support. -/
def eliminate (A : Matrix I J ℤ) (i : I) (j : J) : Matrix I J ℤ :=
  A - A i j • vecMulVec (A.col j) (A i)

theorem eliminate_tu (tu : A.IsTotallyUnimodular) (nz : A i j ≠ 0) :
    (eliminate A i j).IsTotallyUnimodular := by
  refine (isTotallyUnimodular_iff _).mpr fun n f g => ?_
  let D : Matrix (Fin 1) (Fin 1) ℤ := of fun _ _ => A i j
  let B : Matrix (Fin n) (Fin 1) ℤ := of fun k _ => A (f k) j
  let C : Matrix (Fin 1) (Fin n) ℤ := of fun _ k => A i (g k)
  have hs : A i j * A i j = 1 := (pivot_unit tu nz).elim
    (fun e => by rw [e]; decide) (fun e => by rw [e]; decide)
  have hD : D * D = 1 := Matrix.ext fun u v => by
    simpa [Matrix.mul_apply, D, Matrix.one_apply, Subsingleton.elim u v] using hs
  let _ : Invertible D := ⟨D,hD,hD⟩
  have hm := (isTotallyUnimodular_iff_fintype A).mp tu (Fin n ⊕ Fin 1)
    (Sum.elim f (fun _ => i)) (Sum.elim g (fun _ => j))
  have block : A.submatrix (Sum.elim f (fun _ : Fin 1 => i)) (Sum.elim g (fun _ : Fin 1 => j)) =
      fromBlocks (A.submatrix f g) B C D :=
    Matrix.ext fun x y => by cases x <;> cases y <;> rfl
  rw [block, det_fromBlocks₂₂, invOf_eq_right_inv hD, det_fin_one] at hm
  have schur : (eliminate A i j).submatrix f g = A.submatrix f g - B * D * C :=
    Matrix.ext fun x y => by simp [eliminate, submatrix_apply, vecMulVec, B, D, C,
      Matrix.mul_apply, Matrix.col, mul_comm, mul_left_comm]
  rw [← schur, show D 0 0 = A i j from rfl] at hm
  obtain ⟨t,ht⟩ := tu.apply i j
  obtain ⟨s,hsg⟩ := hm
  exact ⟨t*s,by rw [SignType.coe_mul, ht, hsg, ← mul_assoc, hs, one_mul]⟩

section
variable [Fintype J] [DecidableEq J]

/-- Changing just the pivot variable implements elimination on every row. -/
theorem eliminate_mul (A : Matrix I J ℤ) (i : I) (j : J) (v : J → ℤ) :
    eliminate A i j *ᵥ v =
      A *ᵥ (v - Pi.single j (A i j * (A *ᵥ v) i)) := by
  simp only [eliminate, sub_mulVec, smul_mulVec, vecMulVec_mulVec, mulVec_sub,
    mulVec_single]
  exact congrArg (A *ᵥ v - ·) (funext fun k =>
    (show A i j * (A k j * (A *ᵥ v) i) = A k j * (A i j * (A *ᵥ v) i)
      from mul_left_comm _ _ _))

omit [Fintype J] [DecidableEq J] in
theorem parity_decompose {z w : J → ℤ} (h : ∀ j, w j % 2 = z j % 2) :
    ∃ x : J → ℤ, z - w = (2 : ℤ) • x := by
  refine ⟨fun j => (z j - w j) / 2, funext fun j => ?_⟩
  change z j - w j = 2 * ((z j - w j) / 2)
  specialize h j
  omega

omit [DecidableEq J] in
theorem dot_congr_two {z w : J → ℤ} (h : ∀ j, w j % 2 = z j % 2) (row : J → ℤ) :
    (row ⬝ᵥ w) % 2 = (row ⬝ᵥ z) % 2 := by
  obtain ⟨x,hx⟩ := parity_decompose h
  have e := congrArg (dotProduct row) hx
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at e
  omega

theorem drop_parity (A : Matrix I J ℤ) {z w : J → ℤ}
    (h : ∀ l, w l % 2 = (z - Pi.single j 1 : J → ℤ) l % 2) (i : I) :
    (A *ᵥ w) i % 2 = ((A *ᵥ z) i - A i j) % 2 := by
  have he : (A *ᵥ w) i % 2 = (A *ᵥ (z - Pi.single j 1)) i % 2 := dot_congr_two h (A i)
  rwa [mulVec_sub, mulVec_single_one] at he

omit [Fintype J] in
theorem restore_parity {z w : J → ℤ}
    (h : ∀ l, w l % 2 = (z - Pi.single j 1 : J → ℤ) l % 2)
    {t : ℤ} (ht : t % 2 = 1) (l : J) :
    (w - Pi.single j t : J → ℤ) l % 2 = z l % 2 := by
  specialize h l
  by_cases e : l = j <;> simp [e] at h ⊢ <;> omega

/-- A representative of the prescribed coordinate parities with every
row evaluation between -1 and 1. No bound on w itself is needed here. -/
def Signable (A : Matrix I J ℤ) (z : J → ℤ) : Prop :=
  ∃ w : J → ℤ, (∀ l, w l % 2 = z l % 2) ∧ ∀ i, Small ((A *ᵥ w) i)

theorem restore_pivot (tu : A.IsTotallyUnimodular) {z : J → ℤ}
    (even : (A *ᵥ z) i % 2 = 0) (nz : A i j ≠ 0)
    (ih : Signable (eliminate A i j) (z - Pi.single j 1)) :
    Signable A z := by
  obtain ⟨w, hw, hs⟩ := ih
  rw [eliminate_mul] at hs
  refine ⟨_,restore_parity hw ?_,hs⟩
  have e := drop_parity A hw i
  rcases pivot_unit tu nz with h | h <;> rw [h] at e ⊢ <;> omega

theorem restore_odd (tu : A.IsTotallyUnimodular) {z : J → ℤ}
    (noPivot : ¬∃ i, (A *ᵥ z) i % 2 = 0 ∧ A i j ≠ 0)
    (ih : Signable A (z - Pi.single j 1)) :
    Signable A z := by
  obtain ⟨w, hw, hs⟩ := ih
  refine ⟨_,restore_parity hw (t := 1) rfl,fun i => ?_⟩
  rw [mulVec_sub,mulVec_single_one,Pi.sub_apply,Matrix.col_apply]
  suffices ∀ x y a : ℤ, (-1 ≤ x ∧ x ≤ 1) → (-1 ≤ a ∧ a ≤ 1) →
      x % 2 = (y-a) % 2 → (y % 2 = 0 → a = 0) → -1 ≤ x-a ∧ x-a ≤ 1 from
    this _ _ _ (hs i) (small_of_sign (tu.apply i j)) (drop_parity A hw i)
      (fun he => Classical.byContradiction fun hn => noPivot ⟨i,he,hn⟩)
  omega

theorem signable_on (tu : A.IsTotallyUnimodular) (z : J → ℤ)
    (S : Finset J) (supp : ∀ l ∉ S, z l % 2 = 0) : Signable A z := by
  induction S using Finset.induction_on generalizing A z
  case insert j S _ ih =>
    by_cases hj : z j % 2 = 0
    · exact ih tu z fun l hl => if h : l = j then h.symm ▸ hj else
        supp l (by simp [h,hl])
    have hdec : ∀ l ∉ S, (z - Pi.single j 1 : J → ℤ) l % 2 = 0 :=
      fun l hl => if h : l = j then by simp [h]; omega
      else by simpa [h] using supp l (by simp [h,hl])
    exact Classical.byCases (p := ∃ i, (A *ᵥ z) i % 2 = 0 ∧ A i j ≠ 0)
      (fun h => h.elim fun _ e =>
        restore_pivot tu e.1 e.2 (ih (eliminate_tu tu e.2) _ hdec))
      (fun h => restore_odd tu h (ih tu _ hdec))
  exact ⟨0,fun l => (supp l (Finset.notMem_empty l)).symm,
    by simp [Small]⟩

theorem signable (tu : A.IsTotallyUnimodular) (z : J → ℤ) :
    Signable A z := signable_on tu z .univ (fun l h => (h (Finset.mem_univ l)).elim)

/-- The column form of Ghouila-Houri, for an arbitrary parity vector rather
than an explicit subset of columns. Appending the identity bounds each sign. -/
theorem column_signing (tu : A.IsTotallyUnimodular) (z : J → ℤ) :
    ∃ w : J → ℤ, (∀ l, w l % 2 = z l % 2) ∧ (∀ l, Small (w l)) ∧ ∀ i, Small ((A *ᵥ w) i) := by
  obtain ⟨w, hw, hs⟩ := signable tu.fromRows_one z
  rw [fromRows_mulVec,one_mulVec] at hs
  exact ⟨w, hw, fun l => hs (.inr l), fun k => hs (.inl k)⟩

end
end CongruencyTUProof
end -- M04_Signing.lean


section -- Lean/Proofs/M01_Core.lean
/-!
M01: deterministic conformal decomposition by face-reducing elimination.

UNCOMPILED PROOF CANDIDATE. The pinned Lean executable was unavailable in
 the generation environment. See M01_PROOF_AND_RAM.txt for the mathematical
 proof and m01_reference.py for independently executed tests.

We replace the extreme-ray LP in the paper by a signed-column search.
Every emitted nonzero ray allows one permanent pivot of the outer tableau;
therefore no separate Caratheodory reduction is necessary.
-/

namespace CongruencyTUProof.M01
open Matrix CongruencyTU
open scoped BigOperators

abbrev Rows (k n : ℕ) := Fin k ⊕ Fin n
abbrev Tab (k n : ℕ) := Matrix (Rows k n) (Fin n) ℤ
abbrev Vec (n : ℕ) := Fin n → ℤ
abbrev Image (k n : ℕ) := Rows k n → ℤ

-- All declarations in this section are executable; no classical choices.
def base {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) : Tab k n :=
  fromRows T (1 : Matrix (Fin n) (Fin n) ℤ)

def coords {k n : ℕ} (a : Image k n) : Vec n := fun j => a (.inr j)

def columns (n : ℕ) : List (Fin n) := List.ofFn id

def rows (k n : ℕ) : List (Rows k n) :=
  (columns k).map Sum.inl ++ (columns n).map Sum.inr

def mag (z : ℤ) : ℤ := if z < 0 then -z else z

def sgn (z : ℤ) : ℤ := if z < 0 then -1 else 1

/-- `Fits a b`: a is zero or has the same strict sign as b. -/
def Fits (a b : ℤ) : Prop := a = 0 ∨ (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)

instance (a b : ℤ) : Decidable (Fits a b) :=
  inferInstanceAs (Decidable (a = 0 ∨ (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)))

/-- Deterministic minimum, with ties going to the first element in the list.
    Recursion is only on a list of dimension-bounded length. -/
def pick {α : Type*} (ok : α → Bool) (weight : α → ℤ) : List α → Option α
  | [] => none
  | a :: xs =>
    let b := pick ok weight xs
    if ok a then
      match b with
      | none => some a
      | some c => if weight a ≤ weight c then some a else some c
    else b

def live {k n : ℕ} (M : Tab k n) (j : Fin n) : Prop := M (.inr j) j = 1
instance {k n : ℕ} (M : Tab k n) (j : Fin n) : Decidable (live M j) :=
  inferInstanceAs (Decidable (M (.inr j) j = 1))

def selectCol {k n : ℕ} (M : Tab k n) (u : Vec n) : Option (Fin n) :=
  pick (fun j => decide (live M j ∧ u j ≠ 0)) (fun _ => 0) (columns n)

def signedCol {k n : ℕ} (M : Tab k n) (u : Vec n) (j : Fin n) : Image k n :=
  sgn (u j) • M.col j

def conflict {k n : ℕ} (a w : Image k n) : Option (Rows k n) :=
  pick (fun i => decide (¬ Fits (a i) (w i))) (fun i => mag (w i)) (rows k n)

def hit {k n : ℕ} (a w : Image k n) : Option (Rows k n) :=
  pick (fun i => decide (a i ≠ 0)) (fun i => mag (w i)) (rows k n)

def pivotCol {k n : ℕ} (M : Tab k n) (i : Rows k n) : Option (Fin n) :=
  pick (fun j => decide (M i j ≠ 0)) (fun _ => 0) (columns n)

/-- Search for one conformal signed tableau column. u stays fixed.
    Each unsuccessful round eliminates one live column. -/
def ray {k n : ℕ} : ℕ → Tab k n → Vec n → Image k n
  | 0, _, _ => 0
  | fuel + 1, M, u =>
    match selectCol M u with
    | none => 0
    | some j =>
      let a := signedCol M u j
      match conflict a (M *ᵥ u) with
      | none => a
      | some i => ray fuel (eliminate M i j) u

structure State (k n : ℕ) where
  tab : Tab k n
  res : Vec n

abbrev Piece (n : ℕ) := Vec n × ℕ

def step {k n : ℕ} (s : State k n) : State k n × Piece n :=
  let w := s.tab *ᵥ s.res
  let a := ray n s.tab s.res
  match hit a w with
  | none => (s, (0, 0))
  | some i =>
    let h := (mag (w i)).toNat
    let c := coords a
    let r := s.res - (h : ℤ) • c
    let M := match pivotCol s.tab i with
      | none => s.tab
      | some j => eliminate s.tab i j
    (⟨M, r⟩, (c, h))

/-- Structurally recursive output loop. On the RAM use a fixed n-slot output
    array and write the head piece at the current iteration index. -/
def run {k n : ℕ} : (fuel : ℕ) → State k n → Fin fuel → Piece n
  | 0, _ => Fin.elim0
  | fuel + 1, s =>
    let p := step s
    Fin.cons p.2 (run fuel p.1)

def decomp {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (x₀ y : Vec n) :
    (Fin n → Vec n) × (Fin n → ℕ) :=
  let o := run n ⟨base T, y - x₀⟩
  (fun i => (o i).1, fun i => (o i).2)

/-! Proof-only section. Classical reasoning here does not affect executable defs. -/
section Proofs
variable {k n : ℕ}

private theorem mem_columns (j : Fin n) : j ∈ columns n := by
  simp [columns]

private theorem mem_rows (i : Rows k n) : i ∈ rows k n := by
  cases i <;> simp [rows, columns]

/-- One scan invariant covers every selection loop. -/
theorem pick_spec {α : Type*} (ok : α → Bool) (w : α → ℤ) (xs : List α) :
    match pick ok w xs with
    | none => ∀ a ∈ xs, ok a = false
    | some b => b ∈ xs ∧ ok b = true ∧ ∀ a ∈ xs, ok a = true → w b ≤ w a := by
  classical
  induction xs with
  | nil => simp [pick]
  | cons a xs ih =>
    cases h : pick ok w xs with
    | none =>
      have ih' : ∀ x ∈ xs, ok x = false := by simpa only [h] using ih
      cases ha : ok a with
      | false =>
        simp only [pick, h, ha, Bool.false_eq_true, if_false]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact ih' x hx
      | true =>
        simp only [pick, h, ha, if_true]
        refine ⟨by simp, by simp [ha], ?_⟩
        intro x hx hxok
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · have := ih' x hx
          simp [hxok] at this
    | some b =>
      have ih' : b ∈ xs ∧ ok b = true ∧ ∀ x ∈ xs, ok x = true → w b ≤ w x := by
        simpa only [h] using ih
      have hb : b ∈ a :: xs := List.mem_cons_of_mem _ ih'.1
      cases ha : ok a with
      | false =>
        simp only [pick, h, ha, Bool.false_eq_true, if_false]
        refine ⟨hb, ih'.2.1, ?_⟩
        intro x hx hxok
        rcases List.mem_cons.mp hx with rfl | hx
        · simp [ha] at hxok
        · exact ih'.2.2 x hx hxok
      | true =>
        by_cases hab : w a ≤ w b
        · simp only [pick, h, ha, if_true, hab]
          refine ⟨by simp, by simp [ha], ?_⟩
          intro x hx hxok
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          · exact hab.trans (ih'.2.2 x hx hxok)
        · simp only [pick, h, ha, if_true, hab, if_false]
          refine ⟨hb, ih'.2.1, ?_⟩
          intro x hx hxok
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · exact ih'.2.2 x hx hxok

private theorem pick_none {α : Type*} {ok : α → Bool} {w : α → ℤ} {xs : List α}
    (h : pick ok w xs = none) : ∀ a ∈ xs, ok a = false := by
  simpa only [h] using pick_spec ok w xs

private theorem pick_some {α : Type*} {ok : α → Bool} {w : α → ℤ} {xs : List α}
    {b : α} (h : pick ok w xs = some b) :
    ok b = true ∧ ∀ a ∈ xs, ok a = true → w b ≤ w a := by
  have hs := pick_spec ok w xs
  rw [h] at hs
  exact hs.2

private theorem mag_nonneg (z : ℤ) : 0 ≤ mag z := by
  unfold mag
  split <;> omega

private theorem mag_toNat (z : ℤ) : ((mag z).toNat : ℤ) = mag z :=
  Int.toNat_of_nonneg (mag_nonneg z)

private theorem sgn_unit (z : ℤ) : sgn z = -1 ∨ sgn z = 1 := by
  unfold sgn
  split <;> simp

private theorem small_cases {z : ℤ} (h : Small z) : z = -1 ∨ z = 0 ∨ z = 1 := by
  unfold Small at h
  omega

private theorem fits_trans {a b c : ℤ} (h : Fits a b) (h' : Fits b c) : Fits a c := by
  unfold Fits at *
  omega

private theorem signed_small {a s : ℤ} (ha : Small a) (hs : s = -1 ∨ s = 1) :
    Small (s * a) := by
  rcases hs with rfl | rfl <;> simp [Small] at * <;> omega

private theorem conflict_nonzero {a w : ℤ} (h : ¬ Fits a w) : a ≠ 0 := by
  intro ha
  exact h (Or.inl ha)

private theorem inner_scalar {a w h : ℤ} (ha : Small a) (hh : 0 ≤ h)
    (hm : ¬ Fits a w → h ≤ mag w) : Fits (w + h * a) w := by
  by_cases hf : Fits a w
  · unfold Fits at *; rcases small_cases ha with rfl | rfl | rfl <;> omega
  · have hm := hm hf
    unfold Fits mag at *
    rcases small_cases ha with rfl | rfl | rfl <;> split_ifs at hm <;> omega

private theorem inner_coeff {s p w : ℤ} (hs : s = -1 ∨ s = 1) (hp : Small p)
    (hc : ¬ Fits (s*p) w) : -(p*w) = mag w * s := by
  unfold Fits mag at *
  rcases hs with rfl | rfl <;>
    rcases small_cases hp with rfl | rfl | rfl <;> split_ifs <;> omega

private theorem outer_scalar {a w h : ℤ} (ha : Small a) (hf : Fits a w)
    (hh : 0 ≤ h) (hm : a ≠ 0 → h ≤ mag w) :
    Fits (w - h*a) w ∧ mag (w - h*a) ≤ mag w := by
  by_cases h0 : a = 0
  · subst h0; unfold Fits mag; simp; omega
  · have hm := hm h0
    unfold Fits mag at *
    rcases small_cases ha with rfl | rfl | rfl
    · rcases hf with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · omega
      · rw [if_pos h2] at hm; constructor
        · omega
        · split_ifs <;> omega
    · exact absurd rfl h0
    · rcases hf with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · rw [if_neg (by omega)] at hm; constructor
        · omega
        · split_ifs <;> omega
      · omega

private theorem outer_hit {a w : ℤ} (ha : Small a) (hf : Fits a w) (hn : a ≠ 0) :
    w - mag w * a = 0 := by
  unfold Fits mag at *
  rcases small_cases ha with rfl | rfl | rfl <;> split_ifs <;> omega

private theorem pivot_entry {I J : Type*} (M : Matrix I J ℤ) (i : I) (j : J)
    (r : I) (l : J) :
    eliminate M i j r l = M r l - M i j * M r j * M i l := by
  simp [eliminate, vecMulVec, Matrix.col, mul_assoc]

private theorem pivot_eval (M : Tab k n) (i : Rows k n) (j : Fin n) (u : Vec n) :
    eliminate M i j *ᵥ u = M *ᵥ u - (M i j * (M *ᵥ u) i) • M.col j := by
  ext r
  change (∑ l, eliminate M i j r l * u l) =
    (∑ l, M r l * u l) - (M i j * (∑ l, M i l * u l)) * M r j
  calc
    _ = ∑ l, (M r l * u l - (M i j * M r j) * (M i l * u l)) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [pivot_entry]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring

/-- Each column is either identically zero, or its identity row is e_j. -/
def Shape (M : Tab k n) : Prop :=
  ∀ j, (∀ r, M r j = 0) ∨ (∀ l, M (.inr j) l = if l = j then 1 else 0)

private theorem dead_col {M : Tab k n} (hs : Shape M) {j : Fin n} (hj : ¬ live M j) :
    ∀ r, M r j = 0 := by
  rcases hs j with h | h
  · exact h
  · exact False.elim (hj (by simpa [live] using h j))

private theorem live_row {M : Tab k n} (hs : Shape M) {j : Fin n} (hj : live M j) :
    ∀ l, M (.inr j) l = if l = j then 1 else 0 := by
  rcases hs j with h | h
  · have := h (.inr j)
    unfold live at hj
    omega
  · exact h

private theorem live_of_nonzero {M : Tab k n} (hs : Shape M) {i : Rows k n}
    {j : Fin n} (h : M i j ≠ 0) : live M j := by
  by_contra hn
  exact h (dead_col hs hn i)

private theorem live_eval {M : Tab k n} (hs : Shape M) {j : Fin n} (hj : live M j)
    (u : Vec n) : (M *ᵥ u) (.inr j) = u j := by
  change (∑ l, M (.inr j) l * u l) = u j
  simp_rw [live_row hs hj]
  simp

private theorem zero_eval {M : Tab k n} (hs : Shape M) (u : Vec n)
    (h : ∀ j, live M j → u j = 0) : M *ᵥ u = 0 := by
  ext i
  change (∑ j, M i j * u j) = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : live M j
  · simp [h j hj]
  · simp [dead_col hs hj i]

private theorem pivot_shape {M : Tab k n} (hs : Shape M) (tu : M.IsTotallyUnimodular)
    {i : Rows k n} {j : Fin n} (hn : M i j ≠ 0) : Shape (eliminate M i j) := by
  have hp := pivot_unit tu hn
  intro l
  by_cases hl : l = j
  · subst l
    left
    intro r
    rw [pivot_entry]
    rcases hp with h | h <;> rw [h] <;> ring
  · rcases hs l with h | h
    · left
      intro r
      rw [pivot_entry, h r, h i]
      ring
    · right
      intro q
      rw [pivot_entry, h q, h j]
      simp [Ne.symm hl]

private theorem pivot_live {M : Tab k n} (hs : Shape M) (tu : M.IsTotallyUnimodular)
    {i : Rows k n} {j : Fin n} (hn : M i j ≠ 0) (l : Fin n) :
    live (eliminate M i j) l ↔ live M l ∧ l ≠ j := by
  by_cases hl : l = j
  · subst l
    have hz : eliminate M i j (.inr j) j = 0 := by
      rw [pivot_entry]
      rcases pivot_unit tu hn with h | h <;> rw [h] <;> ring
    simp [live, hz]
  · by_cases h : live M l
    · have hrow := live_row hs h j
      have hd : M (.inr l) l = 1 := h
      simp [Ne.symm hl] at hrow
      simp [live, pivot_entry, hrow, hd, hl]
    · have hz := dead_col hs h
      simp [live, pivot_entry, hz, hl]

def liveSet (M : Tab k n) : Finset (Fin n) := Finset.univ.filter (live M)
def count (M : Tab k n) : ℕ := (liveSet M).card

private theorem count_le (M : Tab k n) : count M ≤ n := by
  unfold count liveSet
  simpa using (Finset.card_filter_le (s := (Finset.univ : Finset (Fin n))) (p := live M))

private theorem count_pivot {M : Tab k n} (hs : Shape M) (tu : M.IsTotallyUnimodular)
    {i : Rows k n} {j : Fin n} (hn : M i j ≠ 0) :
    count (eliminate M i j) + 1 = count M := by
  have he : liveSet (eliminate M i j) = (liveSet M).erase j := by
    ext l
    simp [liveSet, pivot_live hs tu hn l, and_comm]
  have hj : j ∈ liveSet M := by simp [liveSet, live_of_nonzero hs hn]
  unfold count
  rw [he]
  exact Finset.card_erase_add_one hj

private theorem count_zero {M : Tab k n} (hs : Shape M) (hc : count M = 0) (u : Vec n) :
    M *ᵥ u = 0 := by
  apply zero_eval hs
  intro j hj
  have hm : j ∈ liveSet M := by simp [liveSet, hj]
  have hp := Finset.card_pos.mpr ⟨j, hm⟩
  unfold count at hc
  omega

/-- A column of M is represented by its identity-row projection through Q. -/
def Lift (Q M : Tab k n) : Prop := ∀ j, Q *ᵥ coords (M.col j) = M.col j

private theorem coords_sub (a b : Image k n) : coords (a-b) = coords a - coords b := rfl
private theorem coords_smul (t : ℤ) (a : Image k n) : coords (t • a) = t • coords a := rfl

private theorem lift_self {M : Tab k n} (hs : Shape M) : Lift M M := by
  intro j
  ext r
  change (∑ l, M r l * M (.inr l) j) = M r j
  rw [Finset.sum_eq_single j]
  · by_cases hj : live M j
    · have h := live_row hs hj j
      simp at h
      simp [h]
    · simp [dead_col hs hj r]
  · intro l _ hl
    by_cases h : live M l
    · simp [live_row hs h j, Ne.symm hl]
    · simp [dead_col hs h r]
  · simp

private theorem pivot_column (M : Tab k n) (i : Rows k n) (j l : Fin n) :
    (eliminate M i j).col l = M.col l - (M i j * M i l) • M.col j := by
  ext r
  simp [pivot_entry, Matrix.col_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem lift_pivot {Q M : Tab k n} (h : Lift Q M) (i : Rows k n) (j : Fin n) :
    Lift Q (eliminate M i j) := by
  intro l
  rw [pivot_column, coords_sub, coords_smul, mulVec_sub, mulVec_smul, h l, h j]

/-- Extend the current tableau by a ghost row: its j-entry is d dot the
    original-coordinate projection of column j. The algorithm never stores d. -/
def extend (M : Tab k n) (d : Vec n) : Matrix (Fin 1 ⊕ Rows k n) (Fin n) ℤ :=
  fromRows (replicateRow (Fin 1) (fun j => d ⬝ᵥ coords (M.col j))) M

def Safe (T : Matrix (Fin k) (Fin n) ℤ) (M : Tab k n) : Prop :=
  ∀ d, IsTUAppendable T d → (extend M d).IsTotallyUnimodular

private theorem extend_pivot (M : Tab k n) (d : Vec n) (i : Rows k n) (j : Fin n) :
    extend (eliminate M i j) d = eliminate (extend M d) (.inr i) j := by
  ext r l
  rw [pivot_entry (extend M d)]
  cases r with
  | inl r =>
    change d ⬝ᵥ coords ((eliminate M i j).col l) =
      (d ⬝ᵥ coords (M.col l)) - M i j * (d ⬝ᵥ coords (M.col j)) * M i l
    rw [pivot_column, coords_sub, coords_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  | inr r => exact pivot_entry M i j r l

private theorem safe_pivot {T : Matrix (Fin k) (Fin n) ℤ} {M : Tab k n}
    (h : Safe T M) {i : Rows k n} {j : Fin n} (hn : M i j ≠ 0) :
    Safe T (eliminate M i j) := by
  intro d hd
  rw [extend_pivot]
  apply eliminate_tu (h d hd)
  exact hn

structure Good (T : Matrix (Fin k) (Fin n) ℤ) (M : Tab k n) : Prop where
  tu : M.IsTotallyUnimodular
  shape : Shape M
  lift : Lift (base T) M
  safe : Safe T M

private theorem base_shape (T : Matrix (Fin k) (Fin n) ℤ) : Shape (base T) := by
  intro j
  right
  intro l
  simp [base, Matrix.one_apply, eq_comm]

private theorem base_coords_col (T : Matrix (Fin k) (Fin n) ℤ) (j : Fin n) :
    coords ((base T).col j) = Pi.single j 1 := by
  ext l
  simp [coords, base, Matrix.col_apply, Matrix.one_apply, Pi.single_apply, eq_comm]

private theorem base_safe (T : Matrix (Fin k) (Fin n) ℤ) : Safe T (base T) := by
  intro d hd
  unfold IsTUAppendable at hd
  let f : Fin 1 ⊕ Rows k n → (Fin 1 ⊕ Fin k) ⊕ Fin n :=
    fun r => match r with
      | .inl a => .inl (.inl a)
      | .inr (.inl a) => .inl (.inr a)
      | .inr (.inr a) => .inr a
  have htu := hd.fromRows_one.submatrix f id
  convert htu using 1
  ext r j
  cases r with
  | inl a => simp [extend, f, base_coords_col]
  | inr a => cases a <;> rfl

private theorem good_base (T : Matrix (Fin k) (Fin n) ℤ) (ht : T.IsTotallyUnimodular) :
    Good T (base T) := ⟨ht.fromRows_one, base_shape T, lift_self (base_shape T), base_safe T⟩

private theorem good_pivot {T : Matrix (Fin k) (Fin n) ℤ} {M : Tab k n}
    (h : Good T M) {i : Rows k n} {j : Fin n} (hn : M i j ≠ 0) :
    Good T (eliminate M i j) :=
  ⟨eliminate_tu h.tu hn, pivot_shape h.shape h.tu hn, lift_pivot h.lift i j, safe_pivot h.safe hn⟩

private theorem signed_elementary {T : Matrix (Fin k) (Fin n) ℤ} {M : Tab k n}
    (h : Good T M) (u : Vec n) (j : Fin n) : IsElementary T (coords (signedCol M u j)) := by
  intro d hd
  have he := small_of_sign ((h.safe d hd).apply (Sum.inl (0 : Fin 1)) j)
  change Small (d ⬝ᵥ coords (M.col j)) at he
  have he' := signed_small he (sgn_unit (u j))
  rw [signedCol, coords_smul, dotProduct_smul, smul_eq_mul]
  exact small_cases he'

private theorem elementary_zero (T : Matrix (Fin k) (Fin n) ℤ) : IsElementary T 0 := by
  intro d hd
  simp

private theorem signed_lift {Q M : Tab k n} (h : Lift Q M) (u : Vec n) (j : Fin n) :
    Q *ᵥ coords (signedCol M u j) = signedCol M u j := by
  rw [signedCol, coords_smul, mulVec_smul, h j]

private theorem signed_small_entry {M : Tab k n} (ht : M.IsTotallyUnimodular)
    (u : Vec n) (j : Fin n) (i : Rows k n) : Small (signedCol M u j i) :=
  signed_small (small_of_sign (ht.apply i j)) (sgn_unit (u j))

private theorem select_none {M : Tab k n} {u : Vec n} (hs : Shape M)
    (h : selectCol M u = none) : M *ᵥ u = 0 := by
  apply zero_eval hs
  intro j hj
  have hz := pick_none h j (mem_columns j)
  simpa [hj] using hz

private theorem select_some {M : Tab k n} {u : Vec n} {j : Fin n}
    (h : selectCol M u = some j) : live M j ∧ u j ≠ 0 := by
  simpa using (pick_some h).1

private theorem conflict_none {a w : Image k n} (h : conflict a w = none) :
    ∀ i, Fits (a i) (w i) := by
  intro i
  have hi := pick_none h i (mem_rows i)
  simpa using hi

private theorem conflict_some {a w : Image k n} {i : Rows k n}
    (h : conflict a w = some i) : ¬ Fits (a i) (w i) ∧
      ∀ l, ¬ Fits (a l) (w l) → mag (w i) ≤ mag (w l) := by
  have hs := pick_some h
  refine ⟨by simpa using hs.1, ?_⟩
  intro l hl
  exact hs.2 l (mem_rows l) (by simp [hl])

private theorem hit_none {a w : Image k n} (h : hit a w = none) : a = 0 := by
  ext i
  have hi := pick_none h i (mem_rows i)
  simpa using hi

private theorem hit_some {a w : Image k n} {i : Rows k n}
    (h : hit a w = some i) : a i ≠ 0 ∧
      ∀ l, a l ≠ 0 → mag (w i) ≤ mag (w l) := by
  have hs := pick_some h
  exact ⟨by simpa using hs.1, fun l hl => hs.2 l (mem_rows l) (by simp [hl])⟩

private theorem pivotCol_none {M : Tab k n} {i : Rows k n} (h : pivotCol M i = none) :
    ∀ j, M i j = 0 := by
  intro j
  have hj := pick_none h j (mem_columns j)
  simpa using hj

private theorem pivotCol_some {M : Tab k n} {i : Rows k n} {j : Fin n}
    (h : pivotCol M i = some j) : M i j ≠ 0 := by
  simpa using (pick_some h).1

/-- Ray-search invariant: pivoting a minimum-magnitude conflict preserves
    the old sign face, and keeps the working image nonzero. -/
private theorem conflict_pivot {M : Tab k n} (hs : Shape M) (ht : M.IsTotallyUnimodular)
    {u : Vec n} {j : Fin n} {i : Rows k n} (hj : live M j ∧ u j ≠ 0)
    (hc : conflict (signedCol M u j) (M *ᵥ u) = some i) :
    M i j ≠ 0 ∧ (eliminate M i j *ᵥ u) ≠ 0 ∧
    ∀ r, Fits ((eliminate M i j *ᵥ u) r) ((M *ᵥ u) r) := by
  let a := signedCol M u j
  let w := M *ᵥ u
  have hi := conflict_some hc
  have hn : M i j ≠ 0 := by
    intro h
    apply hi.1
    left
    simp [signedCol, h, Matrix.col_apply]
  have hcoeff : -(M i j * w i) = mag (w i) * sgn (u j) :=
    inner_coeff (sgn_unit _) (small_of_sign (ht.apply i j)) hi.1
  have he : eliminate M i j *ᵥ u = w + mag (w i) • a := by
    rw [pivot_eval]
    ext r
    change w r - (M i j * w i) * M r j = w r + mag (w i) * (sgn (u j) * M r j)
    calc
      _ = w r + (-(M i j * w i)) * M r j := by ring
      _ = _ := by rw [hcoeff]; ring
  refine ⟨hn, ?_, ?_⟩
  · intro hz
    have h := congrFun (he.symm.trans hz) (.inr j)
    have hw : w (.inr j) = u j := live_eval hs hj.1 u
    have ha : a (.inr j) = sgn (u j) := by
      change sgn (u j) * M (.inr j) j = sgn (u j)
      rw [show M (.inr j) j = 1 from hj.1, mul_one]
    change w (.inr j) + mag (w i) * a (.inr j) = 0 at h
    rw [hw, ha] at h
    have hm := mag_nonneg (w i)
    unfold sgn at h
    split at h <;> omega
  · intro r
    rw [he]
    exact inner_scalar (signed_small_entry ht u j r) (mag_nonneg (w i)) (hi.2 r)

structure RaySpec (T : Matrix (Fin k) (Fin n) ℤ) (M : Tab k n)
    (u : Vec n) (a : Image k n) : Prop where
  nonzero : a ≠ 0
  small : ∀ i, Small (a i)
  fits : ∀ i, Fits (a i) ((M *ᵥ u) i)
  elem : IsElementary T (coords a)
  rep : ∀ Q : Tab k n, Lift Q M → Q *ᵥ coords a = a

private theorem ray_spec {T : Matrix (Fin k) (Fin n) ℤ} (fuel : ℕ)
    (M : Tab k n) (u : Vec n) (h : Good T M) (hf : count M ≤ fuel)
    (hw : M *ᵥ u ≠ 0) : RaySpec T M u (ray fuel M u) := by
  induction fuel generalizing M with
  | zero =>
    exact False.elim (hw (count_zero h.shape (by omega) u))
  | succ fuel ih =>
    cases hc : selectCol M u with
    | none => exact False.elim (hw (select_none h.shape hc))
    | some j =>
      have hj := select_some hc
      cases hr : conflict (signedCol M u j) (M *ᵥ u) with
      | none =>
        simp only [ray, hc, hr]
        refine ⟨?_, signed_small_entry h.tu u j, conflict_none hr,
          signed_elementary h u j, fun Q hQ => signed_lift hQ u j⟩
        intro hz
        have he := congrFun hz (.inr j)
        change sgn (u j) * M (.inr j) j = 0 at he
        rw [show M (.inr j) j = 1 from hj.1, mul_one] at he
        rcases sgn_unit (u j) with hh | hh <;> omega
      | some i =>
        have hp := conflict_pivot h.shape h.tu hj hr
        have hcnt := count_pivot h.shape h.tu hp.1
        have hrec := ih (eliminate M i j) (good_pivot h hp.1) (by omega) hp.2.1
        simp only [ray, hc, hr]
        exact ⟨hrec.nonzero, hrec.small, fun r => fits_trans (hrec.fits r) (hp.2.2 r),
          hrec.elem, fun Q hQ => hrec.rep Q (lift_pivot hQ i j)⟩

private theorem ray_zero {M : Tab k n} (hs : Shape M) (fuel : ℕ) (u : Vec n)
    (hw : M *ᵥ u = 0) : ray fuel M u = 0 := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    cases hc : selectCol M u with
    | none => simp [ray, hc]
    | some j =>
      have hj := select_some hc
      have he := live_eval hs hj.1 u
      rw [hw] at he
      exact False.elim (hj.2 (by simpa using he.symm))

private theorem base_eval_inr (T : Matrix (Fin k) (Fin n) ℤ) (u : Vec n) (j : Fin n) :
    (base T *ᵥ u) (.inr j) = u j := by
  have h := live_eval (base_shape T) (j := j) (by simp [live, base, Matrix.one_apply]) u
  exact h

private theorem base_eval_inl (T : Matrix (Fin k) (Fin n) ℤ) (u : Vec n) (i : Fin k) :
    (base T *ᵥ u) (.inl i) = (T *ᵥ u) i := rfl

private theorem base_injective (T : Matrix (Fin k) (Fin n) ℤ) {u : Vec n}
    (h : base T *ᵥ u = 0) : u = 0 := by
  ext j
  have he := congrFun h (.inr j)
  rwa [base_eval_inr] at he

/-- Outer-state invariant: M encodes all permanent pivots and still evaluates
    the current residual exactly as the original augmented matrix. -/
def Inv (T : Matrix (Fin k) (Fin n) ℤ) (s : State k n) : Prop :=
  Good T s.tab ∧ s.tab *ᵥ s.res = base T *ᵥ s.res

structure StepSpec (T : Matrix (Fin k) (Fin n) ℤ) (s : State k n)
    (out : State k n × Piece n) : Prop where
  inv : Inv T out.1
  decompose : s.res = (out.2.2 : ℤ) • out.2.1 + out.1.res
  elem : IsElementary T out.2.1
  fits : ∀ i, Fits ((base T *ᵥ out.2.1) i) ((base T *ᵥ s.res) i)
  residualFits : ∀ i, Fits ((base T *ᵥ out.1.res) i) ((base T *ᵥ s.res) i)
  residualMag : ∀ i, mag ((base T *ᵥ out.1.res) i) ≤ mag ((base T *ᵥ s.res) i)
  progress : out.1.res = 0 ∨ count out.1.tab + 1 = count s.tab

private theorem step_spec {T : Matrix (Fin k) (Fin n) ℤ} (s : State k n)
    (hs : Inv T s) : StepSpec T s (step s) := by
  let w := s.tab *ᵥ s.res
  let a := ray n s.tab s.res
  have hgood := hs.1
  by_cases hz : w = 0
  · have ha : a = 0 := ray_zero hgood.shape n s.res hz
    have hr : s.res = 0 := base_injective T (hs.2.symm.trans hz)
    cases hh : hit a w with
    | none =>
      have hh' : hit (ray n s.tab s.res) (s.tab *ᵥ s.res) = none := hh
      simp only [step, hh']
      exact ⟨hs, by simp, elementary_zero T, by simp [Fits], by simp [hr, Fits],
        fun _ => le_rfl, Or.inl hr⟩
    | some i => exact False.elim ((hit_some hh).1 (by simp [ha]))
  · have ha := ray_spec n s.tab s.res hgood (count_le _) hz
    have hA := ha.rep (base T) hgood.lift
    have hM := ha.rep s.tab (lift_self hgood.shape)
    cases hh : hit a w with
    | none => exact False.elim (ha.nonzero (hit_none hh))
    | some i =>
      have hi := hit_some hh
      let h := (mag (w i)).toNat
      let c := coords a
      let r := s.res - (h : ℤ) • c
      have hcast : (h : ℤ) = mag (w i) := mag_toNat _
      have hresA : base T *ᵥ r = w - (h : ℤ) • a := by
        change base T *ᵥ (s.res - (h : ℤ) • coords a) = _
        rw [mulVec_sub, mulVec_smul, hA, ← hs.2]
      have hresM : s.tab *ᵥ r = w - (h : ℤ) • a := by
        change s.tab *ᵥ (s.res - (h : ℤ) • coords a) = _
        rw [mulVec_sub, mulVec_smul, hM]
      have hzero : (s.tab *ᵥ r) i = 0 := by
        rw [hresM]
        change w i - (h : ℤ) * a i = 0
        rw [hcast]
        exact outer_hit (ha.small i) (ha.fits i) hi.1
      have hbounds : ∀ l, Fits ((base T *ᵥ r) l) (w l) ∧
          mag ((base T *ᵥ r) l) ≤ mag (w l) := by
        intro l
        rw [hresA]
        change Fits (w l - (h : ℤ)*a l) (w l) ∧ mag (w l - (h : ℤ)*a l) ≤ mag (w l)
        rw [hcast]
        exact outer_scalar (ha.small l) (ha.fits l) (mag_nonneg _) (hi.2 l)
      cases hp : pivotCol s.tab i with
      | none =>
        have hrow := pivotCol_none hp
        have he := congrFun hM i
        change (∑ j, s.tab i j * c j) = a i at he
        simp [hrow] at he
        exact False.elim (hi.1 he.symm)
      | some j =>
        have hn := pivotCol_some hp
        have he : eliminate s.tab i j *ᵥ r = s.tab *ᵥ r := by
          rw [pivot_eval, hzero]
          simp
        have hninv : Inv T ⟨eliminate s.tab i j, r⟩ :=
          ⟨good_pivot hgood hn, he.trans (hresM.trans hresA.symm)⟩
        have hh' : hit (ray n s.tab s.res) (s.tab *ᵥ s.res) = some i := hh
        simp only [step, hh', hp]
        refine ⟨hninv, ?_, ha.elem, ?_, ?_, ?_, Or.inr (count_pivot hgood.shape hgood.tu hn)⟩
        · change s.res = (h : ℤ) • c + r
          simp [r, add_comm]
        · intro l
          change Fits ((base T *ᵥ coords a) l) ((base T *ᵥ s.res) l)
          rw [hA, ← hs.2]
          exact ha.fits l
        · intro l
          rw [← hs.2]
          exact (hbounds l).1
        · intro l
          rw [← hs.2]
          exact (hbounds l).2

private theorem run_spec {T : Matrix (Fin k) (Fin n) ℤ} (fuel : ℕ) (s : State k n)
    (hs : Inv T s) (hf : s.res = 0 ∨ count s.tab ≤ fuel) :
    s.res = ∑ i, ((run fuel s i).2 : ℤ) • (run fuel s i).1 ∧
    (∀ i, IsElementary T (run fuel s i).1) ∧
    ∀ i l, Fits ((base T *ᵥ (run fuel s i).1) l) ((base T *ᵥ s.res) l) := by
  induction fuel generalizing s with
  | zero =>
    have hz : s.res = 0 := by
      rcases hf with h | h
      · exact h
      · exact base_injective T (hs.2.symm.trans (count_zero hs.1.shape (by omega) s.res))
    refine ⟨by simpa using hz, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ fuel ih =>
    let out := step s
    have hstep : StepSpec T s out := step_spec s hs
    have hf' : out.1.res = 0 ∨ count out.1.tab ≤ fuel := by
      rcases hstep.progress with h | h
      · exact Or.inl h
      · rcases hf with hz | hle
        · left
          apply base_injective T
          ext l
          have he := hstep.residualFits l
          rw [hz, mulVec_zero] at he
          change Fits ((base T *ᵥ out.1.res) l) 0 at he
          unfold Fits at he
          simp at he
          exact he
        · exact Or.inr (by omega)
    have hrec := ih out.1 hstep.inv hf'
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [run, Fin.cons_zero, Fin.cons_succ]
      exact hstep.decompose.trans (congrArg (fun r => ((out.2.2 : ℤ) • out.2.1) + r) hrec.1)
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [run, out] using hstep.elem
      · simpa [run, out] using hrec.2.1 j
    · intro i l
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [run, out] using hstep.fits l
      · simpa [run, out] using fits_trans (hrec.2.2 j l) (hstep.residualFits l)

/-- Stronger than free recombination: conformity to every row of [T; I]. -/
theorem decomp_conformal {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (x₀ y : Vec n)
    (hT : T.IsTotallyUnimodular) :
    let o := decomp T x₀ y
    y - x₀ = ∑ i, (o.2 i : ℤ) • o.1 i ∧
    (∀ i, IsElementary T (o.1 i)) ∧
    ∀ i l, Fits ((base T *ᵥ o.1 i) l) ((base T *ᵥ (y-x₀)) l) := by
  exact run_spec n ⟨base T, y-x₀⟩ ⟨good_base T hT, rfl⟩ (Or.inr (count_le _))

private theorem mulVec_sum_local {m p : ℕ} (T : Matrix (Fin k) (Fin m) ℤ)
    (S : Finset (Fin p)) (v : Fin p → Vec m) :
    T *ᵥ (∑ i ∈ S, v i) = ∑ i ∈ S, T *ᵥ v i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => simp [Finset.sum_insert, hi, mulVec_add, ih]

private theorem mulVec_lincomb {m p : ℕ} (T : Matrix (Fin k) (Fin m) ℤ)
    (c : Fin p → ℤ) (v : Fin p → Vec m) (j : Fin k) :
    (T *ᵥ (∑ i, c i • v i)) j = ∑ i, c i * (T *ᵥ v i) j := by
  rw [mulVec_sum_local, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- Canonical pure mathematical interface requested in the M01 handoff. -/
theorem decomp_correct {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ)
    (x₀ y : Vec n) (hT : T.IsTotallyUnimodular) (h₀ : T *ᵥ x₀ ≤ b) (hy : T *ᵥ y ≤ b) :
    let o := decomp T x₀ y
    y - x₀ = ∑ i, (o.2 i : ℤ) • o.1 i ∧
    (∀ i, IsElementary T (o.1 i)) ∧
    ∀ μ : Fin n → ℕ, (∀ i, μ i ≤ o.2 i) → T *ᵥ (x₀ + ∑ i, (μ i : ℤ) • o.1 i) ≤ b := by
  let o := decomp T x₀ y
  have hc := decomp_conformal T x₀ y hT
  refine ⟨hc.1, hc.2.1, ?_⟩
  intro μ hμ j
  have hfit : ∀ i, Fits ((T *ᵥ o.1 i) j) ((T *ᵥ (y-x₀)) j) := fun i => hc.2.2 i (.inl j)
  have hsum : (T *ᵥ y) j - (T *ᵥ x₀) j =
      ∑ i, (o.2 i : ℤ) * (T *ᵥ o.1 i) j := by
    have he := congrArg (fun v => (T *ᵥ v) j) hc.1
    simp only [mulVec_sub, Pi.sub_apply] at he
    rw [he]
    exact mulVec_lincomb T (fun i => (o.2 i : ℤ)) o.1 j
  have hpartial : (T *ᵥ (x₀ + ∑ i, (μ i : ℤ) • o.1 i)) j =
      (T *ᵥ x₀) j + ∑ i, (μ i : ℤ) * (T *ᵥ o.1 i) j := by
    rw [mulVec_add, Pi.add_apply]
    exact congrArg _ (mulVec_lincomb T (fun i => (μ i : ℤ)) o.1 j)
  rw [hpartial]
  by_cases hh : (T *ᵥ (y-x₀)) j > 0
  · have hle : (∑ i, (μ i : ℤ) * (T *ᵥ o.1 i) j) ≤
        ∑ i, (o.2 i : ℤ) * (T *ᵥ o.1 i) j := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast hμ i)
      have hi := hfit i
      unfold Fits at hi
      omega
    have hb : (T *ᵥ y) j ≤ b j := hy j
    show (T *ᵥ x₀) j + _ ≤ b j
    linarith
  · have hle : (∑ i, (μ i : ℤ) * (T *ᵥ o.1 i) j) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      have hi := hfit i
      unfold Fits at hi
      omega
    have hb : (T *ᵥ x₀) j ≤ b j := h₀ j
    show (T *ᵥ x₀) j + _ ≤ b j
    linarith

/-! Value-bound lemmas. Every ray-search matrix is TU by good_pivot; its
matrix-vector scan always uses the unchanged outer residual. The output
and residual fit bounds below are independent of numeric fuel. -/

def Bounded (R : ℤ) (u : Vec n) : Prop := ∀ j, -R ≤ u j ∧ u j ≤ R

private theorem mag_bounds {a R : ℤ} (h : -R ≤ a ∧ a ≤ R) : mag a ≤ R := by
  unfold mag
  split <;> omega

private theorem bounds_mag {a R : ℤ} (h : mag a ≤ R) : -R ≤ a ∧ a ≤ R := by
  unfold mag at h
  split at h <;> omega

/-- All partial dot-product sums, not just completed evaluations, are bounded
    by the number of terms times the outer coordinate bound. -/
theorem value_bound_partial_dot (M : Tab k n) (u : Vec n)
    (hT : M.IsTotallyUnimodular) (R : ℤ) (hR : 0 ≤ R) (hu : Bounded R u)
    (i : Rows k n) (S : Finset (Fin n)) :
    mag (∑ j ∈ S, M i j * u j) ≤ (S.card : ℤ) * R := by
  classical
  have hterm : ∀ j, -(R) ≤ M i j * u j ∧ M i j * u j ≤ R := by
    intro j
    have hj := hu j
    rcases small_cases (small_of_sign (hT.apply i j)) with h | h | h <;>
      rw [h] <;> simp <;> omega
  apply mag_bounds
  constructor
  · calc
      -((S.card : ℤ) * R) = ∑ _j ∈ S, -R := by simp [nsmul_eq_mul, mul_neg]
      _ ≤ _ := Finset.sum_le_sum (fun j _ => (hterm j).1)
  · calc
      _ ≤ ∑ _j ∈ S, R := Finset.sum_le_sum (fun j _ => (hterm j).2)
      _ = _ := by simp [nsmul_eq_mul]

/-- A permanent outer step never increases a residual coordinate. -/
theorem value_bound_step {T : Matrix (Fin k) (Fin n) ℤ} (s : State k n)
    (hs : Inv T s) (R : ℤ) (hu : Bounded R s.res) : Bounded R (step s).1.res := by
  intro j
  have h := (step_spec s hs).residualMag (.inr j)
  rw [base_eval_inr, base_eval_inr] at h
  exact bounds_mag (h.trans (mag_bounds (hu j)))

/-- Any matrix state before or after a legal pivot has unit-bounded entries;
    the subtraction temporary has magnitude at most 2 before TU is reused. -/
theorem value_bound_pivot (M : Tab k n) (hT : M.IsTotallyUnimodular)
    (i : Rows k n) (j : Fin n) (hn : M i j ≠ 0) :
    ∀ r l, Small (eliminate M i j r l) :=
  fun r l => small_of_sign ((eliminate_tu hT hn).apply r l)

/-- Ghost reachability relations overapproximate the two bounded loops.
    They are not executed and do not add any registers to the algorithm. -/
inductive OuterReach (s₀ : State k n) : State k n → Prop
  | start : OuterReach s₀ s₀
  | next {s} : OuterReach s₀ s → OuterReach s₀ (step s).1

inductive InnerReach (u : Vec n) (M₀ : Tab k n) : Tab k n → Prop
  | start : InnerReach u M₀ M₀
  | next {M i j} : InnerReach u M₀ M → selectCol M u = some j →
      conflict (signedCol M u j) (M *ᵥ u) = some i → InnerReach u M₀ (eliminate M i j)

private theorem outer_reach_inv {T : Matrix (Fin k) (Fin n) ℤ} {s₀ s : State k n}
    (hr : OuterReach s₀ s) (h₀ : Inv T s₀) (R : ℤ) (hb : Bounded R s₀.res) :
    Inv T s ∧ Bounded R s.res := by
  induction hr with
  | start => exact ⟨h₀, hb⟩
  | next _ ih => exact ⟨(step_spec _ ih.1).inv, value_bound_step _ ih.1 R ih.2⟩

private theorem inner_reach_good {T : Matrix (Fin k) (Fin n) ℤ} {u : Vec n} {M₀ M : Tab k n}
    (hr : InnerReach u M₀ M) (h₀ : Good T M₀) : Good T M := by
  induction hr with
  | start => exact h₀
  | next _ hs hc ih =>
    exact good_pivot ih (conflict_pivot ih.shape ih.tu (select_some hs) hc).1

private theorem step_value_output {T : Matrix (Fin k) (Fin n) ℤ} (s : State k n)
    (hs : Inv T s) (R : ℤ) (hR : 0 ≤ R) (hu : Bounded R s.res) :
    (∀ j, Small ((step s).2.1 j)) ∧ ((step s).2.2 : ℤ) ≤ (n : ℤ) * R := by
  let w := s.tab *ᵥ s.res
  let a := ray n s.tab s.res
  cases hh : hit a w with
  | none =>
    have he : hit (ray n s.tab s.res) (s.tab *ᵥ s.res) = none := hh
    simp only [step, he]
    exact ⟨fun _ => by simp [Small], mul_nonneg (by positivity) hR⟩
  | some i =>
    have hi := hit_some hh
    have hw : w ≠ 0 := by
      intro hz
      exact hi.1 (by simp [a, ray_zero hs.1.shape n s.res hz])
    have hr := ray_spec n s.tab s.res hs.1 (count_le _) hw
    have he : hit (ray n s.tab s.res) (s.tab *ᵥ s.res) = some i := hh
    simp only [step, he]
    constructor
    · intro j
      exact hr.small (.inr j)
    · rw [mag_toNat]
      simpa [Matrix.mulVec_apply_eq_sum] using
        value_bound_partial_dot s.tab s.res hs.1.tu R hR hu i Finset.univ

private theorem small_mul {a b : ℤ} (ha : Small a) (hb : Small b) : Small (a*b) := by
  rcases small_cases ha with rfl | rfl | rfl <;> simp [Small] at * <;> omega

/-- Products used to implement a tableau pivot are themselves ternary. -/
theorem value_bound_pivot_products (M : Tab k n) (hT : M.IsTotallyUnimodular)
    (i r : Rows k n) (j l : Fin n) :
    Small (M i j * M r j) ∧ Small (M i j * M r j * M i l) := by
  have h := small_mul (small_of_sign (hT.apply i j)) (small_of_sign (hT.apply r j))
  exact ⟨h, small_mul h (small_of_sign (hT.apply i l))⟩

/-- A trace-wide bound for the pure numeric data (outer residuals, both
    tableaux, all partial dot products, signed columns and emitted pieces).
    Set X = ||x₀||∞, Y = ||y||∞. For address/index arithmetic the RAM proof
    can additionally use the dimension-only array-size bound. -/
theorem decomp_value_bound {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ)
    (x₀ y : Vec n) (hT : T.IsTotallyUnimodular) (X Y : ℤ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hx : Bounded X x₀) (hy : Bounded Y y)
    (s : State k n) (hs : OuterReach (⟨base T, y-x₀⟩ : State k n) s)
    (M : Tab k n) (hM : InnerReach s.res s.tab M) :
    Bounded (X+Y) s.res ∧
    (∀ i j, Small (s.tab i j)) ∧
    (∀ i j, Small (M i j)) ∧
    (∀ i j, Small (signedCol M s.res j i)) ∧
    (∀ i (S : Finset (Fin n)), mag (∑ j ∈ S, M i j * s.res j) ≤ (S.card : ℤ)*(X+Y)) ∧
    (∀ i (S : Finset (Fin n)), mag (∑ j ∈ S, s.tab i j * s.res j) ≤ (S.card : ℤ)*(X+Y)) ∧
    (∀ j, Small ((step s).2.1 j)) ∧
    ((step s).2.2 : ℤ) ≤ (n : ℤ)*(X+Y) := by
  have hinit : Bounded (X+Y) (y-x₀) := by
    intro j
    have h₁ := hx j
    have h₂ := hy j
    change -(X+Y) ≤ y j - x₀ j ∧ y j - x₀ j ≤ X+Y
    omega
  have houter := outer_reach_inv hs (⟨good_base T hT, rfl⟩ : Inv T ⟨base T, y-x₀⟩)
    (X+Y) hinit
  have hinner := inner_reach_good hM houter.1.1
  refine ⟨houter.2, fun i j => small_of_sign (houter.1.1.tu.apply i j),
    fun i j => small_of_sign (hinner.tu.apply i j),
    fun i j => signed_small_entry hinner.tu s.res j i,
    fun i S => value_bound_partial_dot M s.res hinner.tu (X+Y) (by omega) houter.2 i S,
    fun i S => value_bound_partial_dot s.tab s.res houter.1.1.tu (X+Y) (by omega) houter.2 i S,
    (step_value_output s houter.1 (X+Y) (by omega) houter.2).1,
    (step_value_output s houter.1 (X+Y) (by omega) houter.2).2⟩

end Proofs
end CongruencyTUProof.M01
end -- M01_Core.lean


section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace CongruencyTURam.M01E
open Matrix CongruencyTU CongruencyTUProof CongruencyTUProof.M01 CongruencyTURam.M01F
open scoped BigOperators

/-! Proof-only bridge. All agreements are restricted to the actual array ranges.
    No TU hypothesis is needed until the bounds section. -/

def enc {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ)
    (x₀ y : Fin n → ℤ) : List ℤ :=
  [(k : ℤ), (n : ℤ)] ++ encMat T ++ encVec b ++ encVec x₀ ++ encVec y

section Index
variable {k n : ℕ}

def rowIndex : Rows k n → ℕ
  | .inl i => i.val
  | .inr j => k + j.val

theorem rowIndex_lt (i : Rows k n) : rowIndex i < k+n := by
  cases i with
  | inl i => have := i.isLt; change i.val < k+n; omega
  | inr j => have := j.isLt; change k+j.val < k+n; omega

theorem rowIndex_surj (h : ℕ) (hh : h < k+n) :
    ∃ i : Rows k n, rowIndex i = h := by
  by_cases hk : h < k
  · exact ⟨.inl ⟨h,hk⟩, rfl⟩
  · exact ⟨.inr ⟨h-k,by omega⟩, by change k+(h-k)=h; omega⟩

def RelT (X : Tb) (M : Tab k n) : Prop :=
  ∀ (i : Rows k n) (j : Fin n), X (rowIndex i) j.val = M i j

def RelV (u : Vc) (v : Vec n) : Prop := ∀ j : Fin n, u j.val = v j

def RelI (a : Vc) (v : Image k n) : Prop := ∀ i : Rows k n, a (rowIndex i) = v i

def RelS (s : OS) (v : State k n) : Prop := RelT s.X v.tab ∧ RelV s.r v.res

def RelP (p : Vc × ℤ) (v : Piece n) : Prop := RelV p.1 v.1 ∧ p.2 = (v.2 : ℤ)

private theorem range_ofFn (m : ℕ) : List.ofFn (fun j : Fin m => j.val) = List.range m := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

private theorem columns_index (m : ℕ) : (columns m).map Fin.val = List.range m := by
  rw [columns, ← List.ofFn_comp']
  exact range_ofFn m

private theorem rows_index (k n : ℕ) : (rows k n).map rowIndex = List.range (k+n) := by
  rw [rows, List.map_append, List.map_map, List.map_map, List.range_add]
  change (columns k).map Fin.val ++ (columns n).map (fun j => k+j.val) = _
  rw [columns_index, ← columns_index n, List.map_map] <;> rfl

private theorem range_map_ofFn {α : Type*} (m : ℕ) (f : ℕ → α) :
    (List.range m).map f = List.ofFn (fun i : Fin m => f i.val) := by
  rw [← range_ofFn m, ← List.ofFn_comp']

end Index

section Scans

/-- The append-one law is essential: it preserves ties, not just minimality. -/
private theorem pick_snoc {α : Type*} (ok : α → Bool) (w : α → ℤ)
    (xs : List α) (x : α) :
    pick ok w (xs ++ [x]) =
      if ok x then
        match pick ok w xs with
        | none => some x
        | some c => if w c ≤ w x then some c else some x
      else pick ok w xs := by
  induction xs with
  | nil => cases hx : ok x <;> simp [pick, hx]
  | cons a xs ih =>
    simp only [List.cons_append, pick, ih]
    cases hc : pick ok w xs with
    | none => cases ha : ok a <;> cases hx : ok x <;> simp
    | some c =>
      cases ha : ok a <;> cases hx : ok x <;> simp only [Bool.false_eq_true, if_false, if_true]
      by_cases h1 : w c ≤ w x <;> by_cases h2 : w a ≤ w c <;> by_cases h3 : w a ≤ w x <;>
        simp only [h1, h2, h3, if_true, if_false] <;> omega

private theorem pick_map_rel {α β : Type*} (e : α → β)
    (ok : α → Bool) (w : α → ℤ) (ok' : β → Bool) (w' : β → ℤ)
    (ho : ∀ a, ok' (e a) = ok a) (hw : ∀ a, w' (e a) = w a) (xs : List α) :
    pick ok' w' (xs.map e) = (pick ok w xs).map e := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, pick, ih, ho]
    cases h : pick ok w xs <;> cases ha : ok a <;> simp [h, ha, hw] <;> split_ifs <;> rfl

private def pack (w : ℕ → ℤ) : Option ℕ → ℤ × ℤ
  | none => (-1, 0)
  | some i => ((i : ℤ), w i)

private theorem scan_range (ok : ℕ → Bool) (w : ℕ → ℤ) (m : ℕ) :
    scanMin ok w m = pack w (pick ok w (List.range m)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [scanMin, ih, List.range_succ, pick_snoc]
    cases h : pick ok w (List.range m) with
    | none => cases ho : ok m <;> simp [pack, h, ho]
    | some j =>
      have hj : ¬ ((j : ℤ) ≤ -1) := by omega
      cases ho : ok m <;> simp only [pack, h, ho, hj, if_true, if_false, Bool.false_eq_true]
      by_cases h1 : w j ≤ w m <;> simp [h1]

private theorem first_range (ok : ℕ → Bool) (m : ℕ) :
    M01F.first ok m = (pack (fun _ => 0) (pick ok (fun _ => 0) (List.range m))).1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [M01F.first, ih, List.range_succ, pick_snoc]
    cases h : pick ok (fun _ => 0) (List.range m) with
    | none => cases ho : ok m <;> simp [h, ho, pack]
    | some j => cases ho : ok m <;> simp [h, ho, pack]

private theorem scan_transport {α : Type*} (e : α → ℕ) (xs : List α) (m : ℕ)
    (he : xs.map e = List.range m) (ok : α → Bool) (w : α → ℤ)
    (ok' : ℕ → Bool) (w' : ℕ → ℤ)
    (ho : ∀ a, ok' (e a) = ok a) (hw : ∀ a, w' (e a) = w a) :
    scanMin ok' w' m = pack w' ((pick ok w xs).map e) := by
  rw [scan_range, ← he, pick_map_rel e ok w ok' w' ho hw]

private theorem first_transport {α : Type*} (e : α → ℕ) (xs : List α) (m : ℕ)
    (he : xs.map e = List.range m) (ok : α → Bool) (ok' : ℕ → Bool)
    (ho : ∀ a, ok' (e a) = ok a) :
    M01F.first ok' m = (pack (fun _ => 0) ((pick ok (fun _ => 0) xs).map e)).1 := by
  rw [first_range, ← he, pick_map_rel e ok (fun _ => 0) ok' (fun _ => 0) ho (fun _ => rfl)]

end Scans

section Local
variable {k n : ℕ}

private theorem fmag_eq (z : ℤ) : fmag z = mag z := by
  unfold fmag mag
  split_ifs <;> omega

private theorem sgn_eq (z : ℤ) : sgnF z = sgn z := by
  unfold sgnF sgn
  split_ifs <;> omega

private theorem not_fits_iff (a v : ℤ) : ¬ Fits a v ↔ a*v ≤ 0 ∧ a ≠ 0 := by
  unfold Fits
  constructor
  · intro h
    have ha : a ≠ 0 := by intro e; exact h (Or.inl e)
    refine ⟨?_,ha⟩
    rcases lt_or_gt_of_ne ha with hn | hp
    · have hv : 0 ≤ v := by by_contra hv; exact h (Or.inr (Or.inr ⟨hn,by omega⟩))
      exact mul_nonpos_of_nonpos_of_nonneg hn.le hv
    · have hv : v ≤ 0 := by by_contra hv; exact h (Or.inr (Or.inl ⟨hp,by omega⟩))
      exact mul_nonpos_of_nonneg_of_nonpos hp.le hv
  · rintro ⟨h,ha⟩ (hz | ⟨hp,hv⟩ | ⟨hn,hv⟩)
    · exact ha hz
    · exact (not_lt_of_ge h) (mul_pos hp hv)
    · exact (not_lt_of_ge h) (mul_pos_of_neg_of_neg hn hv)

private theorem dot_range (X : Tb) (u : Vc) (h l : ℕ) :
    dotP X u h l = ∑ j ∈ Finset.range l, X h j * u j := by
  induction l with
  | zero => simp [dotP]
  | succ l ih => rw [dotP, ih, Finset.sum_range_succ]

private theorem mv_rel {X : Tb} {M : Tab k n} {u : Vc} {v : Vec n}
    (hX : RelT X M) (hu : RelV u v) : RelI (mv n X u) (M *ᵥ v) := by
  intro i
  change dotP X u (rowIndex i) n = ∑ j : Fin n, M i j * v j
  rw [dot_range, ← Fin.sum_univ_eq_sum_range (fun j => X (rowIndex i) j * u j) n]
  exact Finset.sum_congr rfl (fun j _ => by rw [hX i j, hu j])

private theorem piv_rel {X : Tb} {M : Tab k n} (hX : RelT X M)
    (i : Rows k n) (j : Fin n) : RelT (piv X (rowIndex i) j.val) (eliminate M i j) := by
  intro r l
  unfold piv
  rw [hX r l, hX i j, hX r j, hX i l]
  simp [eliminate, vecMulVec, Matrix.col, mul_assoc]

private theorem signed_rel {X : Tb} {M : Tab k n} {u : Vc} {v : Vec n}
    (hX : RelT X M) (hu : RelV u v) (j : Fin n) :
    RelI (fun h => sgnF (u j.val) * X h j.val) (signedCol M v j) := by
  intro i
  show sgnF (u j.val) * X (rowIndex i) j.val = _
  rw [sgn_eq, hu j, hX i j]
  rfl

private theorem sel_rel {X : Tb} {M : Tab k n} {u : Vc} {v : Vec n}
    (hX : RelT X M) (hu : RelV u v) :
    M01F.first (selOk k X u) n =
      (pack (fun _ => 0) ((selectCol M v).map Fin.val)).1 := by
  unfold selectCol
  apply first_transport Fin.val (columns n) n (columns_index n)
  intro j
  unfold selOk live
  change decide (X (rowIndex (Sum.inr j : Rows k n)) j.val = 1 ∧ u j.val ≠ 0) = _
  rw [hX (.inr j) j, hu j]
  exact decide_eq_decide.mpr Iff.rfl

private theorem conflict_rel {a w : Vc} {A W : Image k n}
    (ha : RelI a A) (hw : RelI w W) :
    scanMin (conflOk a w) (fun h => fmag (w h)) (k+n) =
      pack (fun h => fmag (w h)) ((conflict A W).map rowIndex) := by
  unfold conflict
  apply scan_transport rowIndex (rows k n) (k+n) (rows_index k n)
  · intro i
    unfold conflOk
    rw [ha i, hw i]
    exact decide_eq_decide.mpr (not_fits_iff (A i) (W i)).symm
  · intro i
    rw [fmag_eq, hw i]

private theorem hit_rel {a w : Vc} {A W : Image k n}
    (ha : RelI a A) (hw : RelI w W) :
    scanMin (hitOk a) (fun h => fmag (w h)) (k+n) =
      pack (fun h => fmag (w h)) ((hit A W).map rowIndex) := by
  unfold hit
  apply scan_transport rowIndex (rows k n) (k+n) (rows_index k n)
  · intro i; unfold hitOk; rw [ha i]
  · intro i; rw [fmag_eq, hw i]

private theorem pc_rel {X : Tb} {M : Tab k n} (hX : RelT X M) (i : Rows k n) :
    M01F.first (pcOk X (rowIndex i)) n =
      (pack (fun _ => 0) ((pivotCol M i).map Fin.val)).1 := by
  unfold pivotCol
  apply first_transport Fin.val (columns n) n (columns_index n)
  intro j; unfold pcOk; rw [hX i j]

end Local

section Ray
variable {k n : ℕ}

private def cand (u : Vc) (X : Tb) (j : Fin n) : Vc :=
  fun h => sgnF (u j.val) * X h j.val

private theorem round_none {u : Vc} {v : Vec n} {st : RS} {M : Tab k n}
    (hX : RelT st.X M) (hu : RelV u v) (hd : st.done ≤ 0)
    (hs : selectCol M v = none) :
    rstep k n u st = ⟨st.X, 1, st.a⟩ := by
  have h := sel_rel hX hu
  rw [hs] at h
  simp [pack] at h
  simp [rstep, hd, roundF, h]

private theorem round_some {u : Vc} {v : Vec n} {st : RS} {M : Tab k n}
    (hX : RelT st.X M) (hu : RelV u v) (hd : st.done ≤ 0)
    {j : Fin n} (hs : selectCol M v = some j) :
    rstep k n u st =
      match conflict (signedCol M v j) (M *ᵥ v) with
      | none => ⟨st.X, 2, cand u st.X j⟩
      | some i => ⟨piv st.X (rowIndex i) j.val, 0, cand u st.X j⟩ := by
  have hj := sel_rel hX hu
  rw [hs] at hj
  simp [pack] at hj
  have hc := conflict_rel (signed_rel hX hu j) (mv_rel hX hu)
  change scanMin (conflOk (cand u st.X j) (mv n st.X u)) _ _ = _ at hc
  have hj' : ¬ ((j.val : ℤ) ≤ -1) := by omega
  simp only [rstep, hd, if_true, roundF, hj, hj', if_false, Int.toNat_natCast]
  change ((if (scanMin (conflOk (cand u st.X j) (mv n st.X u))
    (fun h => fmag (mv n st.X u h)) (k+n)).1 ≤ -1 then
      ⟨st.X, 2, cand u st.X j⟩ else
      ⟨piv st.X (scanMin (conflOk (cand u st.X j) (mv n st.X u))
        (fun h => fmag (mv n st.X u h)) (k+n)).1.toNat j.val, 0, cand u st.X j⟩) : RS) = _
  rw [hc]
  cases hi : conflict (signedCol M v j) (M *ᵥ v) with
  | none => simp [pack]
  | some i =>
    have hi' : ¬ ((rowIndex i : ℤ) ≤ -1) := by omega
    simp [pack, hi']

private def readRay (st : RS) : Vc := if st.done ≤ 1 then fun _ => 0 else st.a

private theorem ray_fixed (u : Vc) (st : RS) (h : 0 < st.done) (f : ℕ) :
    (rstep k n u)^[f] st = st := by
  induction f with
  | zero => rfl
  | succ f ih => rw [Function.iterate_succ_apply, show rstep k n u st = st from by simp [rstep, not_le.mpr h], ih]

/-- `a` may contain old scratch data while the search is still running. -/
private theorem ray_iter (u : Vc) (v : Vec n) (hu : RelV u v) (f : ℕ)
    (st : RS) (M : Tab k n) (hX : RelT st.X M) (hd : st.done = 0) :
    RelI (readRay ((rstep k n u)^[f] st)) (ray f M v) := by
  induction f generalizing st M with
  | zero => intro i; simp [readRay, hd, ray]
  | succ f ih =>
    rw [Function.iterate_succ_apply]
    have hd' : st.done ≤ 0 := by omega
    cases hs : selectCol M v with
    | none =>
      rw [round_none hX hu hd' hs, ray_fixed (k := k) (n := n) u ⟨st.X, 1, st.a⟩ (by norm_num) f]
      intro i; simp [readRay, ray, hs]
    | some j =>
      rw [round_some hX hu hd' hs]
      cases hc : conflict (signedCol M v j) (M *ᵥ v) with
      | none =>
        simp only [ray, hs, hc]
        rw [ray_fixed (k := k) (n := n) u ⟨st.X, 2, cand u st.X j⟩ (by norm_num) f]
        intro i
        simpa [readRay, cand] using signed_rel hX hu j i
      | some i =>
        simp only [hc, ray, hs]
        exact ih _ _ (piv_rel hX i j) rfl

private theorem ray_res_rel {X : Tb} {M : Tab k n} {u : Vc} {v : Vec n}
    (hX : RelT X M) (hu : RelV u v) : RelI (rayRes k n u X) (ray n M v) :=
  ray_iter u v hu n ⟨X, 0, fun _ => 0⟩ M hX rfl

/-- Every inner iteration either leaves the matrix unchanged or follows
    exactly one edge of the existing proof-only reachability relation. -/
private theorem inner_trace {X : Tb} {M : Tab k n} {u : Vc} {v : Vec n}
    (hX : RelT X M) (hu : RelV u v) (q : ℕ) :
    ∃ N : Tab k n, InnerReach v M N ∧ RelT ((rstep k n u)^[q] ⟨X, 0, fun _ => 0⟩).X N := by
  induction q with
  | zero => exact ⟨M, .start, hX⟩
  | succ q ih =>
    obtain ⟨N, hN, hr⟩ := ih
    rw [Function.iterate_succ_apply']
    let st : RS := (rstep k n u)^[q] ⟨X, 0, fun _ => 0⟩
    change RelT st.X N at hr
    change ∃ N' : Tab k n, InnerReach v M N' ∧ RelT (rstep k n u st).X N'
    by_cases hd : st.done ≤ 0
    · cases hs : selectCol N v with
      | none => rw [round_none hr hu hd hs]; exact ⟨N, hN, hr⟩
      | some j =>
        rw [round_some hr hu hd hs]
        cases hc : conflict (signedCol N v j) (N *ᵥ v) with
        | none => exact ⟨N, hN, hr⟩
        | some i => exact ⟨eliminate N i j, .next hN hs hc, piv_rel hr i j⟩
    · rw [rstep, if_neg hd]
      exact ⟨N, hN, hr⟩

end Ray

section Outer
variable {k n : ℕ}

private theorem mag_cast (z : ℤ) : ((mag z).toNat : ℤ) = mag z := by
  apply Int.toNat_of_nonneg
  unfold mag
  split <;> omega

private theorem step_rel {s : OS} {v : State k n} (h : RelS s v) :
    RelS (stepF k n s).1 (CongruencyTUProof.M01.step v).1 ∧ RelP (stepF k n s).2 (CongruencyTUProof.M01.step v).2 := by
  let a := ray n v.tab v.res
  let w := v.tab *ᵥ v.res
  have ha : RelI (rayRes k n s.r s.X) a := ray_res_rel h.1 h.2
  have hw : RelI (mv n s.X s.r) w := mv_rel h.1 h.2
  have hp := hit_rel ha hw
  cases hh : hit a w with
  | none =>
    rw [hh] at hp
    have hh' : hit (ray n v.tab v.res) (v.tab *ᵥ v.res) = none := hh
    simp only [stepF, hp, Option.map_none, pack, CongruencyTUProof.M01.step, hh']
    norm_num
    exact ⟨h, fun _ => rfl, rfl⟩
  | some i =>
    rw [hh] at hp
    have hh' : hit (ray n v.tab v.res) (v.tab *ᵥ v.res) = some i := hh
    have hi : ¬ ((rowIndex i : ℤ) ≤ -1) := by omega
    have hpc := pc_rel h.1 i
    have hmag : fmag (mv n s.X s.r (rowIndex i)) = mag (w i) := by rw [fmag_eq, hw i]
    simp only [stepF, hp, Option.map_some, pack, hi, if_false, Int.toNat_natCast, hmag, CongruencyTUProof.M01.step, hh']
    have he : RelV (fun l => s.r l - mag (w i) * rayRes k n s.r s.X (k+l))
        (v.res - ((mag (w i)).toNat : ℤ) • coords a) := by
      intro j
      change s.r j.val - mag (w i) * rayRes k n s.r s.X (rowIndex (Sum.inr j : Rows k n)) =
        v.res j - ((mag (w i)).toNat : ℤ) * a (.inr j)
      rw [h.2 j, ha (.inr j), mag_cast]
    have hout : RelP (fun l => rayRes k n s.r s.X (k+l), mag (w i))
        (coords a, (mag (w i)).toNat) := by
      exact ⟨fun j => ha (.inr j), (mag_cast _).symm⟩
    cases hj : pivotCol v.tab i with
    | none =>
      rw [hj] at hpc
      simp only [hpc, Option.map_none, pack, le_refl, if_true]
      exact ⟨⟨h.1, he⟩, hout⟩
    | some j =>
      rw [hj] at hpc
      have hj' : ¬ ((j.val : ℤ) ≤ -1) := by omega
      simp only [hpc, Option.map_some, pack, hj', if_false, Int.toNat_natCast, hj]
      exact ⟨⟨piv_rel h.1 i j, he⟩, hout⟩

private def coreStep (v : State k n) : State k n := (CongruencyTUProof.M01.step v).1

private theorem outer_iter {s : OS} {v : State k n} (h : RelS s v) (t : ℕ) :
    RelS ((ostep k n)^[t] s) (coreStep^[t] v) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (step_rel ih).1

private theorem outer_reach (v : State k n) (t : ℕ) : OuterReach v (coreStep^[t] v) := by
  induction t with
  | zero => exact .start
  | succ t ih => rw [Function.iterate_succ_apply']; exact .next ih

private theorem run_piece (f : ℕ) (v : State k n) (j : Fin f) :
    CongruencyTUProof.M01.run f v j = (CongruencyTUProof.M01.step (coreStep^[j.val] v)).2 := by
  induction f generalizing v with
  | zero => exact Fin.elim0 j
  | succ f ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [CongruencyTUProof.M01.run, coreStep]
    · simp only [CongruencyTUProof.M01.run, Fin.cons_succ, Fin.val_succ, Function.iterate_succ_apply]
      exact ih _ j

private theorem piece_rel {s : OS} {v : State k n} (h : RelS s v) (j : Fin n) :
    RelP (pieceAt k n s j.val) (CongruencyTUProof.M01.run n v j) := by
  rw [run_piece]
  exact (step_rel (outer_iter h j.val)).2

end Outer

section Encoding
variable {k n : ℕ}

private theorem getD_after (a b : List ℤ) (i : ℕ) :
    (a ++ b).getD (a.length+i) 0 = b.getD i 0 := by
  rw [List.getD_append_right] <;> simp

private theorem getD_ofFn {m : ℕ} (f : Fin m → ℤ) (i : Fin m) :
    (List.ofFn f).getD i.val 0 = f i := by
  simp

private theorem encMat_length (T : Matrix (Fin k) (Fin n) ℤ) : (encMat T).length = k*n := by
  simp [encMat, List.length_flatten, List.sum_ofFn]

private theorem getD_encMat (T : Matrix (Fin k) (Fin n) ℤ) (i : Fin k) (j : Fin n) :
    (encMat T).getD (i.val*n+j.val) 0 = T i j := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [encMat, List.ofFn_succ, List.flatten_cons, Fin.val_zero, zero_mul, zero_add]
      rw [List.getD_append _ _ _ _ (by simp)]
      exact getD_ofFn (T 0) j
    · let U : Matrix (Fin k) (Fin n) ℤ := fun i j => T i.succ j
      change (encMat T).getD ((i.val+1)*n+j.val) 0 = T i.succ j
      simp only [encMat, List.ofFn_succ, List.flatten_cons]
      change (List.ofFn (T 0) ++ encMat U).getD ((i.val+1)*n+j.val) 0 = _
      rw [show (i.val+1)*n+j.val = (List.ofFn (T 0)).length + (i.val*n+j.val) by
        simp [Nat.add_mul]; omega, getD_after]
      exact ih U i

private theorem enc_T (T : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ) (x₀ y : Vec n)
    (i : Fin k) (j : Fin n) : (enc T b x₀ y).getD (2+i.val*n+j.val) 0 = T i j := by
  have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at h
  have hj := j.isLt
  have e : enc T b x₀ y = [(k : ℤ), (n : ℤ)] ++ (encMat T ++ (encVec b ++ (encVec x₀ ++ encVec y))) := by
    simp [enc]
  rw [e, Nat.add_assoc, show 2 = ([(k : ℤ), (n : ℤ)]).length from rfl, getD_after,
    List.getD_append _ _ _ _ (by rw [encMat_length]; omega)]
  exact getD_encMat T i j

private theorem enc_x (T : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ) (x₀ y : Vec n)
    (j : Fin n) : (enc T b x₀ y).getD (2+k*n+k+j.val) 0 = x₀ j := by
  have e : enc T b x₀ y = [(k : ℤ), (n : ℤ)] ++ (encMat T ++ (encVec b ++ (encVec x₀ ++ encVec y))) := by
    simp [enc]
  have hj := j.isLt
  rw [e, show 2+k*n+k+j.val = ([(k : ℤ), (n : ℤ)]).length + ((encMat T).length +
      ((encVec b).length + j.val)) by simp [encMat_length, encVec]; omega,
    getD_after, getD_after, getD_after, List.getD_append _ _ _ _ (by simpa [encVec] using hj)]
  exact getD_ofFn x₀ j

private theorem enc_y (T : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ) (x₀ y : Vec n)
    (j : Fin n) : (enc T b x₀ y).getD (2+k*n+k+n+j.val) 0 = y j := by
  have e : enc T b x₀ y = [(k : ℤ), (n : ℤ)] ++ (encMat T ++ (encVec b ++ (encVec x₀ ++ encVec y))) := by
    simp [enc]
  rw [e, show 2+k*n+k+n+j.val = ([(k : ℤ), (n : ℤ)]).length + ((encMat T).length +
      ((encVec b).length + ((encVec x₀).length + j.val))) by simp [encMat_length, encVec]; omega,
    getD_after, getD_after, getD_after, getD_after]
  exact getD_ofFn y j

private theorem init_rel (T : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ) (x₀ y : Vec n) :
    RelS (initOS k n (enc T b x₀ y)) ⟨base T, y-x₀⟩ := by
  constructor
  · intro i j
    cases i with
    | inl i =>
      change (if i.val < k then (enc T b x₀ y).getD (2+i.val*n+j.val) 0
        else if i.val-k=j.val then 1 else 0) = T i j
      rw [if_pos i.isLt, enc_T]
    | inr i =>
      change (if k+i.val < k then (enc T b x₀ y).getD (2+(k+i.val)*n+j.val) 0
        else if k+i.val-k=j.val then 1 else 0) = (1 : Matrix (Fin n) (Fin n) ℤ) i j
      rw [if_neg (by omega : ¬ k+i.val < k), show k+i.val-k=i.val by omega]
      by_cases h : i = j
      · subst j; simp [Matrix.one_apply]
      · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
        simp [Matrix.one_apply, h, hv]
  · intro j
    change (enc T b x₀ y).getD (2+k*n+k+n+j.val) 0 -
      (enc T b x₀ y).getD (2+k*n+k+j.val) 0 = y j - x₀ j
    rw [enc_y, enc_x]

private theorem flatMap_flatten {α β : Type*} (f : α → List β) (xs : List α) :
    xs.flatMap f = (xs.map f).flatten := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap, ih]

/-- Exact output order, with no total-unimodularity hypothesis. -/
theorem outF_eq {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ) (x₀ y : Fin n → ℤ) :
    outF k n (initOS k n (enc T b x₀ y)) =
      (List.ofFn fun i => encVec ((decomp T x₀ y).1 i)).flatten ++
        List.ofFn (fun i => ((decomp T x₀ y).2 i : ℤ)) := by
  let s := initOS k n (enc T b x₀ y)
  let v : State k n := ⟨base T, y-x₀⟩
  have h : RelS s v := init_rel T b x₀ y
  have hp : ∀ j : Fin n, RelP (pieceAt k n s j.val) (CongruencyTUProof.M01.run n v j) := piece_rel h
  have hv : ∀ j : Fin n, (List.range n).map (fun l => (pieceAt k n s j.val).1 l) =
      encVec ((decomp T x₀ y).1 j) := by
    intro j
    rw [range_map_ofFn]
    unfold encVec
    exact congrArg (fun f : Fin n → ℤ => List.ofFn f) (funext (hp j).1)
  have hl : ∀ j : Fin n, (pieceAt k n s j.val).2 = ((decomp T x₀ y).2 j : ℤ) :=
    fun j => (hp j).2
  change outF k n s = _
  rw [outF, flatMap_flatten, range_map_ofFn n (fun t => (List.range n).map (fun l => (pieceAt k n s t).1 l)),
    range_map_ofFn n (fun t => (pieceAt k n s t).2)]
  have hvs : (List.ofFn fun j : Fin n => (List.range n).map (fun l => (pieceAt k n s j.val).1 l)) =
      List.ofFn (fun j => encVec ((decomp T x₀ y).1 j)) := congrArg (fun f : Fin n → List ℤ => List.ofFn f) (funext hv)
  have hls : (List.ofFn fun j : Fin n => (pieceAt k n s j.val).2) =
      List.ofFn (fun j => ((decomp T x₀ y).2 j : ℤ)) := congrArg (fun f : Fin n → ℤ => List.ofFn f) (funext hl)
  rw [hvs, hls]

end Encoding

section Bounds
variable {k n : ℕ}

private theorem small_abs {z : ℤ} (h : CongruencyTUProof.Small z) : |z| ≤ 1 := abs_le.mpr h

/-- Use the already public trace theorem, with endpoints 0 and z, to avoid
    copying any of the private geometric proof lemmas. -/
private theorem core_trace_bounds (T : Matrix (Fin k) (Fin n) ℤ) (hT : T.IsTotallyUnimodular)
    (z : Vec n) (R : ℤ) (hR : 0 ≤ R) (hz : Bounded R z)
    (v : State k n) (ho : OuterReach ⟨base T,z⟩ v)
    (M : Tab k n) (hi : InnerReach v.res v.tab M) :
    Bounded R v.res ∧ (∀ i j, CongruencyTUProof.Small (v.tab i j)) ∧ (∀ i j, CongruencyTUProof.Small (M i j)) ∧
      (∀ i j, CongruencyTUProof.Small (signedCol M v.res j i)) := by
  have hzero : Bounded (0 : ℤ) (0 : Vec n) := by intro j; simp
  have ho' : OuterReach (⟨base T, z-(0 : Vec n)⟩ : State k n) v := by simpa only [sub_zero] using ho
  have hb := decomp_value_bound T 0 z hT 0 R (by omega) hR hzero hz v ho' M hi
  rw [zero_add] at hb
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩

private theorem ray_small_reach (v : State k n)
    (hb : ∀ M : Tab k n, InnerReach v.res v.tab M → ∀ i j, CongruencyTUProof.Small (signedCol M v.res j i))
    (f : ℕ) (M : Tab k n) (hM : InnerReach v.res v.tab M) :
    ∀ i, CongruencyTUProof.Small (ray f M v.res i) := by
  induction f generalizing M with
  | zero => intro i; simp [ray, CongruencyTUProof.Small]
  | succ f ih =>
    cases hs : selectCol M v.res with
    | none => intro i; simp [ray, hs, CongruencyTUProof.Small]
    | some j =>
      cases hc : conflict (signedCol M v.res j) (M *ᵥ v.res) with
      | none => simpa only [ray, hs, hc] using fun i => hb M hM i j
      | some i =>
        simpa only [ray, hs, hc] using ih (eliminate M i j) (.next hM hs hc)

/-- Prefix bound using individual term bounds; does not need a cardinality
    lemma about filtered Finsets, or values of flat arrays outside the range. -/
private theorem dotP_bound (X : Tb) (u : Vc) (h : ℕ) (R : ℤ) (hR : 0 ≤ R)
    (m : ℕ) (hX : ∀ j < m, |X h j| ≤ 1) (hu : ∀ j < m, |u j| ≤ R) :
    |dotP X u h m| ≤ (m : ℤ)*R := by
  induction m with
  | zero => simp [dotP]
  | succ m ih =>
    have hp := ih (fun j hj => hX j (by omega)) (fun j hj => hu j (by omega))
    have hm : |X h m * u m| ≤ R := by
      rw [abs_mul]
      calc
        |X h m| * |u m| ≤ 1 * |u m| := mul_le_mul_of_nonneg_right (hX m (by omega)) (abs_nonneg _)
        _ ≤ R := by simpa using hu m (by omega)
    rw [dotP]
    calc
      |dotP X u h m + X h m * u m| ≤ |dotP X u h m| + |X h m * u m| := abs_add_le _ _
      _ ≤ (m : ℤ)*R + R := add_le_add hp hm
      _ = ((m+1 : ℕ) : ℤ)*R := by push_cast; ring

private theorem residual_abs {u : Vc} {v : Vec n} (hu : RelV u v) (R : ℤ) (hb : Bounded R v) :
    ∀ l < n, |u l| ≤ R := by
  intro l hl
  rw [hu ⟨l,hl⟩]
  exact abs_le.mpr (hb ⟨l,hl⟩)

private theorem matrix_abs {X : Tb} {M : Tab k n} (hX : RelT X M) (hb : ∀ i j, CongruencyTUProof.Small (M i j)) :
    ∀ h < k+n, ∀ l < n, |X h l| ≤ 1 := by
  intro h hh l hl
  obtain ⟨i, rfl⟩ := rowIndex_surj h hh
  rw [hX i ⟨l,hl⟩]
  exact small_abs (hb i ⟨l,hl⟩)

private theorem prefixes_abs {X : Tb} {u : Vc} {R : ℤ} (hR : 0 ≤ R)
    (hX : ∀ h < k+n, ∀ l < n, |X h l| ≤ 1) (hu : ∀ l < n, |u l| ≤ R) :
    ∀ h < k+n, ∀ l ≤ n, |dotP X u h l| ≤ (l : ℤ)*R := by
  intro h hh l hl
  exact dotP_bound X u h R hR l (fun j hj => hX h hh j (by omega)) (fun j hj => hu j (by omega))

/-- Bounds for all outer and inner iteration counts, without fuel restrictions. -/
theorem flat_bounds {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ)
    (x₀ y : Fin n → ℤ) (hT : T.IsTotallyUnimodular) (R : ℤ) (hR : 0 ≤ R)
    (hres : ∀ l, |y l - x₀ l| ≤ R) (t : ℕ) :
    let s := (ostep k n)^[t] (initOS k n (enc T b x₀ y))
    (∀ l < n, |s.r l| ≤ R) ∧
    (∀ h < k + n, ∀ l < n, |s.X h l| ≤ 1) ∧
    (∀ h < k + n, ∀ l ≤ n, |dotP s.X s.r h l| ≤ (l : ℤ) * R) ∧
    (∀ h < k + n, |rayRes k n s.r s.X h| ≤ 1) ∧
    ∀ q : ℕ, let st := (rstep k n s.r)^[q] ⟨s.X, 0, fun _ => 0⟩
      (∀ h < k + n, ∀ l < n, |st.X h l| ≤ 1) ∧
      (∀ h < k + n, ∀ l ≤ n, |dotP st.X s.r h l| ≤ (l : ℤ) * R) := by
  let z : Vec n := y-x₀
  let v₀ : State k n := ⟨base T,z⟩
  let v := coreStep^[t] v₀
  let s := (ostep k n)^[t] (initOS k n (enc T b x₀ y))
  have hz : Bounded R z := fun j => abs_le.mp (hres j)
  have hr : RelS s v := outer_iter (init_rel T b x₀ y) t
  have ho : OuterReach v₀ v := outer_reach v₀ t
  have hb := core_trace_bounds T hT z R hR hz v ho v.tab (.start)
  have hvr := residual_abs hr.2 R hb.1
  have hmat := matrix_abs hr.1 hb.2.1
  have hsmall : ∀ i, CongruencyTUProof.Small (ray n v.tab v.res i) :=
    ray_small_reach v (fun M hM => (core_trace_bounds T hT z R hR hz v ho M hM).2.2.2) n v.tab .start
  refine ⟨hvr, hmat, prefixes_abs hR hmat hvr, ?_, ?_⟩
  · intro h hh
    obtain ⟨i,rfl⟩ := rowIndex_surj h hh
    rw [ray_res_rel hr.1 hr.2 i]
    exact small_abs (hsmall i)
  · intro q
    obtain ⟨M,hM,hrel⟩ := inner_trace hr.1 hr.2 q
    have hb' := core_trace_bounds T hT z R hR hz v ho M hM
    have hm := matrix_abs hrel hb'.2.2.1
    exact ⟨hm, prefixes_abs hR hm hvr⟩

end Bounds

end CongruencyTURam.M01E

end

theorem solution {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ)
    (b : Fin k → ℤ) (x₀ y : Fin n → ℤ)
    (hT : T.IsTotallyUnimodular) (h₀ : T *ᵥ x₀ ≤ b) (hy : T *ᵥ y ≤ b) :
    let I := ([(k : ℤ), (n : ℤ)] ++ encMat T ++ encVec b ++ encVec x₀ ++ encVec y)
    TraceBound k n I x₀ y ∧
      ∃ (ys : Fin n → Fin n → ℤ) (lam : Fin n → ℕ),
        outF k n (initOS k n I) =
          (List.ofFn fun i => encVec (ys i)).flatten ++ List.ofFn (fun i => (lam i : ℤ)) ∧
        y - x₀ = ∑ i, (lam i : ℤ) • ys i ∧
        (∀ i, IsElementary T (ys i)) ∧
        ∀ μ : Fin n → ℕ, (∀ i, μ i ≤ lam i) → T *ᵥ (x₀ + ∑ i, (μ i : ℤ) • ys i) ≤ b :=
  ⟨fun R hR hres t => CongruencyTURam.M01E.flat_bounds T b x₀ y hT R hR hres t,
    (CongruencyTUProof.M01.decomp T x₀ y).1, (CongruencyTUProof.M01.decomp T x₀ y).2,
    CongruencyTURam.M01E.outF_eq T b x₀ y,
    CongruencyTUProof.M01.decomp_correct T b x₀ y hT h₀ hy⟩
