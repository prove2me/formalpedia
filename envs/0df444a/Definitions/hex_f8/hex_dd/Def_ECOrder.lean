-- Prove2me | Definitions.hex_f8.hex_dd.Def_ECOrder
-- name    : ECOrder
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T17:36:23.017893+00:00
-- url     : https://prove2.me/theorems/f8dd3e92-7679-59c4-84ea-941d3f9f5625
-- title:
--   Ordering the nonsingular alternating forms
-- statement:
--   Recursive elimination enumerates all nonsingular alternating forms over the prime field. The layout specifies the multiplicities and padding at each size. A counting argument transfers a bound on the fraction of exceptional forms to a bound on the fraction of sites they occupy.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Theorems 2 and 3 (p. 3), 8 (p. 11) and 9 (p. 13). Supporting Lean modules include CapacityGap.DeterministicCatalogue, CapacityGap.DeterministicCatalogueLayout, CapacityGap.DeterministicCatalogueCounting, CapacityGap.CatalogueSharpParameters. Channel lemmas adapted from J. Wang, Non-additivity-of-Classical-Capacities (54be0dc) and Holevo-Additivity-Gap (635aa93).

import Definitions.hex_51.hex_fd.Def_DVForms
import Definitions.hex_0a.hex_36.Def_DVWidths
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/- CapacityGap.DeterministicCatalogue -/
section
/-! Two-coordinate Schur unranking for the deterministic channel construction. -/
namespace Nonadditivity.DeterministicCatalogue

open Matrix
variable {K : Type*} [Field K] {n : ℕ}

private def optionPair : Option (Option (Fin n)) ≃ Fin 2 ⊕ Fin n where
  toFun
    | none => .inl 0
    | some none => .inl 1
    | some (some i) => .inr i
  invFun
    | .inl i => if i = 0 then none else some none
    | .inr i => some (some i)
  left_inv x := by rcases x with _ | (_ | i) <;> rfl
  right_inv x := by
    rcases x with i | i
    · fin_cases i <;> rfl
    · rfl

/-- Move coordinate zero and the chosen nonzero first-row position to the front.
The complementary coordinates stay in increasing order. -/
def pivotOrder (t : Fin (n+1)) : Fin (n+2) ≃ Fin 2 ⊕ Fin n :=
  (finSuccEquiv (n+1)).trans (((finSuccEquiv' t).optionCongr).trans optionPair)

private def pair (a : K) : Matrix (Fin 2) (Fin 2) K := !![0, a; -a, 0]

private def topRows (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K) :
    Matrix (Fin 2) (Fin n) K := ![u ∘ t.succAbove,w]

private def correction (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K) :
    Matrix (Fin n) (Fin n) K := fun i j =>
      (u (t.succAbove i)*w j - w i*u (t.succAbove j)) / u t

/-- Reconstruct the alternating matrix from its first row, free pivot-row
entries and the residual Schur complement. -/
def join (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K) (S : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n+2)) (Fin (n+2)) K :=
  let B := topRows u t w
  (fromBlocks (pair (u t)) B (-B.transpose) (S + correction u t w)).submatrix
    (pivotOrder t) (pivotOrder t)

@[reducible] private def pairInvertible (a : K) (ha : a ≠ 0) : Invertible (pair a) where
  invOf := !![0, -a⁻¹; a⁻¹, 0]
  invOf_mul_self := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pair, Matrix.mul_apply, Fin.sum_univ_two, ha]
  mul_invOf_self := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pair, Matrix.mul_apply, Fin.sum_univ_two, ha]

theorem det_join (u : Fin (n+1) → K) (t : Fin (n+1)) (ht : u t ≠ 0)
    (w : Fin n → K) (S : Matrix (Fin n) (Fin n) K) :
    (join u t w S).det = (u t)^2 * S.det := by
  letI : Invertible (pair (u t)) := pairInvertible _ ht
  have hc : -(topRows u t w).transpose * ⅟(pair (u t)) * topRows u t w = correction u t w := by
    ext i j
    change (-(topRows u t w).transpose * !![0, -(u t)⁻¹; (u t)⁻¹, 0] * topRows u t w) i j = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.transpose_apply]
    simp [topRows, correction, div_eq_mul_inv]
    ring
  unfold join
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks₁₁, hc, add_sub_cancel_right]
  simp [pair, Matrix.det_fin_two_of, pow_two]

@[simp] theorem order_zero (t : Fin (n+1)) : pivotOrder t 0 = .inl 0 := by
  simp [pivotOrder, optionPair]

@[simp] theorem order_pivot (t : Fin (n+1)) : pivotOrder t t.succ = .inl 1 := by
  simp [pivotOrder, optionPair]

@[simp] theorem order_rest (t : Fin (n+1)) (i : Fin n) :
    pivotOrder t (t.succAbove i).succ = .inr i := by
  simp [pivotOrder, optionPair]

theorem join_first (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K)
    (S : Matrix (Fin n) (Fin n) K) (i : Fin (n+1)) : join u t w S 0 i.succ = u i := by
  refine Fin.succAboveCases t ?_ (fun j => ?_) i
  · simp [join, pair]
  · simp [join] <;> rfl

theorem join_free (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K)
    (S : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    join u t w S t.succ (t.succAbove i).succ = w i := by simp [join] <;> rfl

theorem join_last (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K)
    (S : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    join u t w S (t.succAbove i).succ (t.succAbove j).succ =
      S i j + correction u t w i j := by simp [join]

/-- Entrywise alternation includes a zero diagonal even in characteristic two. -/
def Alternating {ι : Type*} (A : Matrix ι ι K) : Prop :=
  (∀ i, A i i = 0) ∧ ∀ i j, A j i = -A i j

private theorem correction_skew (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K)
    (i j : Fin n) : correction u t w j i = -correction u t w i j := by
  simp only [correction, div_eq_mul_inv]; ring

theorem alternating_join (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K)
    {S : Matrix (Fin n) (Fin n) K} (alt : Alternating S) : Alternating (join u t w S) := by
  constructor
  · intro i
    simp only [join, submatrix_apply]
    rcases pivotOrder t i with a|a
    · fin_cases a <;> simp [pair]
    · simp [alt.1, correction, mul_comm]
  · intro i j
    simp only [join, submatrix_apply]
    rcases pivotOrder t i with a|a <;> rcases pivotOrder t j with b|b
    · fin_cases a <;> fin_cases b <;> simp [pair]
    · simp
    · simp
    · simp only [fromBlocks_apply₂₂, Matrix.add_apply, alt.2 a b, correction_skew u t w a b]
      abel

/-- Restriction after the two-coordinate Schur elimination. -/
def residual (A : Matrix (Fin (n+2)) (Fin (n+2)) K) (t : Fin (n+1)) :
    Matrix (Fin n) (Fin n) K :=
  let r := fun i : Fin n => (t.succAbove i).succ
  A.submatrix r r - correction (fun i => A 0 i.succ) t (fun i => A t.succ (r i))

theorem alternating_residual {A : Matrix (Fin (n+2)) (Fin (n+2)) K} (alt : Alternating A)
    (t : Fin (n+1)) : Alternating (residual A t) := by
  constructor
  · intro i
    simp [residual, alt.1, correction, mul_comm]
  · intro i j
    simp only [residual, Matrix.sub_apply, submatrix_apply, alt.2 (t.succAbove i).succ (t.succAbove j).succ,
      correction_skew _ t _ i j]
    abel

theorem residual_join (u : Fin (n+1) → K) (t : Fin (n+1)) (w : Fin n → K)
    (S : Matrix (Fin n) (Fin n) K) : residual (join u t w S) t = S := by
  ext i j
  simp [residual, join_first, join_free, join_last]

theorem join_residual {A : Matrix (Fin (n+2)) (Fin (n+2)) K} (alt : Alternating A)
    (t : Fin (n+1)) :
    join (fun i => A 0 i.succ) t (fun i => A t.succ (t.succAbove i).succ) (residual A t) = A := by
  let B := join (fun i => A 0 i.succ) t (fun i => A t.succ (t.succAbove i).succ) (residual A t)
  have hB : Alternating B := alternating_join _ _ _ (alternating_residual alt t)
  ext i j
  change B i j = A i j
  refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j
  · rw [hB.1, alt.1]
  · exact join_first _ _ _ _ _
  · rw [hB.2 0, alt.2 0, show B 0 x.succ = A 0 x.succ from join_first _ _ _ _ _]
  · refine Fin.succAboveCases t ?_ (fun a => ?_) x <;>
      refine Fin.succAboveCases t ?_ (fun b => ?_) y
    · rw [hB.1, alt.1]
    · exact join_free _ _ _ _ _
    · rw [hB.2 t.succ, alt.2 t.succ,
        show B t.succ (t.succAbove a).succ = _ from join_free _ _ _ _ _]
    · simp [B, join_last, residual]


/-- Nonzero first rows. The pivot used by the oracle is their first nonzero digit. -/
def Row (K : Type*) [Zero K] (n : ℕ) := {u : Fin (n+1) → K // u ≠ 0}

/-- The actual matrices indexed by the catalogue. -/
def Form (K : Type*) [Field K] (n : ℕ) :=
  {A : Matrix (Fin n) (Fin n) K // Alternating A ∧ A.det ≠ 0}

private theorem support_nonempty [DecidableEq K] (u : Row K n) :
    (Finset.univ.filter (fun i => u.val i ≠ 0)).Nonempty := by
  by_contra! h
  apply u.property
  funext i
  by_contra hi
  exact Finset.notMem_empty i (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

def firstPivot [DecidableEq K] (u : Row K n) : Fin (n+1) :=
  (Finset.univ.filter (fun i => u.val i ≠ 0)).min' (support_nonempty u)

theorem firstPivot_ne [DecidableEq K] (u : Row K n) : u.val (firstPivot u) ≠ 0 :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (support_nonempty u))).2

theorem firstPivot_le [DecidableEq K] (u : Row K n) (i : Fin (n+1)) (hi : u.val i ≠ 0) :
    firstPivot u ≤ i :=
  Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

private def rowOf (A : Form K (n+2)) : Row K n :=
  ⟨fun i => A.val 0 i.succ, by
    intro h
    apply A.property.2
    apply Matrix.det_eq_zero_of_row_eq_zero 0
    exact Fin.cases (A.property.1.1 0) (fun i => congrFun h i)⟩

private def build [DecidableEq K] (u : Row K n) (w : Fin n → K) (S : Form K n) :
    Form K (n+2) :=
  ⟨join u.val (firstPivot u) w S.val, alternating_join _ _ _ S.property.1,
    by rw [det_join _ _ (firstPivot_ne u)]; exact mul_ne_zero (pow_ne_zero _ (firstPivot_ne u)) S.property.2⟩

private theorem row_build [DecidableEq K] (u : Row K n) (w : Fin n → K) (S : Form K n) :
    rowOf (build u w S) = u := Subtype.ext (funext (join_first _ _ _ _))

private def remainderOf [DecidableEq K] (A : Form K (n+2)) : Form K n :=
  let t := firstPivot (rowOf A)
  ⟨residual A.val t, alternating_residual A.property.1 t, by
    intro he
    have hd := det_join (fun i => A.val 0 i.succ) t (firstPivot_ne (rowOf A))
      (fun i => A.val t.succ (t.succAbove i).succ) (residual A.val t)
    rw [join_residual A.property.1, he, mul_zero] at hd
    exact A.property.2 hd⟩

/-- The Schur step is a bijection. The first nonzero entry fixes the pivot
uniquely, so decoding introduces no pivot multiplicity. -/
def stepEquiv [DecidableEq K] : (Row K n × (Fin n → K) × Form K n) ≃ Form K (n+2) where
  toFun q := build q.1 q.2.1 q.2.2
  invFun A :=
    let t := firstPivot (rowOf A)
    (rowOf A, fun i => A.val t.succ (t.succAbove i).succ, remainderOf A)
  left_inv := by
    rintro ⟨u,w,S⟩
    apply Prod.ext (row_build u w S)
    apply Prod.ext
    · change (fun i => (build u w S).val (firstPivot (rowOf (build u w S))).succ
          ((firstPivot (rowOf (build u w S))).succAbove i).succ) = w
      rw [row_build]
      exact funext (join_free _ _ _ _)
    · apply Subtype.ext
      change residual (build u w S).val (firstPivot (rowOf (build u w S))) = S.val
      rw [row_build]
      exact residual_join _ _ _ _
  right_inv A := Subtype.ext (join_residual A.property.1 _)


variable (p : ℕ) [Fact p.Prime]

/-- Base-`p` coding, least significant digit first. -/
def digits (n : ℕ) : Fin (p^n) ≃ (Fin n → ZMod p) :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => (ZMod.finEquiv p).toEquiv)

private theorem rank_zero (n : ℕ) : (digits p n).symm 0 = 0 := by
  apply Fin.ext
  change (∑ i : Fin n, (((ZMod.finEquiv p).symm (0 : ZMod p) : Fin p) : ℕ)*p^(i : ℕ)) = 0
  simp

private def nonzeroIndices (q : ℕ) [NeZero q] :
    Fin (q-1) ≃ {i : Fin q // i ≠ 0} where
  toFun i := ⟨⟨i.val+1, by have := i.isLt; omega⟩, fun he => by
    have := congrArg Fin.val he
    simp at this⟩
  invFun i := ⟨i.val.val-1, by
    have hl := i.val.isLt
    have hp : i.val.val ≠ 0 := fun h => i.property (Fin.ext h)
    omega⟩
  left_inv _ := Fin.ext (by simp)
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    have hp : i.val.val ≠ 0 := fun h => i.property (Fin.ext h)
    change i.val.val - 1 + 1 = i.val.val
    omega

private def rowDigits (n : ℕ) : Fin (p^(n+1)-1) ≃ Row (ZMod p) n :=
  (nonzeroIndices _).trans ((digits p (n+1)).subtypeEquiv (fun _ => by
    rw [← (digits p (n+1)).symm.injective.ne_iff, Equiv.symm_apply_apply, rank_zero]))

/-- The index of the first row varies fastest; the residual index varies slowest. -/
def count (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => count p h * p^(2*h) * (p^(2*h+1)-1)

private def unpack (h : ℕ) : Fin (count p (h+1)) ≃
    Fin (p^(2*h+1)-1) × Fin (p^(2*h)) × Fin (count p h) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
    (Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))))

/-- Executable mixed-radix unranking and its two-sided inverse, for all even sizes. -/
def catalogue : (h : ℕ) → Fin (count p h) ≃ Form (ZMod p) (2*h)
  | 0 => {
      toFun := fun _ => ⟨0, ⟨fun i => i.elim0, fun i => i.elim0⟩, by simp⟩
      invFun := fun _ => (0 : Fin 1)
      left_inv := fun i => @Subsingleton.elim (Fin 1) _ _ i
      right_inv := fun _ => Subtype.ext (Matrix.ext (fun i => i.elim0)) }
  | h+1 => (unpack p h).trans ((Equiv.prodCongr (rowDigits p (2*h))
      (Equiv.prodCongr (digits p (2*h)) (catalogue h))).trans stepEquiv)

/-- Every nonsingular alternating matrix occurs exactly once per catalogue. -/
theorem unique_index (h : ℕ) (A : Form (ZMod p) (2*h)) :
    ∃! i, catalogue p h i = A := (catalogue p h).bijective.existsUnique A

/-- Compatibility with the upper-triangular encoding used by the capacity proof. -/
def upper {k : ℕ} (A : Form (ZMod p) k) (ij : RandomForm.UpperPairs (Fin k)) : ZMod p :=
  A.val ij.val.1 ij.val.2

@[simp] theorem matrix_upper {k : ℕ} (A : Form (ZMod p) k) :
    ChartCore.matrix (upper p A) = A.val := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [ChartCore.matrix, upper, h]
  · simp [ChartCore.matrix, A.property.1.1]
  · simp [ChartCore.matrix, upper, h, h.not_gt, A.property.1.2 i j]

end Nonadditivity.DeterministicCatalogue
end

/- CapacityGap.DeterministicCatalogueLayout -/
section
/-! Placement of complete catalogues in the ambient alternating matrix.
The half-dimension `H` is used so that the padding consists of complete pairs. -/
namespace Nonadditivity.DeterministicCatalogue

open Matrix

def period (p h : ℕ) : ℕ := 2*h*count p h

/-- The logarithmic search bound includes every eligible positive width for odd primes. -/
def halfWidth (p H : ℕ) : ℕ :=
  Nat.findGreatest (fun h => period p h ≤ (2*H).sqrt) (Nat.log 2 (2*H)+1)

theorem width_fits (p H : ℕ) : period p (halfWidth p H) ≤ (2*H).sqrt :=
  Nat.findGreatest_spec (P := fun h => period p h ≤ (2*H).sqrt) (m := 0) (Nat.zero_le _) (by simp [period])

theorem count_lower (p : ℕ) (hp : 3 ≤ p) (h : ℕ) : 2^h ≤ count p h := by
  induction h with
  | zero => simp [count]
  | succ h ih =>
    have hp' : p ≤ p^(2*h+1) := le_self_pow₀ (by omega) (by omega)
    have hpow : 1 ≤ p^(2*h) := Nat.one_le_pow _ _ (by omega)
    have hmul := Nat.mul_le_mul ih hpow
    rw [Nat.mul_one] at hmul
    exact (pow_succ 2 h).le.trans (Nat.mul_le_mul hmul (by omega))

theorem width_maximal {p H h : ℕ} (hp : 3 ≤ p) (hh : period p h ≤ (2*H).sqrt) :
    h ≤ halfWidth p H := by
  apply Nat.le_findGreatest (P := fun x => period p x ≤ (2*H).sqrt) _ hh
  by_cases hz : h = 0
  · simp [hz]
  · have ha : count p h ≤ period p h := by
      unfold period
      simpa using Nat.mul_le_mul_right (count p h) (show 1 ≤ 2*h by omega)
    have he := Nat.le_log_of_pow_le (b := 2) (by decide)
      ((count_lower p hp h).trans (ha.trans (hh.trans (Nat.sqrt_le_self _))))
    omega

/-- Every prescribed catalogue width eventually fits. -/
theorem width_eventually {p H h : ℕ} (hp : 3 ≤ p) (large : (period p h)^2 ≤ 2*H) :
    h ≤ halfWidth p H := width_maximal hp (Nat.le_sqrt'.2 large)

def copies (p H : ℕ) : ℕ := H / (halfWidth p H * count p (halfWidth p H))

def paddingPairs (p H : ℕ) : ℕ := H % (halfWidth p H * count p (halfWidth p H))

theorem size (p H : ℕ) :
    copies p H * count p (halfWidth p H) * (2 * halfWidth p H) + paddingPairs p H*2 = 2*H := by
  have ha := Nat.div_add_mod H (halfWidth p H * count p (halfWidth p H))
  dsimp [copies, paddingPairs]
  linear_combination 2*ha

theorem padding_lt {p H : ℕ} (h : 0 < halfWidth p H * count p (halfWidth p H)) :
    2 * paddingPairs p H < period p (halfWidth p H) := by
  have he := Nat.mod_lt H h
  unfold paddingPairs period
  nlinarith

abbrev Key (p h q f : ℕ) :=
  (Fin (2*h) × (Fin q × Fin (count p h))) ⊕ (Fin 2 × Fin f)

private def flatKey (p h q f : ℕ) :
    Key p h q f ≃ Fin (q*count p h*(2*h) + f*2) :=
  (Equiv.sumCongr ((Equiv.prodComm _ _).trans ((Equiv.prodCongr finProdFinEquiv
    (Equiv.refl _)).trans finProdFinEquiv))
    ((Equiv.prodComm _ _).trans finProdFinEquiv)).trans finSumFinEquiv

/-- Natural coordinate order: cycle, catalogue rank, local coordinate; then padding pairs. -/
def site (p H : ℕ) : Fin (2*H) ≃ Key p (halfWidth p H) (copies p H) (paddingPairs p H) :=
  ((flatKey _ _ _ _).trans (finCongr (size p H))).symm

variable (p : ℕ) [Fact p.Prime]

private def pad : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, -1; 1, 0]

private theorem pad_alt : Alternating (pad p) := by
  constructor
  · intro i; fin_cases i <;> simp [pad]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [pad]

private theorem pad_det : (pad p).det = 1 := by simp [pad, det_fin_two_of]

/-- The two-site padding block in the orientation of the entry oracle. -/
def paddingForm : Form (ZMod p) 2 :=
  ⟨pad p, pad_alt p, by rw [pad_det]; exact one_ne_zero⟩

private def blocks (h q f : ℕ) : Matrix (Key p h q f) (Key p h q f) (ZMod p) :=
  fromBlocks (blockDiagonal fun id : Fin q × Fin (count p h) => (catalogue p h id.2).val)
    0 0 (blockDiagonal fun _ : Fin f => pad p)

private theorem diagonal_alt {K ι κ : Type*} [Field K] [DecidableEq κ]
    (M : κ → Matrix ι ι K) (hM : ∀ i, Alternating (M i)) :
    Alternating (blockDiagonal M) := by
  constructor
  · rintro ⟨i,k⟩
    exact (blockDiagonal_apply_eq _ _ _ _).trans ((hM k).1 i)
  · rintro ⟨i,k⟩ ⟨j,l⟩
    by_cases he : k = l
    · subst l; simp [(hM k).2 i j]
    · simp [blockDiagonal_apply', he, Ne.symm he]

private theorem blocks_alt (h q f : ℕ) : Alternating (blocks p h q f) := by
  have h₁ := diagonal_alt (fun i : Fin q × Fin (count p h) => (catalogue p h i.2).val)
    (fun i => (catalogue p h i.2).property.1)
  have h₂ := diagonal_alt (fun _ : Fin f => pad p) (fun _ => pad_alt p)
  constructor
  · rintro (i|i)
    · exact h₁.1 i
    · exact h₂.1 i
  · rintro (i|i) (j|j)
    · exact h₁.2 i j
    · simp [blocks]
    · simp [blocks]
    · exact h₂.2 i j

private theorem blocks_nonsingular (h q f : ℕ) : (blocks p h q f).det ≠ 0 := by
  rw [blocks, det_fromBlocks_zero₂₁, det_blockDiagonal, det_blockDiagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => (catalogue p h i.2).property.2))
    (Finset.prod_ne_zero_iff.mpr (fun _ _ => by simp [pad_det]))

/-- The ambient form in dimension `2*H`. The subtype certifies its alternation
and nonsingularity, including when all sites are padding. -/
def ambient (H : ℕ) : Form (ZMod p) (2*H) :=
  let M := blocks p (halfWidth p H) (copies p H) (paddingPairs p H)
  ⟨M.submatrix (site p H) (site p H),
    ⟨fun i => (blocks_alt p _ _ _).1 (site p H i),
     fun i j => (blocks_alt p _ _ _).2 (site p H i) (site p H j)⟩,
    by rw [det_submatrix_equiv_self]; exact blocks_nonsingular p _ _ _⟩

/-- Every copy contains the exact unranked form in its natural internal order. -/
theorem ambient_block (H : ℕ) (q : Fin (copies p H)) (k : Fin (count p (halfWidth p H)))
    (i j : Fin (2*halfWidth p H)) :
    (ambient p H).val ((site p H).symm (.inl (i,q,k))) ((site p H).symm (.inl (j,q,k))) =
      (catalogue p (halfWidth p H) k).val i j := by
  simp [ambient, blocks]


theorem ambient_padding_block (H : ℕ) (r : Fin (paddingPairs p H)) (i j : Fin 2) :
    (ambient p H).val ((site p H).symm (.inr (i,r))) ((site p H).symm (.inr (j,r))) =
      (paddingForm p).val i j := by simp [ambient, blocks, paddingForm]

theorem ambient_different_blocks (H : ℕ)
    (a b : Fin (copies p H) × Fin (count p (halfWidth p H))) (hab : a ≠ b)
    (i j : Fin (2*halfWidth p H)) :
    (ambient p H).val ((site p H).symm (.inl (i,a))) ((site p H).symm (.inl (j,b))) = 0 := by
  simp [ambient, blocks, blockDiagonal_apply', hab]

theorem ambient_different_padding (H : ℕ) (a b : Fin (paddingPairs p H)) (hab : a ≠ b) (i j : Fin 2) :
    (ambient p H).val ((site p H).symm (.inr (i,a))) ((site p H).symm (.inr (j,b))) = 0 := by
  simp [ambient, blocks, blockDiagonal_apply', hab]

theorem ambient_cross_padding (H : ℕ)
    (a : Fin (copies p H) × Fin (count p (halfWidth p H))) (i : Fin (2*halfWidth p H))
    (r : Fin (paddingPairs p H)) (j : Fin 2) :
    (ambient p H).val ((site p H).symm (.inl (i,a))) ((site p H).symm (.inr (j,r))) = 0 := by
  simp [ambient, blocks]

end Nonadditivity.DeterministicCatalogue
end

/- CapacityGap.DeterministicCatalogueCounting -/
section
/-! Exact counts in the same finite sets of upper entries as the probability bounds. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

open Finset
open scoped Classical

variable (p : ℕ) [Fact p.Prime]

def nonsingular (b : ℕ) := (ChartCore.singular (ZMod p) b)ᶜ

theorem mem_nonsingular {b : ℕ} (J : RandomForm.UpperPairs (Fin b) → ZMod p) :
    J ∈ nonsingular p b ↔ (ChartCore.matrix J).det ≠ 0 := by
  simp only [nonsingular, Finset.mem_compl, ChartCore.singular, mem_filter, mem_univ, true_and, not_not]
  exact LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.symm.trans
    LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero

/-- Identify the matrix subtype with the nonsingular upper-coordinate sample space. -/
def upperEquiv (b : ℕ) : Form (ZMod p) b ≃ ↥(nonsingular p b) where
  toFun A := ⟨upper p A, (mem_nonsingular p _).mpr (by simpa using A.property.2)⟩
  invFun J := ⟨ChartCore.matrix J.val, ⟨fun i => by simp [ChartCore.matrix],
    ChartCore.entry_skew J.val⟩, (mem_nonsingular p _).mp J.property⟩
  left_inv A := Subtype.ext (matrix_upper p A)
  right_inv J := by
    apply Subtype.ext
    funext ⟨⟨i,j⟩,hlt⟩
    simp [upper, ChartCore.matrix, hlt]

def rankEquiv (h : ℕ) : Fin (count p h) ≃ ↥(nonsingular p (2*h)) :=
  (catalogue p h).trans (upperEquiv p _)

theorem count_eq_card (h : ℕ) : count p h = (nonsingular p (2*h)).card := by
  simpa using Fintype.card_congr (rankEquiv p h)

private def selectedRanks (h : ℕ) (P : (RandomForm.UpperPairs (Fin (2*h)) → ZMod p) → Prop) :
    {k : Fin (count p h) // P (upper p (catalogue p h k))} ≃
    ↥((nonsingular p (2*h)).filter P) :=
  ((rankEquiv p h).subtypeEquiv (p := fun k => P (upper p (catalogue p h k)))
    (q := fun J => P J.val) (fun _ => Iff.rfl)).trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans
      (Equiv.subtypeEquivRight fun _ => Finset.mem_filter.symm))

private theorem count_filtered_classical (h : ℕ) (P : (RandomForm.UpperPairs (Fin (2*h)) → ZMod p) → Prop) :
    (univ.filter (fun k => P (upper p (catalogue p h k)))).card =
      ((nonsingular p (2*h)).filter P).card := by
  rw [← Fintype.card_subtype]
  simpa only [Fintype.card_coe] using Fintype.card_congr (selectedRanks p h P)

theorem count_filtered_ranks (h : ℕ) (P : (RandomForm.UpperPairs (Fin (2*h)) → ZMod p) → Prop)
    [dJ : DecidablePred P] [dk : DecidablePred (fun k => P (upper p (catalogue p h k)))] :
    (univ.filter (fun k => P (upper p (catalogue p h k)))).card = ((nonsingular p (2*h)).filter P).card := by
  let d₁ := fun k => Classical.propDecidable (P (upper p (catalogue p h k)))
  let d₂ := fun J => Classical.propDecidable (P J)
  exact (congrArg Finset.card (@Finset.filter_congr_decidable _ _ _ dk d₁)).trans
    ((count_filtered_classical p h P).trans
      (congrArg Finset.card (@Finset.filter_congr_decidable _ _ _ d₂ dJ)))

private def tagged {p h q f : ℕ} (P : Fin (count p h) → Prop) : Key p h q f → Prop
  | .inl (_,_,k) => P k
  | .inr _ => False

private def taggedKeys {p h q f : ℕ} (P : Fin (count p h) → Prop) :
    (Fin (2*h) × Fin q × {k // P k}) ≃ {i : Key p h q f // tagged P i} where
  toFun x := ⟨.inl (x.1,x.2.1,x.2.2.val), x.2.2.property⟩
  invFun
    | ⟨.inl (i,r,k),hk⟩ => (i,r,⟨k,hk⟩)
    | ⟨.inr _,hk⟩ => False.elim hk
  left_inv _ := rfl
  right_inv
    | ⟨.inl (_,_,_),_⟩ => rfl
    | ⟨.inr _,hk⟩ => False.elim hk

/-- A physical site belongs to a catalogue block whose upper entries satisfy `P`. -/
def sitePasses (H : ℕ)
    (P : (RandomForm.UpperPairs (Fin (2*halfWidth p H)) → ZMod p) → Prop) (i : Fin (2*H)) :
    Prop := tagged (fun k => P (upper p (catalogue p _ k))) (site p H i)

/-- Every selected form supplies one block in each copy; padding contributes no sites. -/
theorem passing_sites (H : ℕ)
    (P : (RandomForm.UpperPairs (Fin (2*halfWidth p H)) → ZMod p) → Prop) :
    (univ.filter (sitePasses p H P)).card =
      (2*halfWidth p H)*copies p H*((nonsingular p (2*halfWidth p H)).filter P).card := by
  let h := halfWidth p H
  let T := fun k => P (upper p (catalogue p h k))
  let e := ((site p H).subtypeEquiv (p := sitePasses p H P) (q := tagged T) (fun _ => Iff.rfl)).trans
    ((taggedKeys T).symm.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
      (selectedRanks p h P))))
  rw [← Fintype.card_subtype (sitePasses p H P)]
  have he := Fintype.card_congr e
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.mul_assoc] using he


/-- The complement consists exactly of the failing catalogue blocks and the padding pairs. -/
theorem exceptional_sites (H : ℕ)
    (P : (RandomForm.UpperPairs (Fin (2*halfWidth p H)) → ZMod p) → Prop) :
    (univ.filter (fun i => ¬sitePasses p H P i)).card =
      (2*halfWidth p H)*copies p H*((nonsingular p (2*halfWidth p H)).filter (fun J => ¬P J)).card +
      2*paddingPairs p H := by
  have hi := Finset.card_filter_add_card_filter_not (s := univ) (sitePasses p H P)
  have hj := Finset.card_filter_add_card_filter_not (s := nonsingular p (2*halfWidth p H)) P
  rw [passing_sites, card_univ, Fintype.card_fin] at hi
  rw [← count_eq_card] at hj
  have hz := size p H
  have ha := congrArg (fun x => (2*halfWidth p H)*copies p H*x) hj
  rw [Nat.mul_add] at ha
  rw [show copies p H * count p (halfWidth p H) * (2 * halfWidth p H) =
    (2 * halfWidth p H)* copies p H * count p (halfWidth p H) by ring] at hz
  omega

private theorem weight_fraction (w bad total tail bound m : ℕ) {δ : ℝ}
    (hN : 0 < (total : ℝ)) (hm : 0 < (m : ℝ)) (fit : w*total ≤ m)
    (pad : tail ≤ bound) (hz : (bad : ℝ) / total ≤ δ) :
    ((w*bad+tail : ℕ) : ℝ)/m ≤ δ + (bound : ℝ)/m := by
  have hb := (div_le_iff₀ hN).mp hz
  have hδ : 0 ≤ δ := (div_nonneg (Nat.cast_nonneg bad) hN.le).trans hz
  have hw : (w : ℝ)*total ≤ m := by exact_mod_cast fit
  have ht : (tail : ℝ) ≤ bound := by exact_mod_cast pad
  rw [div_le_iff₀ hm, add_mul, div_mul_cancel₀ _ hm.ne']
  push_cast
  linarith only [ht, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg w),
    mul_le_mul_of_nonneg_left hw hδ]

/-- Transfer a conditional catalogue failure frequency to a fraction of physical sites.
Even if every padding site fails, its contribution is at most `floor(sqrt(m))/m`. -/
theorem exceptional_site_fraction (H : ℕ) (hp : 3 ≤ p) (hh : 0 < halfWidth p H)
    (P : (RandomForm.UpperPairs (Fin (2*halfWidth p H)) → ZMod p) → Prop) {δ : ℝ}
    (hδ : ((((nonsingular p (2*halfWidth p H)).filter (fun J => ¬P J)).card : ℕ) : ℝ) /
      (nonsingular p (2*halfWidth p H)).card ≤ δ) :
    (((univ.filter (fun i => ¬sitePasses p H P i)).card : ℝ) / (2*H : ℕ)) ≤
      δ + ((2*H).sqrt : ℝ) / (2*H : ℕ) := by
  let h := halfWidth p H
  let N := nonsingular p (2*h)
  let B := (N.filter (fun J => ¬P J)).card
  have hc : 0 < count p h := (pow_pos (by decide : 0 < 2) _).trans_le (count_lower p hp h)
  have hw := width_fits p H
  have hpad := (padding_lt (show 0 < halfWidth p H * count p (halfWidth p H) from
    Nat.mul_pos hh hc)).le.trans hw
  have hN : 0 < (N.card : ℝ) := by exact_mod_cast (count_eq_card p h ▸ hc)
  have hH : 0 < 2*H := by
    by_contra! hz
    have h0 : (2*H).sqrt = 0 := by simp [show 2*H=0 by omega]
    rw [h0] at hw
    have hper : 0 < period p (halfWidth p H) := Nat.mul_pos (by omega) hc
    omega
  have hH' : 0 < ((2*H : ℕ) : ℝ) := by exact_mod_cast hH
  have hsize : (2*h)*copies p H*N.card ≤ 2*H := by
    rw [show N.card = count p h from (count_eq_card p h).symm]
    have he := size p H
    dsimp [h]
    calc
      _ = copies p H*count p (halfWidth p H)*(2*halfWidth p H) := by ring
      _ ≤ _ := he ▸ Nat.le_add_right _ _
  rw [exceptional_sites]
  exact weight_fraction _ B N.card _ _ _ hN hH' hsize hpad hδ

end Nonadditivity.DeterministicCatalogue
end
end

/- CapacityGap.CatalogueSharpParameters -/
section
/-! Starting widths and entropy shortfall in Supplemental Theorem S16. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

/-- Shortfall s_p in bits per good coordinate. -/
def sharpThresholdSize (p : ℕ) : ℕ := (period p (sharpHalfWidth p))^2

/-- The simpler sufficient cutoff stated in the Letter. -/
def letterThresholdSize (p : ℕ) : ℕ := (period p ((p^2+1)/2))^2

end Nonadditivity.DeterministicCatalogue
end
end


