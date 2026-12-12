-- Prove2me | Definitions.hex_6c.hex_4b.Def_HeilCompositeDeterminant
-- name    : HeilCompositeDeterminant
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T14:34:42.437478+00:00
-- url     : https://prove2.me/theorems/6c4b6ba6-5c02-5765-8799-e71a2cf397bf
-- title:
--   Heilbronn Giraudin module CompositeDeterminant
-- statement:
--   Module `CompositeDeterminant` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/CompositeDeterminant.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Definitions.hex_ff.hex_34.Def_HeilCompositeWindow
import Definitions.hex_60.hex_5a.Def_HeilDeterminantCoefficients
import Definitions.hex_18.hex_c4.Def_HeilRowCoefficientBounds
import Mathlib.Data.ZMod.Basic

namespace Heilbronn.CompositeWindow

open Polynomial

/-- A repeated-up-to-scalar row forces a three-by-three determinant to vanish.
This is the finite-field rank defect of the encoded column-zero residues. -/
theorem det_zero_of_row_smul {R : Type*} [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) (c : R)
    (h : ∀ j, A 2 j = c * A 0 j) : A.det = 0 := by
  rw [Matrix.det_fin_three]
  rw [h 0, h 1, h 2]
  ring

/-- The rank-deficient matrix shape in the source's zero-position column:
row zero is the squared norm, row one is a label-dependent base coefficient
multiple, and row two is a fixed trace coefficient times the same norm. -/
def zeroPositionMatrix {R : Type*} [CommRing R]
    (q c : Fin 3 → R) (d : R) : Matrix (Fin 3) (Fin 3) R :=
  fun i j => if i = 0 then q j else if i = 1 then c j * q j else d * q j

theorem zero_position_matrix_det {R : Type*} [CommRing R]
    (q c : Fin 3 → R) (d : R) :
    (zeroPositionMatrix q c d).det = 0 := by
  apply det_zero_of_row_smul (A := zeroPositionMatrix q c d) (c := d)
  intro j
  simp [zeroPositionMatrix]

/-- Multilinear expansion of a determinant when one row is a finite linear
combination of row vectors. This is the algebraic expansion used for the
Giraudin option sums. -/
theorem det_updateRow_finset_sum {R ι n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] [DecidableEq ι]
    (A : Matrix n n R) (j : n) (s : Finset ι) (c : ι → R)
    (v : ι → n → R) :
    (A.updateRow j (∑ i ∈ s, c i • v i)).det =
      ∑ i ∈ s, c i * (A.updateRow j (v i)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      change (A.updateRow j (0 : n → R)).det = 0
      rw [show (0 : n → R) = (0 : R) • (fun _ : n => (1 : R)) by ext; simp,
        Matrix.det_updateRow_smul]
      simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Matrix.det_updateRow_add,
        Matrix.det_updateRow_smul, ih, Finset.sum_insert hi]

/-- Expansion of a determinant with three rows that are independent finite
linear combinations of row vectors. -/
theorem det_threeRow_finset_sum {R ι₀ ι₁ ι₂ : Type*} [CommRing R]
    [DecidableEq ι₀] [DecidableEq ι₁] [DecidableEq ι₂]
    (A : Matrix (Fin 3) (Fin 3) R)
    (s₀ : Finset ι₀) (c₀ : ι₀ → R) (v₀ : ι₀ → Fin 3 → R)
    (s₁ : Finset ι₁) (c₁ : ι₁ → R) (v₁ : ι₁ → Fin 3 → R)
    (s₂ : Finset ι₂) (c₂ : ι₂ → R) (v₂ : ι₂ → Fin 3 → R) :
    (((A.updateRow 0 (∑ i ∈ s₀, c₀ i • v₀ i)).updateRow 1
        (∑ j ∈ s₁, c₁ j • v₁ j)).updateRow 2
        (∑ k ∈ s₂, c₂ k • v₂ k)).det =
      ∑ k ∈ s₂, c₂ k * ∑ j ∈ s₁, c₁ j *
        ∑ i ∈ s₀, c₀ i *
          (((A.updateRow 0 (v₀ i)).updateRow 1 (v₁ j)).updateRow 2
            (v₂ k)).det := by
  classical
  rw [det_updateRow_finset_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.updateRow_comm (A.updateRow 0 (∑ i ∈ s₀, c₀ i • v₀ i))
    (by decide : (1 : Fin 3) ≠ 2) _ (v₂ k)]
  rw [det_updateRow_finset_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  congr 2
  rw [Matrix.updateRow_comm A (by decide : (0 : Fin 3) ≠ 2)
    (∑ i ∈ s₀, c₀ i • v₀ i) (v₂ k)]
  rw [Matrix.updateRow_comm (A.updateRow 2 (v₂ k))
    (by decide : (0 : Fin 3) ≠ 1) _ (v₁ j)]
  rw [det_updateRow_finset_sum]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1

/-- Coefficient extraction after independent monomial-option sums in each
of the three rows. This is the nonuniform-index analogue needed for the
source's three Giraudin word families. -/
theorem coeff_det_three_row_monomial_sums {R A B C : Type*} [CommRing R]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (s₀ : Finset A) (s₁ : Finset B) (s₂ : Finset C)
    (p₀ : A → ℕ) (p₁ : B → ℕ) (p₂ : C → ℕ)
    (d₀ : A → Fin 3 → R) (d₁ : B → Fin 3 → R) (d₂ : C → Fin 3 → R)
    (u : ℕ) :
    (Matrix.of (fun i j : Fin 3 =>
      if i = 0 then ∑ a ∈ s₀, Polynomial.monomial (p₀ a) (d₀ a j) else
      if i = 1 then ∑ b ∈ s₁, Polynomial.monomial (p₁ b) (d₁ b j) else
        ∑ c ∈ s₂, Polynomial.monomial (p₂ c) (d₂ c j))).det.coeff u =
      ∑ c ∈ s₂, ∑ b ∈ s₁, ∑ a ∈ s₀,
        if p₀ a + p₁ b + p₂ c = u then
          (Matrix.of (fun i j : Fin 3 =>
            if i = 0 then d₀ a j else if i = 1 then d₁ b j else d₂ c j)).det
        else 0 := by
  classical
  let v₀ : A → Fin 3 → Polynomial R := fun a j => Polynomial.monomial (p₀ a) (d₀ a j)
  let v₁ : B → Fin 3 → Polynomial R := fun b j => Polynomial.monomial (p₁ b) (d₁ b j)
  let v₂ : C → Fin 3 → Polynomial R := fun c j => Polynomial.monomial (p₂ c) (d₂ c j)
  let M : Matrix (Fin 3) (Fin 3) (Polynomial R) := Matrix.of (fun i j =>
      if i = 0 then ∑ a ∈ s₀, v₀ a j else
      if i = 1 then ∑ b ∈ s₁, v₁ b j else
        ∑ c ∈ s₂, v₂ c j)
  have hM : M = (((0 : Matrix (Fin 3) (Fin 3) (Polynomial R)).updateRow 0
      (∑ a ∈ s₀, (1 : Polynomial R) • v₀ a)).updateRow 1
      (∑ b ∈ s₁, (1 : Polynomial R) • v₁ b)).updateRow 2
      (∑ c ∈ s₂, (1 : Polynomial R) • v₂ c) := by
    ext i j
    fin_cases i <;> simp [M, v₀, v₁, v₂, Matrix.updateRow_apply]
  rw [show (Matrix.of (fun i j : Fin 3 =>
      if i = 0 then ∑ a ∈ s₀, Polynomial.monomial (p₀ a) (d₀ a j) else
      if i = 1 then ∑ b ∈ s₁, Polynomial.monomial (p₁ b) (d₁ b j) else
        ∑ c ∈ s₂, Polynomial.monomial (p₂ c) (d₂ c j)) :
        Matrix (Fin 3) (Fin 3) (Polynomial R)) = M from rfl]
  rw [hM, det_threeRow_finset_sum]
  simp only [one_mul]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro a ha
  let P : Matrix (Fin 3) (Fin 3) (Polynomial R) := Matrix.of (fun i j =>
    if i = 0 then v₀ a j else if i = 1 then v₁ b j else v₂ c j)
  let D : Matrix (Fin 3) (Fin 3) R := Matrix.of (fun i j =>
    if i = 0 then d₀ a j else if i = 1 then d₁ b j else d₂ c j)
  have hP : P = Matrix.of (fun i j =>
      Polynomial.monomial (if i = 0 then p₀ a else if i = 1 then p₁ b else p₂ c)
        (D i j)) := by
    ext i j
    fin_cases i <;> simp [P, D, v₀, v₁, v₂]
  have hU : (((0 : Matrix (Fin 3) (Fin 3) (Polynomial R)).updateRow 0
      (v₀ a)).updateRow 1 (v₁ b)).updateRow 2 (v₂ c) = P := by
    ext i j
    fin_cases i <;> simp [P, v₀, v₁, v₂, Matrix.updateRow_apply]
  rw [hU, hP, OAI.Problem355.DigitCoefficients.det_monomial_rows]
  simp [Polynomial.coeff_monomial, D]

#print axioms Heilbronn.CompositeWindow.coeff_det_three_row_monomial_sums

/-- Integer determinant exclusion at the Giraudin modulus. The coefficient
hypothesis is the nonvanishing part of the uniform encoding lemma, not a
hypothesis on the determinant residue that this theorem excludes. -/
theorem exclude_det {r k : ℕ} {B : ℤ} (hB : 0 < B) (hrB : (r : ℤ) ∣ B)
    (P : Matrix (Fin 3) (Fin 3) ℤ[X]) (L : Fin 3 → ℤ) (hL : ∀ i, 0 ≤ L i)
    (hbase : 100 * (6 * (k : ℤ)^2 * L 0 * L 1 * L 2) ≤ B - 1)
    (hP : ∀ i j v, v < k → |(P i j).coeff v| ≤ L i)
    (hencoding : ((P.det.coeff (k - 1) : ℤ) : ZMod r) ≠ 0)
    (T : Matrix (Fin 3) (Fin 3) ℤ)
    (hT : ∀ i j, T i j ≡ (P i j).eval B [ZMOD (r : ℤ) * B^(k - 1)]) :
    B^(k - 1) < 2 * |T.det| := by
  let m := k - 1
  let A := 6 * (k : ℤ)^2 * L 0 * L 1 * L 2
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hL 0)) (hL 1)) (hL 2)
  have hc : ∀ j < m, |P.det.coeff j| ≤ A := fun j hj =>
    HeilbronnFive.determinant_coefficient_bound P L hL k j (by dsimp [m] at hj; omega) hP
  have hnd : ¬ (r : ℤ) ∣ P.det.coeff m := by
    exact fun hh => hencoding ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hh)
  have heval : T.det ≡ P.det.eval B [ZMOD (r : ℤ) * B^m] := by
    rw [Matrix.det_fin_three, Matrix.det_fin_three]
    simp only [eval_add, eval_sub, eval_mul]
    exact (((((hT 0 0 |>.mul (hT 1 1) |>.mul (hT 2 2)).sub
      (hT 0 0 |>.mul (hT 1 2) |>.mul (hT 2 1))).sub
      (hT 0 1 |>.mul (hT 1 0) |>.mul (hT 2 2))).add
      (hT 0 1 |>.mul (hT 1 2) |>.mul (hT 2 0))).add
      (hT 0 2 |>.mul (hT 1 0) |>.mul (hT 2 1))).sub
      (hT 0 2 |>.mul (hT 1 1) |>.mul (hT 2 0))
  rw [P.det.eval_eq_sum_range' (n := m + (P.det.natDegree + 1)) (by omega)] at heval
  exact exclude_of_coefficients B r A m P.det.natDegree P.det.coeff hB hrB
    (by change 100 * A ≤ B - 1 at hbase; linarith) hc hnd T.det heval

/-- Coefficientwise reduction of the determinant polynomial commutes with taking
its designated coefficient. This connects the integer lift to the finite-field
encoding, without choosing any special integer representatives. -/
theorem cast_det_coeff {r : ℕ} (P : Matrix (Fin 3) (Fin 3) ℤ[X]) (v : ℕ) :
    (P.det.coeff v : ZMod r) =
      (P.map (Polynomial.map (Int.castRingHom (ZMod r)))).det.coeff v := by
  have h := (Polynomial.mapRingHom (Int.castRingHom (ZMod r))).map_det P
  change Polynomial.map (Int.castRingHom (ZMod r)) P.det = _ at h
  rw [show (mapRingHom (Int.castRingHom (ZMod r))).mapMatrix P =
      P.map (Polynomial.map (Int.castRingHom (ZMod r)) ) from rfl] at h
  rw [← h, Polynomial.coeff_map]
  rfl

end Heilbronn.CompositeWindow

#print axioms Heilbronn.CompositeWindow.det_zero_of_row_smul
#print axioms Heilbronn.CompositeWindow.zero_position_matrix_det
#print axioms Heilbronn.CompositeWindow.det_updateRow_finset_sum
#print axioms Heilbronn.CompositeWindow.det_threeRow_finset_sum
#print axioms Heilbronn.CompositeWindow.exclude_det


