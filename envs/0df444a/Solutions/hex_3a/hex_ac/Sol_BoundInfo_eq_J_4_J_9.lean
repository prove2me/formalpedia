-- Prove2me | solution 1 for BoundInfo.eq_J_4_J_9
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:29:24.97012+00:00
-- url     : https://prove2.me/submissions/0d64b20c-a45b-4a9a-8c5d-82a3aa5a6ec7

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_d2.hex_22.Def_BoundInfo_PauwelsTableI
import Definitions.hex_b9.hex_36.Def_BoundInfo_QuantumStates

set_option autoImplicit false

open Classical
open BoundInfo Matrix Kronecker

noncomputable def aR (x : Fin 2) (i : ZMod 3) : ℝ :=
  if x = 0 then (if i = 0 then 0 else if i = 1 then 1 / 2 else 1)
  else 1 - (if i = 0 then 0 else if i = 1 then 1 / 2 else 1)

noncomputable def bR (y : Fin 2) (i : ZMod 3) : ℝ :=
  if y = 0 then (if i = 0 then 1 else if i = 1 then 1 / 2 else 0)
  else 1 - (if i = 0 then 1 else if i = 1 then 1 / 2 else 0)

noncomputable def pR (α : ℝ) (v : (ZMod 3 × ZMod 3) × Fin 7) : ℝ :=
    if v.2 = 0 then Real.sqrt (2 / 7) * (if v.1.1 = v.1.2 then (Real.sqrt 3)⁻¹ else 0)
    else if v.1 = flagPair v.2 then
      (if (v.2 : ℕ) ≤ 3 then Real.sqrt (α / 21) else Real.sqrt ((5 - α) / 21))
    else 0

noncomputable def p2 (α : ℝ) (v : (ZMod 3 × ZMod 3) × Fin 7) : ℝ :=
    if v.2 = 0 then  (if v.1.1 = v.1.2 then 2 / 21 else 0)
    else if v.1 = flagPair v.2 then
      (if (v.2 : ℕ) ≤ 3 then α / 21 else (5 - α) / 21)
    else 0

lemma pR_sq (α : ℝ) (h0 : 0 ≤ α) (h5 : α ≤ 5) (v) : pR α v * pR α v = p2 α v := by
  unfold pR p2
  split_ifs
  · rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num), ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  · simp
  · exact Real.mul_self_sqrt (by positivity)
  · exact Real.mul_self_sqrt (div_nonneg (by linarith) (by norm_num))
  · simp

lemma adapted_eq (α : ℝ) (h0 : 0 ≤ α) (h5 : α ≤ 5) (x y : Fin 2) (z : Option (Fin 2)) :
    adaptedLaw α (x, y, z) =
      ∑ v : (ZMod 3 × ZMod 3) × Fin 7, aR x v.1.1 * bR y v.1.2 * adaptedProb α z v.2 * p2 α v := by
  have hp : ∀ v, purification α v = ((pR α v : ℝ) : ℂ) := by
    intro v
    unfold purification pR phiVec
    split_ifs <;> simp
  have ha : aliceEffect x = Matrix.diagonal (fun i => ((aR x i : ℝ) : ℂ)) := by
    unfold aliceEffect aR
    congr 1; funext i
    split_ifs <;> simp
  have hb : bobEffect y = Matrix.diagonal (fun i => ((bR y i : ℝ) : ℂ)) := by
    unfold bobEffect bR
    congr 1; funext i
    split_ifs <;> simp
  unfold adaptedLaw eveEffect
  simp only [ha, hb, Matrix.diagonal_kronecker_diagonal, dotProduct, Matrix.mulVec_diagonal,
    Pi.star_apply, hp, Complex.re_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← pR_sq α h0 h5]
  simp
  ring

lemma sum3 (f : ZMod 3 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 := by
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma z10 : (1 : ZMod 3) ≠ 0 := by decide
lemma z20 : (2 : ZMod 3) ≠ 0 := by decide
lemma z21 : (2 : ZMod 3) ≠ 1 := by decide
lemma z01 : (0 : ZMod 3) ≠ 1 := by decide
lemma z02 : (0 : ZMod 3) ≠ 2 := by decide
lemma z12 : (1 : ZMod 3) ≠ 2 := by decide

lemma vals (α : ℝ) (h2 : 2 ≤ α) (h4 : α ≤ 4) :
    (∀ x y : Fin 2, adaptedLaw α (x, y, some 0) =
      (!![11 / 210, 1 / 42; 1 / 42, 0] : Matrix (Fin 2) (Fin 2) ℝ) x y) ∧
    (∀ x y : Fin 2, adaptedLaw α (x, y, some 1) =
      (!![0, 1 / 42; 1 / 42, 11 / 210] : Matrix (Fin 2) (Fin 2) ℝ) x y) ∧
    (∀ x y : Fin 2, adaptedLaw α (x, y, none) =
      (!![22 / 105, 4 / 21; 4 / 21, 22 / 105] : Matrix (Fin 2) (Fin 2) ℝ) x y) := by
  have hα : α ≠ 0 := by linarith
  have hβ : 5 - α ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> intro x y <;> rw [adapted_eq α (by linarith) (by linarith)] <;>
    simp only [Fintype.sum_prod_type, sum3] <;>
    fin_cases x <;> fin_cases y <;>
    simp [Fin.sum_univ_succ, aR, bR, p2, adaptedProb, flagPair, z10, z20, z21, z01, z02, z12] <;>
    (try field_simp) <;> (try ring)

lemma s21 : Real.sqrt 21 * Real.sqrt 21 = 21 := Real.mul_self_sqrt (by norm_num)

lemma hD : gD (1 / 2 - Real.sqrt 21 / 42) = 11 / 21 := by
  unfold gD; nlinarith [s21]

lemma hT : (1 / 2 - Real.sqrt 21 / 42) * (1 - (1 / 2 - Real.sqrt 21 / 42)) = 5 / 21 := by
  nlinarith [s21]

lemma hDelta : gDelta (1 / 2 - Real.sqrt 21 / 42) = 1 / 2 - Real.sqrt 21 / 22 := by
  unfold gDelta; rw [hD]; field_simp; nlinarith [s21]

theorem solution (α : ℝ) (h₂ : 2 ≤ α) (h₄ : α ≤ 4) :
    (∀ z k, 0 ≤ adaptedProb α z k) ∧ (∀ k, ∑ z, adaptedProb α z k = 1) ∧
    (∀ x y : Fin 2, adaptedLaw α (x, y, some 0) =
      (!![11 / 210, 1 / 42; 1 / 42, 0] : Matrix (Fin 2) (Fin 2) ℝ) x y) ∧
    (∀ x y : Fin 2, adaptedLaw α (x, y, some 1) =
      (!![0, 1 / 42; 1 / 42, 11 / 210] : Matrix (Fin 2) (Fin 2) ℝ) x y) ∧
    (∀ x y : Fin 2, adaptedLaw α (x, y, none) =
      (!![22 / 105, 4 / 21; 4 / 21, 22 / 105] : Matrix (Fin 2) (Fin 2) ℝ) x y) ∧
    adaptedLaw α = gSource (1 / 2 - Real.sqrt 21 / 42) (4 / 5) ∧
    gDelta (1 / 2 - Real.sqrt 21 / 42) = 1 / 2 - Real.sqrt 21 / 22 ∧
    2 * gDelta (1 / 2 - Real.sqrt 21 / 42) = 1 - Real.sqrt 21 / 11 ∧
    1 - Real.sqrt 21 / 11 < 4 / 5 ∧ (4 / 5 : ℝ) < 100 / 121 ∧
    4 * gDelta (1 / 2 - Real.sqrt 21 / 42) * (1 - gDelta (1 / 2 - Real.sqrt 21 / 42)) =
      100 / 121 := by
  obtain ⟨v0, v1, vn⟩ := vals α h₂ h₄
  have hs0 : 0 ≤ Real.sqrt 21 := Real.sqrt_nonneg _
  have a1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have a0 : 0 < α⁻¹ := inv_pos.mpr (by linarith)
  have b1 : (5 - α)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have b0 : 0 < (5 - α)⁻¹ := inv_pos.mpr (by linarith)
  refine ⟨?_, ?_, v0, v1, vn, ?_, hDelta, ?_, ?_, by norm_num, ?_⟩
  · intro z k
    rcases z with _ | l
    · fin_cases k <;> simp [adaptedProb] <;> nlinarith
    · fin_cases l <;> fin_cases k <;> simp [adaptedProb] <;> nlinarith
  · intro k
    rw [Fintype.sum_option, Fin.sum_univ_two]
    simp [adaptedProb]
  · funext ⟨x, y, z⟩
    rcases z with _ | l
    · rw [vn]
      unfold gSource gLatentSlice bec
      rw [Fin.sum_univ_two, hD, hT]
      fin_cases x <;> fin_cases y <;> simp <;> norm_num
    · fin_cases l
      · show adaptedLaw α (x, y, some 0) = _
        rw [v0]
        unfold gSource gLatentSlice bec
        rw [Fin.sum_univ_two, hD, hT]
        fin_cases x <;> fin_cases y <;> simp <;> norm_num
      · show adaptedLaw α (x, y, some 1) = _
        rw [v1]
        unfold gSource gLatentSlice bec
        rw [Fin.sum_univ_two, hD, hT]
        fin_cases x <;> fin_cases y <;> simp <;> norm_num
  · rw [hDelta]; ring
  · nlinarith [s21]
  · rw [hDelta]; nlinarith [s21]
