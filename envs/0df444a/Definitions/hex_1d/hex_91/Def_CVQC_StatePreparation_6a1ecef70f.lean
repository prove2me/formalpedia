-- Prove2me | Definitions.hex_1d.hex_91.Def_CVQC_StatePreparation_6a1ecef70f
-- name    : CVQC_StatePreparation_6a1ecef70f
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T19:33:07.104623+00:00
-- url     : https://prove2.me/theorems/1d91c9fa-65df-5b01-8e3c-20245e8e5af2
-- title:
--   Hadamard–nonlocality dephasing and honest score concentration
-- statement:
--   - **HN Dephasing Estimate.** Total Born mass of an ensemble retaining all of its classical records.
--   - **Source Twirl.** The (n)-step prefix of the source twirl, with the first map acting last.
--   - **Source Moment.** Given one exact-drift transition of the source counter process, the failure-count weight is compensated by the improvement in the test-score weight. The remaining factor is the centered three-point test moment.
--   - **RSP Honest Concentration.** The finite ideal honest trial has three events, a keep, a lost test, and a won test.
--
--   The corresponding formal source files are [Lem_QSampVerif_RSPScoreComplexity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPScoreComplexity.lean), [Lem_QSampVerif_HNDephasingEstimate](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNDephasingEstimate.lean), [Lem_QSampVerif_SourceTwirl](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourceTwirl.lean), [Lem_QSampVerif_SourceMoment](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourceMoment.lean), [Lem_QSampVerif_RSPHonestConcentration](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestConcentration.lean), [Lem_QSampVerif_RSPHonestRoundedConcentration](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPHonestRoundedConcentration.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPScoreComplexity.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_16.hex_3c.Def_CVQC_StatePreparation_acb4759610
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Mathlib
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.SubGaussian
import Definitions.hex_5f.hex_f7.Def_CVQC_ExistingTheory_d25d2fb5c8


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPScoreComplexity


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity
open UnaryTupleArithmetic

private theorem cvqcPrivate1_squareProgram {k : ℕ} {p : (Fin k → ℕ) → ℕ} (h : HasProgram p) :
    HasProgram (fun a => p a ^ 2) := by
  simpa only [pow_two] using UnaryTupleArithmetic.mul h h

theorem rspScoreDecisionOfCounts_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ P N d tests wins : ℕ,
      f (tup [unary P, unary N, unary d, unary tests, unary wins]) =
        unary (rspScoreDecisionOfCounts P N d tests wins).toNat := by
  let left (a : Fin 5 → ℕ) := 8 * a 0 * a 3
  let addends (a : Fin 5 → ℕ) := 192 * a 0 * a 4 + 24 * a 2 ^ 2 * a 1
  let offset (a : Fin 5 → ℕ) := 176 * a 0 * a 3
  have hLeft : HasProgram left := mul (mul (constant 8) (argument 0)) (argument 3)
  have hAddends : HasProgram addends := add
    (mul (mul (constant 192) (argument 0)) (argument 4))
    (mul (mul (constant 24) (cvqcPrivate1_squareProgram (argument 2))) (argument 1))
  have hOffset : HasProgram offset := mul (mul (constant 176) (argument 0)) (argument 3)
  have hDecision : HasProgram (fun a : Fin 5 → ℕ =>
      if addends a < offset a then 0
      else if (addends a - offset a) ^ 2 < 2 * left a ^ 2 then 0 else 1) :=
    ifLt hAddends hOffset (constant 0)
      (ifLt (cvqcPrivate1_squareProgram (sub hAddends hOffset)) (mul (constant 2) (cvqcPrivate1_squareProgram hLeft))
        (constant 0) (constant 1))
  obtain ⟨f, hf, hSpec⟩ := hDecision
  refine ⟨f, hf, fun P N d tests wins => ?_⟩
  let a : Fin 5 → ℕ := ![P, N, d, tests, wins]
  have hInput : input a = tup [unary P, unary N, unary d, unary tests, unary wins] := by rfl
  rw [← hInput, hSpec]
  apply congrArg unary
  change (if 192 * P * wins + 24 * d ^ 2 * N < 176 * P * tests then 0
      else if (192 * P * wins + 24 * d ^ 2 * N - 176 * P * tests) ^ 2 < 2 * (8 * P * tests) ^ 2
      then 0 else 1) = (rspScoreDecisionOfCounts P N d tests wins).toNat
  unfold rspScoreDecisionOfCounts
  split_ifs with h₀ h₁
  · have h : ¬176 * P * tests ≤ 192 * P * wins + 24 * d ^ 2 * N := Nat.not_le_of_gt h₀
    simp [h]
  · have h : ¬2 * (8 * P * tests) ^ 2 ≤ (192 * P * wins + 24 * d ^ 2 * N - 176 * P * tests) ^ 2 :=
      Nat.not_le_of_gt h₁
    simp [h, h₁]
  · simp [h₁, Nat.le_of_not_gt h₀, Nat.le_of_not_gt h₁]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNDephasingEstimate


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private theorem cvqcPrivate2_bornWeight_abs_sub_le {A : Type*} [Fintype A] (u v : A → ℂ)
    (K D : ℝ) (_hK : 0 ≤ K) (hu : bornWeight u ≤ K) (hv : bornWeight v ≤ K)
    (hD : bornWeight (u - v) ≤ D) :
    |bornWeight u - bornWeight v| ≤ (2 * Real.sqrt K) * Real.sqrt D := by
  let d (i : A) : ℝ := ‖u i - v i‖
  let m (i : A) : ℝ := ‖u i‖ + ‖v i‖
  have hPoint (i : A) : |‖u i‖ ^ 2 - ‖v i‖ ^ 2| ≤ d i * m i := by
    rw [show ‖u i‖ ^ 2 - ‖v i‖ ^ 2 = (‖u i‖ - ‖v i‖) * m i by dsimp [m]; ring,
      abs_mul, abs_of_nonneg (by dsimp [m]; positivity : 0 ≤ m i)]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (u i) (v i)) (by dsimp [m]; positivity)
  have hM : ∑ i, m i ^ 2 ≤ 4 * K := by
    calc
      _ ≤ ∑ i, (2 * ‖u i‖ ^ 2 + 2 * ‖v i‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        dsimp [m]
        nlinarith [sq_nonneg (‖u i‖ - ‖v i‖)]
      _ = 2 * bornWeight u + 2 * bornWeight v := by simp only [bornWeight, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by linarith
  have hRoot : Real.sqrt (4 * K) = 2 * Real.sqrt K := by
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), show Real.sqrt 4 = 2 by norm_num]
  have hS : ∑ i, d i ^ 2 ≤ D := hD
  change |(∑ i, ‖u i‖ ^ 2) - (∑ i, ‖v i‖ ^ 2)| ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |‖u i‖ ^ 2 - ‖v i‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, d i * m i := Finset.sum_le_sum fun i _ => hPoint i
    _ ≤ Real.sqrt (∑ i, d i ^ 2) * Real.sqrt (∑ i, m i ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ d m
    _ ≤ Real.sqrt D * Real.sqrt (4 * K) := by gcongr
    _ = _ := by rw [hRoot, mul_comm]

/-- Total Born mass of an ensemble retaining all of its classical records. -/
noncomputable def dephasingEnsembleWeight {R A : Type*} [Fintype R] [Fintype A] (φ : R → A → ℂ) : ℝ :=
  ∑ r, bornWeight (φ r)

private theorem cvqcPrivate2_dephasingEnsembleWeight_abs_sub_le {R A : Type*} [Fintype R] [Fintype A]
    (u v : R → A → ℂ) (K D : ℝ) (hK : 0 ≤ K)
    (hu : dephasingEnsembleWeight u ≤ K) (hv : dephasingEnsembleWeight v ≤ K)
    (hD : dephasingEnsembleWeight (fun r => u r - v r) ≤ D) :
    |dephasingEnsembleWeight u - dephasingEnsembleWeight v| ≤ 2 * Real.sqrt K * Real.sqrt D := by
  have h := cvqcPrivate2_bornWeight_abs_sub_le (fun p : R × A => u p.1 p.2) (fun p : R × A => v p.1 p.2) K D hK
  simp only [bornWeight, Fintype.sum_prod_type, Pi.sub_apply] at h
  exact h hu hv hD

private theorem cvqcPrivate2_detectorLipschitz {R A C : Type*} [Fintype R] [Fintype A] [Fintype C]
    (M : (A → ℂ) →ₗ[ℂ] (C → ℂ)) (hM : ∀ u, bornWeight (M u) ≤ bornWeight u)
    (u v : R → A → ℂ) (K D : ℝ) (hK : 0 ≤ K)
    (hu : dephasingEnsembleWeight u ≤ K) (hv : dephasingEnsembleWeight v ≤ K)
    (hD : dephasingEnsembleWeight (fun r => u r - v r) ≤ D) :
    |dephasingEnsembleWeight (fun r => M (u r)) - dephasingEnsembleWeight (fun r => M (v r))| ≤
      2 * Real.sqrt K * Real.sqrt D := by
  have hWeight (w : R → A → ℂ) : dephasingEnsembleWeight (fun r => M (w r)) ≤ dephasingEnsembleWeight w :=
    Finset.sum_le_sum fun r _ => hM (w r)
  apply cvqcPrivate2_dephasingEnsembleWeight_abs_sub_le _ _ K D hK ((hWeight u).trans hu) ((hWeight v).trans hv)
  simp only [← map_sub]
  exact (hWeight _).trans hD

private theorem cvqcPrivate2_detector_unit_phase {R A C : Type*} [Fintype R] [Fintype C]
    (M : (A → ℂ) →ₗ[ℂ] (C → ℂ)) (u : R → A → ℂ) (c : ℂ) (hc : ‖c‖ = 1) :
    dephasingEnsembleWeight (fun r => M (c • u r)) = dephasingEnsembleWeight (fun r => M (u r)) := by
  simp only [dephasingEnsembleWeight, bornWeight, map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]

/-- The three source consistency insertions and three representation
intertwining estimates bound detection of the flag reflection. The POVM
is represented by its acceptance amplitude contraction. -/
theorem flag_dephasing_six_steps {R A H C : Type*}
    [Fintype R] [Fintype A] [Fintype H] [Fintype C]
    (φ : R → A → ℂ) (V : (A → ℂ) →ₗ[ℂ] (H → ℂ))
    (U : Fin 3 → (A → ℂ) →ₗ[ℂ] (A → ℂ))
    (P : Fin 3 → (H → ℂ) →ₗ[ℂ] (H → ℂ))
    (F : (H → ℂ) →ₗ[ℂ] (H → ℂ)) (M : (H → ℂ) →ₗ[ℂ] (C → ℂ))
    (hV : ∀ u, bornWeight (V u) = bornWeight u)
    (hU : ∀ i u, bornWeight (U i u) = bornWeight u)
    (hP : ∀ i u, bornWeight (P i u) = bornWeight u)
    (hF : ∀ u, bornWeight (F u) = bornWeight u)
    (hM : ∀ u, bornWeight (M u) ≤ bornWeight u)
    (c : ℂ) (hc : ‖c‖ = 1) (hProduct : ∀ u, F (P 0 (P 1 u)) = c • P 2 u)
    (ε : Fin 3 → ℝ) (δ : Fin 3 → ℝ)
    (hDefect : ∀ i, dephasingEnsembleWeight
      (fun r => V (U i (φ r)) - P i (V (φ r))) ≤ δ i)
    (hX : |dephasingEnsembleWeight (fun r => M (F (V (φ r)))) -
      dephasingEnsembleWeight (fun r => M (F (V (U 0 (φ r)))))| ≤ ε 0)
    (hZ : |dephasingEnsembleWeight (fun r => M (F (P 0 (V (φ r))))) -
      dephasingEnsembleWeight (fun r => M (F (P 0 (V (U 1 (φ r))))))| ≤ ε 1)
    (hY : |dephasingEnsembleWeight (fun r => M (V (U 2 (φ r)))) -
      dephasingEnsembleWeight (fun r => M (V (φ r)))| ≤ ε 2) :
    |dephasingEnsembleWeight (fun r => M (F (V (φ r)))) -
      dephasingEnsembleWeight (fun r => M (V (φ r)))| ≤
      ∑ i, (ε i + 2 * Real.sqrt (dephasingEnsembleWeight φ) * Real.sqrt (δ i)) := by
  let K := dephasingEnsembleWeight φ
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let C₀ := M.comp F
  let C₁ := C₀.comp (P 0)
  have hC₀ (u) : bornWeight (C₀ u) ≤ bornWeight u := by simpa [C₀, hF] using hM (F u)
  have hC₁ (u) : bornWeight (C₁ u) ≤ bornWeight u := by simpa [C₁, hP] using hC₀ (P 0 u)
  have hReplace (i : Fin 3) (T : (H → ℂ) →ₗ[ℂ] (C → ℂ))
      (hT : ∀ u, bornWeight (T u) ≤ bornWeight u) :
      |dephasingEnsembleWeight (fun r => T (V (U i (φ r)))) -
        dephasingEnsembleWeight (fun r => T (P i (V (φ r))))| ≤
        2 * Real.sqrt K * Real.sqrt (δ i) := by
    apply cvqcPrivate2_detectorLipschitz T hT _ _ K (δ i) hK _ _ (hDefect i)
    · simp only [K, dephasingEnsembleWeight, hV, hU, le_rfl]
    · simp only [K, dephasingEnsembleWeight, hP, hV, le_rfl]
  have h₁ := hReplace 0 C₀ hC₀
  have h₃ := hReplace 1 C₁ hC₁
  have h₄ := hReplace 2 M hM
  simp only [C₀, C₁, LinearMap.comp_apply] at h₁ h₃
  rw [abs_sub_comm] at h₄
  have hPha : dephasingEnsembleWeight (fun r => M (F (P 0 (P 1 (V (φ r)))))) =
      dephasingEnsembleWeight (fun r => M (P 2 (V (φ r)))) := by
    simp only [hProduct]
    exact cvqcPrivate2_detector_unit_phase M _ c hc
  rw [← hPha] at h₄
  rw [Fin.sum_univ_three]
  apply abs_le.mpr
  have hX' := abs_le.mp hX
  have hZ' := abs_le.mp hZ
  have hY' := abs_le.mp hY
  have h₁' := abs_le.mp h₁
  have h₃' := abs_le.mp h₃
  have h₄' := abs_le.mp h₄
  dsimp only [K] at h₁' h₃' h₄'
  constructor <;> linarith only [hX'.1, hX'.2, hZ'.1, hZ'.2, hY'.1, hY'.2,
    h₁'.1, h₁'.2, h₃'.1, h₃'.2, h₄'.1, h₄'.2]

/-- Transporting both acceptance experiments to the matching question
allows insertion of the reflected observable despite arbitrary retained reports. -/
theorem detector_insert_via_matched_question {R A C : Type*} [Fintype R] [Fintype A] [Fintype C]
    (target matched : R → A → ℂ) (U : (A → ℂ) →ₗ[ℂ] (A → ℂ)) (M : (A → ℂ) →ₗ[ℂ] (C → ℂ))
    (sign : R → ℂ) (hSign : ∀ r, ‖sign r‖ = 1) (hU : ∀ u, bornWeight (U u) = bornWeight u)
    (hM : ∀ u, bornWeight (M u) ≤ bornWeight u)
    (hTotal : dephasingEnsembleWeight matched ≤ 1) (δ η : ℝ)
    (hDefect : dephasingEnsembleWeight (fun r => U (matched r) - sign r • matched r) ≤ 4 * δ)
    (hHide : |dephasingEnsembleWeight (fun r => M (target r)) -
      dephasingEnsembleWeight (fun r => M (matched r))| ≤ η)
    (hHideU : |dephasingEnsembleWeight (fun r => M (U (target r))) -
      dephasingEnsembleWeight (fun r => M (U (matched r)))| ≤ η) :
    |dephasingEnsembleWeight (fun r => M (target r)) -
      dephasingEnsembleWeight (fun r => M (U (target r)))| ≤ 4 * Real.sqrt δ + 2 * η := by
  have hu : dephasingEnsembleWeight (fun r => U (matched r)) ≤ 1 := by
    simpa only [dephasingEnsembleWeight, hU] using hTotal
  have hv : dephasingEnsembleWeight (fun r => sign r • matched r) ≤ 1 := by
    simpa only [dephasingEnsembleWeight, bornWeight, Pi.smul_apply, smul_eq_mul, norm_mul, hSign, one_mul] using hTotal
  have hL := cvqcPrivate2_detectorLipschitz M hM _ _ 1 (4 * δ) (by norm_num) hu hv hDefect
  have hPhase :
      dephasingEnsembleWeight (fun r => M (sign r • matched r)) =
      dephasingEnsembleWeight (fun r => M (matched r)) := by
    simp only [dephasingEnsembleWeight, bornWeight, map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, hSign, one_mul]
  rw [hPhase, Real.sqrt_one, mul_one, Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)),
    show Real.sqrt 4 = 2 by norm_num] at hL
  have h₀ := abs_le.mp hHide
  have h₁ := abs_le.mp hHideU
  have h₂ := abs_le.mp hL
  apply abs_le.mpr
  constructor <;> linarith only [h₀.1, h₀.2, h₁.1, h₁.2, h₂.1, h₂.2]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SourceTwirl


set_option autoImplicit false

namespace QSampVerif

section LinearTwirl

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The (n)-step prefix of the source twirl, with the first map acting last. -/
noncomputable def sourceTwirlPrefix (A : ℕ → E →ₗ[ℝ] E) : ℕ → E →ₗ[ℝ] E
  | 0 => LinearMap.id
  | n + 1 => (sourceTwirlPrefix A n).comp ((1 / 2 : ℝ) • (LinearMap.id + A n))

/-- The difference contributed by the next Pauli average in the twirl. -/
noncomputable def sourceTwirlTerm (A : ℕ → E →ₗ[ℝ] E) (n : ℕ) : E →ₗ[ℝ] E :=
  (1 / 2 : ℝ) • (sourceTwirlPrefix A n - (sourceTwirlPrefix A n).comp (A n))

private theorem cvqcPrivate3_sourceTwirlTerm_eq_sub (A : ℕ → E →ₗ[ℝ] E) (n : ℕ) (x : E) :
    sourceTwirlTerm A n x = sourceTwirlPrefix A n x - sourceTwirlPrefix A (n + 1) x := by
  simp only [sourceTwirlPrefix, sourceTwirlTerm, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add]
  module

/-- Telescoping the Pauli averages followed by a flag dephasing. The flag operation
commutes through the final twirl in the form used in the paper, with (C) the corrected
Pauli conjugation and (F) the flag-only conjugation. -/
theorem sourceTwirl_difference (A : ℕ → E →ₗ[ℝ] E) (n : ℕ) (C F : E →ₗ[ℝ] E)
    (hCommute : (sourceTwirlPrefix A n).comp C = F.comp (sourceTwirlPrefix A n)) (x : E) :
    x - ((1 / 2 : ℝ) • (LinearMap.id + F) : E →ₗ[ℝ] E) (sourceTwirlPrefix A n x) =
      (∑ j ∈ Finset.range n, sourceTwirlTerm A j x) +
        (1 / 2 : ℝ) • (sourceTwirlPrefix A n (x - C x)) := by
  have hTerm : ∀ k, (∑ j ∈ Finset.range k, sourceTwirlTerm A j x) =
      x - sourceTwirlPrefix A k x := by
    intro k
    induction k with
    | zero => simp [sourceTwirlPrefix]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, cvqcPrivate3_sourceTwirlTerm_eq_sub]
      abel
  have hPoint := LinearMap.congr_fun hCommute x
  simp only [LinearMap.comp_apply] at hPoint
  rw [hTerm, map_sub, hPoint]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
  module

/-- Once the successful branches are invariant, the (j)-th twirl term decomposes
into a difference of outcome-forgotten states and a projector defect. -/
theorem sourceTwirl_split (A : ℕ → E →ₗ[ℝ] E) (j : ℕ) (reference alternate projected : E)
    (hInvariant : A j projected = projected) :
    sourceTwirlTerm A j reference =
      sourceTwirlTerm A j (reference - alternate) +
        sourceTwirlTerm A j (alternate - projected) := by
  simp only [map_sub]
  have hZero : sourceTwirlTerm A j projected = 0 := by
    simp [sourceTwirlTerm, hInvariant]
  rw [hZero]
  abel

end LinearTwirl

/-- The source defect identity in Section 12, evaluated on one input. The retained expression
uses projector defects only, while the residual uses differences between outcome-forgotten
states. The twirl and reconstruction identities supply the three hypotheses. -/
theorem source_defect_decomposition_at {Q E L : Type*} [Fintype Q]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup L] [Module ℝ L]
    (forget : L →ₗ[ℝ] E) (measure : E →ₗ[ℝ] L) (T : Q → E →ₗ[ℝ] E)
    (real good : L) (reference dephased : E) (alternate projected : Q → E)
    (hGood : measure (forget good) = good)
    (hTwirl : reference - dephased = ∑ j, T j reference)
    (hProjected : ∀ j, T j (projected j) = 0) :
    real - measure dephased =
      ((real - good) - measure (forget (real - good)) +
        measure (∑ j, T j (alternate j - projected j))) +
      measure ((forget real - reference) + ∑ j, T j (reference - alternate j)) := by
  have hSplit (j : Q) : T j reference =
      T j (alternate j - projected j) + T j (reference - alternate j) := by
    rw [map_sub, hProjected j, sub_zero, map_sub]
    abel
  have hTwirl' : reference - dephased =
      (∑ j, T j (alternate j - projected j)) + ∑ j, T j (reference - alternate j) := by
    simpa only [Finset.sum_add_distrib] using hTwirl.trans (Finset.sum_congr rfl fun j _ => hSplit j)
  have hMeasured := congrArg measure hTwirl'
  simp only [map_sub, map_add] at hMeasured ⊢
  rw [hGood]
  have hDephased : measure dephased = measure reference -
      (measure (∑ j, T j (alternate j - projected j)) +
        measure (∑ j, T j (reference - alternate j))) := by
    simp only [map_sub]
    rw [← hMeasured, sub_sub_cancel]
  simp only [map_sub] at hDephased
  rw [hDephased]
  abel

/-- The 120 families in Section 12: a pair of Kraus branches for each of the two
label operations and the two outer operations at each of the 19 twirl terms. -/
abbrev SourceDefectFamily := (Option (Fin 19) × Bool) × Fin 3

/-- The sign distinguishes the two outer operations. The label operations have unit
weight, and every twirl term contributes two half-weight operations. -/
noncomputable def sourceDefectCoefficient (f : SourceDefectFamily) : ℝ :=
  (if f.1.2 then -1 else 1) * (if f.1.1.isSome then 1 / 2 else 1)

theorem card_sourceDefectFamily : Fintype.card SourceDefectFamily = 120 := by decide

theorem sourceDefectCoefficient_sum_abs :
    (∑ f : SourceDefectFamily, |sourceDefectCoefficient f|) = 63 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option,
    sourceDefectCoefficient, Option.isSome, if_true]
  norm_num [Finset.sum_const, Finset.card_univ]

/-- A hiding comparison for the requested question and one per twirl term gives the
`20 * η` bound on the residual in any fixed downstream test. -/
theorem source_hiding_residual_bound {E : Type*} [AddCommGroup E] [Module ℝ E]
    (test : E →ₗ[ℝ] ℝ) (T : Fin 19 → E →ₗ[ℝ] E) (requested reference : E)
    (alternate : Fin 19 → E) (η : ℝ) (hRequested : |test (requested - reference)| ≤ η)
    (hAlternate : ∀ j, |test (T j (reference - alternate j))| ≤ η) :
    |test ((requested - reference) + ∑ j, T j (reference - alternate j))| ≤ 20 * η := by
  rw [map_add, map_sum]
  calc
    _ ≤ |test (requested - reference)| + ∑ j, |test (T j (reference - alternate j))| :=
      (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ η + ∑ _j : Fin 19, η := add_le_add hRequested (Finset.sum_le_sum fun j _ => hAlternate j)
    _ = _ := by simp [Finset.sum_const]; ring

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SourceMoment


set_option autoImplicit false

namespace QSampVerif

/-- Given one exact-drift transition of the source counter process, the failure-count weight is
compensated by the improvement in the test-score weight. The remaining factor is the centered
three-point test moment. This is the one-step estimate in Section 12. -/
theorem sourceMoment_one_step (q w ω p rC L s v : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hω : ω ≤ 1) (hw : w ≤ ω)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hvBound : v ≤ Real.log 2)
    (hp : p ≤ rC * (ω - w)) (hCost : rC * (Real.exp s - 1) ≤ L)
    (hBalance : (1 - q) * v = 2 * q * L) :
    q * (1 + p * (Real.exp s - 1)) +
        (1 - q) * ((1 - w) * Real.exp (-v * ω) + w * Real.exp (v * (1 - ω))) ≤
      q + (1 - q) * ((1 - ω) * Real.exp (-v * ω) + ω * Real.exp (v * (1 - ω))) := by
  have hCostNonneg : 0 ≤ Real.exp s - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hs)
  have hDeficit : 0 ≤ ω - w := sub_nonneg.mpr hw
  have hpCost : p * (Real.exp s - 1) ≤ L * (ω - w) := by
    calc
      _ ≤ (rC * (ω - w)) * (Real.exp s - 1) := mul_le_mul_of_nonneg_right hp hCostNonneg
      _ = (rC * (Real.exp s - 1)) * (ω - w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCost hDeficit
  have hExpHalf : (1 / 2 : ℝ) ≤ Real.exp (-v) := by
    rw [show (1 / 2 : ℝ) = Real.exp (-(Real.log 2)) by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]]
    exact Real.exp_le_exp.mpr (neg_le_neg hvBound)
  have hSmallExp : (1 / 2 : ℝ) ≤ Real.exp (-v * ω) :=
    hExpHalf.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hGap : v / 2 ≤ Real.exp (v * (1 - ω)) - Real.exp (-v * ω) := by
    rw [show v * (1 - ω) = -v * ω + v by ring, Real.exp_add, ← mul_sub_one]
    calc
      _ = (1 / 2 : ℝ) * v := by ring
      _ ≤ Real.exp (-v * ω) * v := mul_le_mul_of_nonneg_right hSmallExp hv
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp v]) (Real.exp_pos _).le
  have hCompensation : q * L ≤ (1 - q) * (Real.exp (v * (1 - ω)) - Real.exp (-v * ω)) := by
    calc
      q * L = (1 - q) * (v / 2) := by linarith only [hBalance]
      _ ≤ _ := mul_le_mul_of_nonneg_left hGap (sub_nonneg.mpr hq₁)
  let m := (1 - ω) * Real.exp (-v * ω) + ω * Real.exp (v * (1 - ω))
  let Δ := Real.exp (v * (1 - ω)) - Real.exp (-v * ω)
  have hTest : (1 - w) * Real.exp (-v * ω) + w * Real.exp (v * (1 - ω)) =
      m - Δ * (ω - w) := by dsimp [m, Δ]; ring
  calc
    _ ≤ q * (1 + L * (ω - w)) + (1 - q) * (m - Δ * (ω - w)) := by
      rw [hTest]
      gcongr
    _ = q + (1 - q) * m + (q * L - (1 - q) * Δ) * (ω - w) := by ring
    _ ≤ _ := by
      apply add_le_of_nonpos_right
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hCompensation) hDeficit

open MeasureTheory ProbabilityTheory

private lemma cvqcPrivate4_centered_bernoulli_exp_le (ω v : ℝ) (hω : ω ∈ Set.Icc 0 1) :
    (1 - ω) * Real.exp (-v * ω) + ω * Real.exp (v * (1 - ω)) ≤ Real.exp (v ^ 2 / 8) := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨ω, hω⟩
  let μ : Measure ℝ := bernoulliMeasure (1 - ω) (-ω) p
  have hSupported : ∀ᵐ x ∂μ, x ∈ Set.Icc (-ω) (1 - ω) := by
    rw [ae_iff]
    change μ (Set.Icc (-ω) (1 - ω))ᶜ = 0
    have hLeft : -ω ∈ Set.Icc (-ω) (1 - ω) := ⟨le_rfl, by linarith⟩
    have hRight : 1 - ω ∈ Set.Icc (-ω) (1 - ω) := ⟨by linarith, le_rfl⟩
    classical
    simp [μ, bernoulliMeasure_apply p measurableSet_Icc.compl, hLeft, hRight]
  have hCentered : ∫ x, x ∂μ = 0 := by
    rw [show μ = bernoulliMeasure (1 - ω) (-ω) p from rfl, integral_bernoulliMeasure]
    change ω * (1 - ω) + (1 - ω) * (-ω) = 0
    ring
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (X := id) (μ := μ) measurable_id.aemeasurable hSupported hCentered).mgf_le v
  rw [mgf, show μ = bernoulliMeasure (1 - ω) (-ω) p from rfl, integral_bernoulliMeasure] at h
  rw [show (1 - ω) - (-ω) = 1 by ring] at h
  norm_num [p] at h
  rw [show -(v * ω) = -v * ω by ring, show 1 / 4 * v ^ 2 / 2 = v ^ 2 / 8 by ring,
    add_comm] at h
  exact h

/-- The centered three-outcome moment is a mixture of a constant zero increment and a
centered Bernoulli increment of range length one. -/
theorem sourceMoment_centered_mgf_le (q ω v : ℝ)
    (hq : q ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1) :
    q + (1 - q) * ((1 - ω) * Real.exp (-v * ω) + ω * Real.exp (v * (1 - ω))) ≤
      Real.exp (v ^ 2 / 8) := by
  have hOne : 1 ≤ Real.exp (v ^ 2 / 8) := Real.one_le_exp_iff.mpr (by positivity)
  calc
    _ = q * 1 + (1 - q) * ((1 - ω) * Real.exp (-v * ω) + ω * Real.exp (v * (1 - ω))) := by
      rw [mul_one]
    _ ≤ q * Real.exp (v ^ 2 / 8) + (1 - q) * Real.exp (v ^ 2 / 8) :=
      add_le_add (mul_le_mul_of_nonneg_left hOne hq.1)
        (mul_le_mul_of_nonneg_left (cvqcPrivate4_centered_bernoulli_exp_le ω v hω) (sub_nonneg.mpr hq.2))
    _ = _ := by ring

/-- The four ways a source attempt updates the projected failure count and test deficit. -/
inductive SourceAttempt where
  | keep | keepFailure | testLoss | testWin

namespace SourceAttempt

def failureIncrement : SourceAttempt → ℝ
  | .keepFailure => 1
  | _ => 0

def deficitIncrement (ω : ℝ) : SourceAttempt → ℝ
  | .testLoss => ω
  | .testWin => ω - 1
  | _ => 0

end SourceAttempt

/-- The exact conditional-drift moment bound of Section 12. The conditional-law
hypothesis specifies the test/keep and failure/win probabilities after each history.
It applies to the classical comparison experiment, including histories after abort. -/
theorem sourceMoment_exact_conditional_drift
    {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) (N : ℕ) (B D : ℕ → Ω → ℝ)
    (hB : ∀ n ≤ N, StronglyMeasurable[ℱ n] (B n))
    (hD : ∀ n ≤ N, StronglyMeasurable[ℱ n] (D n))
    (hB₀ : B 0 = 0) (hD₀ : D 0 = 0)
    (attempt : ℕ → Ω → SourceAttempt) (w pB : ℕ → Ω → ℝ)
    (q ω rC L s δ : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hω : ω ∈ Set.Icc 0 1) (hrC : 0 ≤ rC) (hs : 0 ≤ s)
    (hCost : rC * (Real.exp s - 1) ≤ L) (hvBound : 2 * q * L / (1 - q) ≤ Real.log 2)
    (hDrift : ∀ n < N, ∀ᵐ x ∂P,
      0 ≤ w n x ∧ w n x ≤ ω ∧ pB n x ∈ Set.Icc 0 1 ∧ pB n x ≤ rC * (ω - w n x))
    (hIncrements : ∀ n < N, ∀ᵐ x ∂P,
      B (n + 1) x - B n x = (attempt n x).failureIncrement ∧
      D (n + 1) x - D n x = (attempt n x).deficitIncrement ω)
    (hLaw : ∀ n < N, ∀ f : SourceAttempt → ℝ,
      P[fun x => f (attempt n x) | ℱ n] =ᵐ[P] fun x =>
        q * ((1 - pB n x) * f .keep + pB n x * f .keepFailure) +
          (1 - q) * ((1 - w n x) * f .testLoss + w n x * f .testWin)) :
    let v := 2 * q * L / (1 - q)
    ∫⁻ x in {x | D N x ≤ δ * N}, ENNReal.ofReal (Real.exp (s * B N x)) ∂P ≤
      ENNReal.ofReal (Real.exp (v * δ * N + N * v ^ 2 / 8)) := by
  dsimp only
  let v := 2 * q * L / (1 - q)
  let c : ℕ → ℝ := fun _ => Real.exp (v ^ 2 / 8)
  have hL := (mul_nonneg hrC (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hs))).trans hCost
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hBalance : (1 - q) * v = 2 * q * L := by
    dsimp [v]
    rw [mul_comm, div_mul_cancel₀ _ (sub_pos.mpr hq₁).ne']
  let f (a : SourceAttempt) := Real.exp (s * a.failureIncrement - v * a.deficitIncrement ω)
  let increment (n : ℕ) (x : Ω) :=
    Real.exp (s * (B (n + 1) x - B n x) - v * (D (n + 1) x - D n x))
  have hInc (n : ℕ) (hn : n < N) : increment n =ᵐ[P] fun x => f (attempt n x) := by
    filter_upwards [hIncrements n hn] with x hx
    simp only [increment, f, hx.1, hx.2]
  have hint (n : ℕ) (hn : n < N) : Integrable (increment n) P := by
    have hBn := (hB n hn.le).mono (ℱ.le n)
    have hBn' := (hB (n + 1) hn).mono (ℱ.le (n + 1))
    have hDn := (hD n hn.le).mono (ℱ.le n)
    have hDn' := (hD (n + 1) hn).mono (ℱ.le (n + 1))
    have hMeas : StronglyMeasurable (increment n) :=
      Real.continuous_exp.comp_stronglyMeasurable
        (((hBn'.sub hBn).const_mul s).sub ((hDn'.sub hDn).const_mul v))
    refine Integrable.of_bound hMeas.aestronglyMeasurable
      (f .keep + f .keepFailure + f .testLoss + f .testWin) ?_
    filter_upwards [hInc n hn] with x hx
    rw [hx, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hn (a : SourceAttempt) : 0 ≤ f a := (Real.exp_pos _).le
    cases attempt n x <;> linarith [hn .keep, hn .keepFailure, hn .testLoss, hn .testWin]
  have hStep (n : ℕ) (hn : n < N) : P[increment n | ℱ n] ≤ᵐ[P] fun _ => c (n + 1) := by
    have hLaw' := (condExp_congr_ae (m := ℱ n) (hInc n hn)).trans (hLaw n hn f)
    filter_upwards [hLaw', hDrift n hn] with x hx h
    rw [hx]
    have hLeft (p : ℝ) : (1 - p) * f .keep + p * f .keepFailure = 1 + p * (Real.exp s - 1) := by
      simp [f, SourceAttempt.failureIncrement, SourceAttempt.deficitIncrement]
      ring
    have hRight (w : ℝ) : (1 - w) * f .testLoss + w * f .testWin =
        (1 - w) * Real.exp (-v * ω) + w * Real.exp (v * (1 - ω)) := by
      simp only [f, SourceAttempt.failureIncrement, SourceAttempt.deficitIncrement, mul_zero, zero_sub]
      rw [show -(v * ω) = -v * ω by ring, show -(v * (ω - 1)) = v * (1 - ω) by ring]
    rw [hLeft, hRight]
    exact (sourceMoment_one_step q (w n x) ω (pB n x) rC L s v hq₀ hq₁.le hω.2 h.2.1 hs hv
      hvBound h.2.2.2 hCost hBalance).trans
        (sourceMoment_centered_mgf_le q ω v ⟨hq₀, hq₁.le⟩ hω)
  have hIncIntegrable (n : ℕ) (hn₁ : 1 ≤ n) (hnN : n ≤ N) :
      Integrable (fun x => Real.exp (s * (B n x - B (n - 1) x) -
        v * (D n x - D (n - 1) x))) P := by
    have h := hint (n - 1) (by omega)
    simpa only [increment, show n - 1 + 1 = n by omega] using h
  have hIncBound (n : ℕ) (hn₁ : 1 ≤ n) (hnN : n ≤ N) :
      P[fun x => Real.exp (s * (B n x - B (n - 1) x) -
        v * (D n x - D (n - 1) x)) | ℱ (n - 1)] ≤ᵐ[P] fun _ => c n := by
    have h := hStep (n - 1) (by omega)
    simpa only [increment, show n - 1 + 1 = n by omega] using h
  have hAcceptance : MeasurableSet[ℱ N] {x | D N x ≤ δ * N} :=
    measurableSet_le (hD N le_rfl).measurable measurable_const
  have hBound := (VerifiedMilestones.lemma_3_18 P ℱ N B D hB hD hB₀ hD₀ s v hs hv c
    (fun _ _ _ => Real.exp_pos _) hIncIntegrable hIncBound).2 (δ * N) _ hAcceptance (by rfl)
  have hCard : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
  have hProduct : ∏ i ∈ Finset.Icc 1 N, c i = Real.exp (N * v ^ 2 / 8) := by
    rw [show (∏ i ∈ Finset.Icc 1 N, c i) = Real.exp (v ^ 2 / 8) ^ N by
      simp only [c, Finset.prod_const, hCard], ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hProduct, ← Real.exp_add] at hBound
  change _ ≤ ENNReal.ofReal (Real.exp (v * δ * N + N * v ^ 2 / 8))
  rw [show v * δ * N = v * (δ * N) by ring]
  exact hBound

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestConcentration


set_option autoImplicit false

namespace QSampVerif

open scoped BigOperators

private theorem cvqcPrivate5_finiteProductTail_le {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (p : I → J → ℝ) (a : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (t s : ℝ) (hs : 0 ≤ s) :
    (∑ x : I → J, if t ≤ ∑ i, a i (x i) then ∏ i, p i (x i) else 0) ≤
      Real.exp (-s * t) * ∏ i, ∑ j, p i j * Real.exp (s * a i j) := by
  classical
  have hRow (x : I → J) : (if t ≤ ∑ i, a i (x i) then ∏ i, p i (x i) else 0) ≤
      Real.exp (-s * t) * (∏ i, p i (x i) * Real.exp (s * a i (x i))) := by
    by_cases h : t ≤ ∑ i, a i (x i)
    · rw [if_pos h, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum,
        mul_left_comm, ← Real.exp_add]
      have hExp : 1 ≤ Real.exp ((-s * t) + s * ∑ i, a i (x i)) :=
        Real.one_le_exp_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left h hs])
      exact (mul_le_mul_of_nonneg_left hExp (Finset.prod_nonneg fun i _ => hp i (x i))).trans_eq' (mul_one _)
    · rw [if_neg h]
      exact mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun i _ =>
        mul_nonneg (hp i (x i)) (Real.exp_nonneg _))
  calc
    _ ≤ ∑ x : I → J, Real.exp (-s * t) * (∏ i, p i (x i) * Real.exp (s * a i (x i))) :=
      Finset.sum_le_sum fun x _ => hRow x
    _ = _ := by
      rw [← Finset.mul_sum]
      exact congrArg (Real.exp (-s * t) * ·) (Fintype.prod_sum (fun i j => p i j * Real.exp (s * a i j))).symm

/-- The finite ideal honest trial has three events, a keep, a lost test, and a won test. -/
noncomputable def rspIdealTrialMass (q ω : ℝ) : Fin 3 → ℝ := ![q, (1 - q) * (1 - ω), (1 - q) * ω]

noncomputable def rspIdealDeficit (ω : ℝ) : Fin 3 → ℝ := ![0, ω, ω - 1]

def rspIdealKeep : Fin 3 → ℝ := ![1, 0, 0]

private theorem cvqcPrivate5_rspIdealTrialMass_nonneg (q ω : ℝ) (hq : q ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1) (o : Fin 3) :
    0 ≤ rspIdealTrialMass q ω o := by
  have hq₀ := hq.1
  have hq₁ := sub_nonneg.mpr hq.2
  have hω₀ := hω.1
  have hω₁ := sub_nonneg.mpr hω.2
  fin_cases o
  · exact hq₀
  · exact mul_nonneg hq₁ hω₁
  · exact mul_nonneg hq₁ hω₀

theorem rspIdealScoreTail_le (N : ℕ) (q ω δ : ℝ)
    (hq : q ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1) (hδ : 0 ≤ δ) :
    (∑ x : Fin N → Fin 3, if δ * N ≤ ∑ i, rspIdealDeficit ω (x i) then
      ∏ i, rspIdealTrialMass q ω (x i) else 0) ≤ Real.exp (-(2 * δ ^ 2 * N)) := by
  let p := rspIdealTrialMass q ω
  let a := rspIdealDeficit ω
  let s := 4 * δ
  have hs : 0 ≤ s := by unfold s; positivity
  have hM : (∑ o, p o * Real.exp (s * a o)) ≤ Real.exp (s ^ 2 / 8) := by
    have h := sourceMoment_centered_mgf_le q ω (-s) hq hω
    rw [Fin.sum_univ_three]
    change q * Real.exp (s * 0) + (1 - q) * (1 - ω) * Real.exp (s * ω) +
        (1 - q) * ω * Real.exp (s * (ω - 1)) ≤ _
    have he : s * (ω - 1) = -s * (1 - ω) := by ring
    rw [he, mul_zero, Real.exp_zero, mul_one, mul_assoc (1 - q), mul_assoc (1 - q), add_assoc, ← mul_add]
    simpa only [neg_sq, neg_neg] using h
  have hTail := cvqcPrivate5_finiteProductTail_le (fun _ : Fin N => p) (fun _ => a)
    (fun _ => cvqcPrivate5_rspIdealTrialMass_nonneg q ω hq hω) (δ * N) s hs
  calc
    _ ≤ _ := hTail
    _ ≤ Real.exp (-s * (δ * N)) * (Real.exp (s ^ 2 / 8)) ^ N := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∏ _ : Fin N, Real.exp (s ^ 2 / 8) :=
          Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun o _ => mul_nonneg (cvqcPrivate5_rspIdealTrialMass_nonneg q ω hq hω o) (by positivity))
            (fun _ _ => hM)
        _ = _ := by simp
    _ = Real.exp (-(2 * δ ^ 2 * N)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      unfold s
      ring

theorem rspIdealKeepShortage_le (N K : ℕ) (q ω : ℝ)
    (hq : q ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1) (hMean : 4 * (K : ℝ) ≤ N * q) :
    (∑ x : Fin N → Fin 3, if (∑ i, rspIdealKeep (x i)) ≤ K then
      ∏ i, rspIdealTrialMass q ω (x i) else 0) ≤ Real.exp (-(9 * (K : ℝ) / 8)) := by
  let p := rspIdealTrialMass q ω
  have hExp : Real.exp (-1) ≤ 2 / 5 := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_iff₀ (Real.exp_pos 1)).2
    linarith [Real.exp_one_gt_d9]
  have hM : (∑ o, p o * Real.exp (1 * -rspIdealKeep o)) ≤ Real.exp (-(3 / 5 : ℝ) * q) := by
    rw [Fin.sum_univ_three]
    change q * Real.exp (1 * -1) + (1 - q) * (1 - ω) * Real.exp (1 * -0) +
        (1 - q) * ω * Real.exp (1 * -0) ≤ _
    simp only [one_mul, neg_zero, Real.exp_zero, mul_one]
    have h := mul_le_mul_of_nonneg_left hExp hq.1
    linarith only [h, Real.add_one_le_exp (-(3 / 5 : ℝ) * q)]
  have hTail := cvqcPrivate5_finiteProductTail_le (fun _ : Fin N => p) (fun _ o => -rspIdealKeep o)
    (fun _ => cvqcPrivate5_rspIdealTrialMass_nonneg q ω hq hω) (-(K : ℝ)) 1 (by norm_num)
  simp only [Finset.sum_neg_distrib, neg_le_neg_iff, neg_mul, one_mul, neg_neg] at hTail
  calc
    _ ≤ _ := hTail
    _ ≤ Real.exp (K : ℝ) * (Real.exp (-(3 / 5 : ℝ) * q)) ^ N := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∏ _ : Fin N, Real.exp (-(3 / 5 : ℝ) * q) := by
          apply Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun o _ =>
            mul_nonneg (cvqcPrivate5_rspIdealTrialMass_nonneg q ω hq hω o) (by positivity))
          intro _ _
          simpa only [one_mul] using hM
        _ = _ := by simp
    _ ≤ Real.exp (-(9 * (K : ℝ) / 8)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) K]

/-- The exact-coin ideal source has the two honest rejection bounds in the
paper. The tag check contributes no rejection on exact honest preparations. -/
theorem rspIdealHonestRejection_le (C₀ K d : ℕ) (hC₀ : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K)
    (ω : ℝ) (hω : ω ∈ Set.Icc 0 1) :
    let q := rspKeepProbability C₀ K d
    let δ := rspScoreTolerance C₀ K d
    let N := rspAttemptCount C₀ K d
    (∑ x : Fin N → Fin 3,
      if δ * N < (∑ i, rspIdealDeficit ω (x i)) ∨ (∑ i, rspIdealKeep (x i)) < (K : ℝ)
      then ∏ i, rspIdealTrialMass q ω (x i) else 0) ≤
      Real.exp (-(d : ℝ) / 8) + Real.exp (-(9 * (K : ℝ) / 8)) := by
  let q := rspKeepProbability C₀ K d
  let δ := rspScoreTolerance C₀ K d
  let N := rspAttemptCount C₀ K d
  let E (x : Fin N → Fin 3) := ∑ i, rspIdealDeficit ω (x i)
  let H (x : Fin N → Fin 3) := ∑ i, rspIdealKeep (x i)
  let P (x : Fin N → Fin 3) := ∏ i, rspIdealTrialMass q ω (x i)
  have hDen : 0 < rspKeepDenominator C₀ K d :=
    pow_pos (rspCalibrationNumerator_pos C₀ K d hC₀ hd hdK) _
  have hDenR : (0 : ℝ) < rspKeepDenominator C₀ K d := by exact_mod_cast hDen
  have hq : q ∈ Set.Icc 0 1 := by
    refine ⟨by unfold q rspKeepProbability; positivity, ?_⟩
    change (rspKeepNumerator K d : ℝ) / (rspKeepDenominator C₀ K d : ℝ) ≤ 1
    apply (div_le_iff₀ hDenR).2
    rw [one_mul]
    exact_mod_cast rspKeepNumerator_le_denominator C₀ K d hC₀ hdK
  have hδ : 0 ≤ δ := by unfold δ rspScoreTolerance; positivity
  have ⟨hMean, hTol⟩ := rspAttemptCount_honest_margins C₀ K d hC₀ hd hdK
  have hScore := rspIdealScoreTail_le N q ω δ hq hω hδ
  have hCount := rspIdealKeepShortage_le N K q ω hq hω hMean
  have hLocal (x : Fin N → Fin 3) :
      (if δ * N < E x ∨ H x < K then P x else 0) ≤
        (if δ * N ≤ E x then P x else 0) + (if H x ≤ K then P x else 0) := by
    have hP : 0 ≤ P x := Finset.prod_nonneg fun i _ => cvqcPrivate5_rspIdealTrialMass_nonneg q ω hq hω (x i)
    by_cases hs : δ * N ≤ E x <;> by_cases hc : H x ≤ K
    · simp only [hs, hc, if_true]
      split <;> linarith only [hP]
    · simp only [hs, hc, if_true, if_false, add_zero]
      split <;> linarith only [hP]
    · simp only [hs, hc, if_true, if_false, zero_add]
      split <;> linarith only [hP]
    · have hFail : ¬(δ * N < E x ∨ H x < K) := fun h => h.elim (fun h => hs h.le) (fun h => hc h.le)
      simp only [hFail, hs, hc, if_false, add_zero, le_refl]
  change (∑ x, if δ * N < E x ∨ H x < K then P x else 0) ≤ _
  calc
    _ ≤ (∑ x, if δ * N ≤ E x then P x else 0) + (∑ x, if H x ≤ K then P x else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => hLocal x
    _ ≤ _ := add_le_add (hScore.trans (Real.exp_le_exp.mpr (by change (d : ℝ) / 8 ≤ _ at hTol; linarith only [hTol]))) hCount

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPHonestRoundedConcentration


set_option autoImplicit false

namespace QSampVerif

open scoped Classical

noncomputable section

private def cvqcPrivate6_rowSum (p : Fin 3 → ℝ) (n : ℕ) (F : (Fin n → Fin 3) → ℝ) : ℝ :=
  ∑ x, (∏ i, p (x i)) * F x

private abbrev cvqcPrivate6_consRow {n : ℕ} := @Fin.cons n (fun _ => Fin 3)

private def cvqcPrivate6_consRows (n : ℕ) : (Fin 3 × (Fin n → Fin 3)) ≃ (Fin (n + 1) → Fin 3) :=
  Fin.consEquiv (fun _ => Fin 3)

private theorem cvqcPrivate6_rowSum_succ (p : Fin 3 → ℝ) (n : ℕ) (F : (Fin (n + 1) → Fin 3) → ℝ) :
    cvqcPrivate6_rowSum p (n + 1) F = ∑ b : Fin 3, p b * cvqcPrivate6_rowSum p n (fun x => F (cvqcPrivate6_consRow b x)) := by
  unfold cvqcPrivate6_rowSum
  rw [← (cvqcPrivate6_consRows n).sum_comp (fun x => (∏ i, p (x i)) * F x), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [cvqcPrivate6_consRows, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]
  rfl

private theorem cvqcPrivate6_rowSum_bounds (p : Fin 3 → ℝ) (hp : ∀ b, 0 ≤ p b) (hMass : ∑ b, p b = 1)
    (n : ℕ) (F : (Fin n → Fin 3) → ℝ) (hF : ∀ x, F x ∈ Set.Icc 0 1) : cvqcPrivate6_rowSum p n F ∈ Set.Icc 0 1 := by
  induction n with
  | zero =>
    unfold cvqcPrivate6_rowSum
    simp only [Finset.prod_empty, Finset.univ_eq_empty, one_mul]
    rw [Fintype.sum_unique]
    exact hF _
  | succ n ih =>
    rw [cvqcPrivate6_rowSum_succ]
    constructor
    · exact Finset.sum_nonneg fun b _ => mul_nonneg (hp b) (ih _ (fun x => hF (cvqcPrivate6_consRow b x))).1
    · rw [← hMass]
      exact Finset.sum_le_sum fun b _ => mul_le_of_le_one_right (hp b) (ih _ (fun x => hF (cvqcPrivate6_consRow b x))).2

private def cvqcPrivate6_antiWin {n : ℕ} (F : (Fin n → Fin 3) → ℝ) : Prop :=
  ∀ x i, F (Function.update x i 2) ≤ F (Function.update x i 1)

private theorem cvqcPrivate6_conditional_row_antitone {n : ℕ} {F : (Fin (n + 1) → Fin 3) → ℝ}
    (hF : cvqcPrivate6_antiWin F) (b : Fin 3) : cvqcPrivate6_antiWin (fun x => F (cvqcPrivate6_consRow b x)) := by
  intro x i
  have hUpdate (j : Fin 3) : cvqcPrivate6_consRow b (Function.update x i j) = Function.update (cvqcPrivate6_consRow b x) i.succ j :=
    @Fin.cons_update n (fun _ => Fin 3) b x i j
  change F (cvqcPrivate6_consRow b (Function.update x i 2)) ≤ F (cvqcPrivate6_consRow b (Function.update x i 1))
  rw [hUpdate 2, hUpdate 1]
  exact hF _ _

private theorem cvqcPrivate6_rowSum_replace (p q : Fin 3 → ℝ) (hp : ∀ b, 0 ≤ p b) (hq : ∀ b, 0 ≤ q b)
    (hP : ∑ b, p b = 1) (hQ : ∑ b, q b = 1) (ε : ℝ)
    (hLocal : ∀ f : Fin 3 → ℝ, (∀ b, f b ∈ Set.Icc 0 1) → f 2 ≤ f 1 →
      (∑ b, p b * f b) ≤ (∑ b, q b * f b) + ε)
    (n : ℕ) (F : (Fin n → Fin 3) → ℝ) (hF : ∀ x, F x ∈ Set.Icc 0 1) (hAnti : cvqcPrivate6_antiWin F) :
    cvqcPrivate6_rowSum p n F ≤ cvqcPrivate6_rowSum q n F + n * ε := by
  induction n with
  | zero => simp [cvqcPrivate6_rowSum]
  | succ n ih =>
    rw [cvqcPrivate6_rowSum_succ p, cvqcPrivate6_rowSum_succ q]
    let G (b : Fin 3) := cvqcPrivate6_rowSum q n (fun x => F (cvqcPrivate6_consRow b x))
    have hG : ∀ b, G b ∈ Set.Icc 0 1 := fun b => cvqcPrivate6_rowSum_bounds q hq hQ n _ (fun x => hF (cvqcPrivate6_consRow b x))
    have hGW : G 2 ≤ G 1 := by
      unfold G cvqcPrivate6_rowSum
      apply Finset.sum_le_sum
      intro x _
      have hHead (b : Fin 3) : Function.update (cvqcPrivate6_consRow 0 x) 0 b = cvqcPrivate6_consRow b x :=
        @Fin.update_cons_zero n (fun _ => Fin 3) (0 : Fin 3) x b
      exact mul_le_mul_of_nonneg_left (by simpa only [hHead] using hAnti (cvqcPrivate6_consRow 0 x) 0)
        (Finset.prod_nonneg fun i _ => hq (x i))
    have hLocal' := hLocal G hG hGW
    have hRest : (∑ b, p b * cvqcPrivate6_rowSum p n (fun x => F (cvqcPrivate6_consRow b x))) ≤
        ∑ b, p b * (G b + n * ε) := by
      apply Finset.sum_le_sum
      intro b _
      exact mul_le_mul_of_nonneg_left (ih _ (fun x => hF (cvqcPrivate6_consRow b x)) (cvqcPrivate6_conditional_row_antitone hAnti b)) (hp b)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP, one_mul] at hRest
    change _ ≤ (∑ b, q b * G b) + ((n + 1 : ℕ) : ℝ) * ε
    push_cast
    linarith

private theorem cvqcPrivate6_trialMass_bounds (u a : ℝ) (hu : u ∈ Set.Icc 0 1) (ha : a ∈ Set.Icc 0 1) :
    (∀ b, 0 ≤ rspIdealTrialMass u a b) ∧ (∑ b, rspIdealTrialMass u a b = 1) := by
  constructor
  · intro b
    fin_cases b
    · exact hu.1
    · exact mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr ha.2)
    · exact mul_nonneg (sub_nonneg.mpr hu.2) ha.1
  · rw [Fin.sum_univ_three]
    change u + (1 - u) * (1 - a) + (1 - u) * a = 1
    ring

private theorem cvqcPrivate6_one_trial_rejection {u q a ω εc εs : ℝ} (hu : u ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1) (hc : u ≤ q) (hce : q - u ≤ εc)
    (hse : ω - a ≤ εs) (hεs : 0 ≤ εs) (F : Fin 3 → ℝ)
    (hF : ∀ b, F b ∈ Set.Icc 0 1) (hAnti : F 2 ≤ F 1) :
    (∑ b, rspIdealTrialMass u a b * F b) ≤ (∑ b, rspIdealTrialMass q ω b * F b) + (εc + εs) := by
  let mix (x : ℝ) := (1 - x) * F 1 + x * F 2
  have hA : mix a - mix ω ≤ εs := by
    have hGap : 0 ≤ F 1 - F 2 := sub_nonneg.mpr hAnti
    have hOne : F 1 - F 2 ≤ 1 := by linarith only [(hF 1).2, (hF 2).1]
    have hB := (mul_le_mul_of_nonneg_right hse hGap).trans (mul_le_of_le_one_right hεs hOne)
    change (1 - a) * F 1 + a * F 2 - ((1 - ω) * F 1 + ω * F 2) ≤ εs
    linarith only [hB]
  have hMix : mix ω ≤ 1 := by
    have h₁ := mul_le_of_le_one_right (sub_nonneg.mpr hω.2) (hF 1).2
    have h₂ := mul_le_of_le_one_right hω.1 (hF 2).2
    unfold mix
    linarith
  have hDiff : (q - u) * (mix ω - F 0) ≤ εc := by
    have hB : mix ω - F 0 ≤ 1 := by linarith only [hMix, (hF 0).1]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hc) hB).trans hce
  have hTail := (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hu.2)).trans
    (mul_le_of_le_one_left hεs (by linarith only [hu.1] : 1 - u ≤ 1))
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  change u * F 0 + (1 - u) * (1 - a) * F 1 + (1 - u) * a * F 2 ≤
    q * F 0 + (1 - q) * (1 - ω) * F 1 + (1 - q) * ω * F 2 + (εc + εs)
  dsimp only [mix] at hDiff hTail
  linarith only [hDiff, hTail]

/-- Literal finite-coin source counters have the same two concentration bounds,
up to one dyadic keep error and one score loss per independent attempt. The
score probability only needs a lower bound. -/
theorem rspRoundedHonestRejection_le (C₀ K d bits : ℕ) (hC₀ : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K)
    (ω actual error : ℝ) (hω : ω ∈ Set.Icc 0 1) (hActual : actual ∈ Set.Icc 0 1)
    (hErr : 0 ≤ error) (hWin : ω - actual ≤ error) :
    let N := rspAttemptCount C₀ K d
    let δ := rspScoreTolerance C₀ K d
    let u := (rspKeepThreshold C₀ K d bits : ℝ) / (2 : ℝ) ^ bits
    (∑ x : Fin N → Fin 3,
      if δ * N < (∑ i, rspIdealDeficit ω (x i)) ∨ (∑ i, rspIdealKeep (x i)) < (K : ℝ)
        then ∏ i, rspIdealTrialMass u actual (x i) else 0) ≤
      Real.exp (-(d : ℝ) / 8) + Real.exp (-(9 * (K : ℝ) / 8)) + N * (((2 : ℝ) ^ bits)⁻¹ + error) := by
  let N := rspAttemptCount C₀ K d
  let δ := rspScoreTolerance C₀ K d
  let u := (rspKeepThreshold C₀ K d bits : ℝ) / (2 : ℝ) ^ bits
  let q := rspKeepProbability C₀ K d
  let err := ((2 : ℝ) ^ bits)⁻¹
  let reject (x : Fin N → Fin 3) := δ * N < (∑ i, rspIdealDeficit ω (x i)) ∨ (∑ i, rspIdealKeep (x i)) < (K : ℝ)
  let F (x : Fin N → Fin 3) : ℝ := if reject x then 1 else 0
  have hF (x : Fin N → Fin 3) : F x ∈ Set.Icc 0 1 := by
    unfold F; split <;> simp
  have hMon : cvqcPrivate6_antiWin F := by
    intro x i
    have hKeep : (∑ j, rspIdealKeep (Function.update x i 2 j)) = ∑ j, rspIdealKeep (Function.update x i 1 j) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j; simp only [Function.update_self]; rfl
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    have hDeficit : (∑ j, rspIdealDeficit ω (Function.update x i 2 j)) ≤ ∑ j, rspIdealDeficit ω (Function.update x i 1 j) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j = i
      · subst j; simp only [Function.update_self]; change ω - 1 ≤ ω; linarith
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    by_cases h : reject (Function.update x i 2)
    · have hh : reject (Function.update x i 1) := h.elim (fun hs => .inl (hs.trans_le hDeficit))
        (fun hs => .inr (hKeep ▸ hs))
      simp [F, h, hh]
    · exact (show F (Function.update x i 2) = 0 by simp [F, h]) ▸ (hF _).1
  have hRound : u ≤ q ∧ q - u < err := rspKeepThreshold_error C₀ K d bits hC₀ hd hdK
  have hq : q ∈ Set.Icc 0 1 := by
    refine ⟨by unfold q rspKeepProbability; positivity, ?_⟩
    have hD : 0 < rspKeepDenominator C₀ K d := pow_pos (rspCalibrationNumerator_pos C₀ K d hC₀ hd hdK) _
    change (rspKeepNumerator K d : ℝ) / (rspKeepDenominator C₀ K d : ℝ) ≤ 1
    exact (div_le_one (by exact_mod_cast hD)).mpr (by exact_mod_cast rspKeepNumerator_le_denominator C₀ K d hC₀ hdK)
  have hu : u ∈ Set.Icc 0 1 := ⟨by unfold u; positivity, hRound.1.trans hq.2⟩
  obtain ⟨hp, hP⟩ := cvqcPrivate6_trialMass_bounds u actual hu hActual
  obtain ⟨hQ₀, hQ⟩ := cvqcPrivate6_trialMass_bounds q ω hq hω
  have hApprox := cvqcPrivate6_rowSum_replace (rspIdealTrialMass u actual) (rspIdealTrialMass q ω) hp hQ₀ hP hQ (err + error)
    (cvqcPrivate6_one_trial_rejection hu hω hRound.1 hRound.2.le hWin hErr) N F hF hMon
  have hIdeal := rspIdealHonestRejection_le C₀ K d hC₀ hd hdK ω hω
  have hRows (p : Fin 3 → ℝ) : cvqcPrivate6_rowSum p N F = ∑ x, if reject x then ∏ i, p (x i) else 0 := by
    unfold cvqcPrivate6_rowSum F
    apply Finset.sum_congr rfl
    intro x _
    split <;> simp
  rw [hRows, hRows] at hApprox
  exact hApprox.trans (add_le_add_left hIdeal _)

end

end QSampVerif

end


