-- Prove2me | solution 1 for UnitaryProducts.PaperProof.thm_unitary_products
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:36:24.35434+00:00
-- url     : https://prove2.me/submissions/60769705-c3e5-4c09-a1dd-78f4a9e17713

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Theorems.hex_96.hex_fa.Thm_UnitaryProducts_PaperProof_unitary_products_series_bound
public import Theorems.hex_75.hex_7b.Thm_UnitaryProducts_PaperProof_fact_arc
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_ea.hex_ca.Thm_UnitaryProducts_Paper_evolution_spec
public import Theorems.hex_b5.hex_28.Thm_UnitaryProducts_Paper_hasWidth_iff
public import Theorems.hex_af.hex_2d.Thm_UnitaryProducts_Paper_paperFrameMult_deriv_eq_series
public import Theorems.hex_b0.hex_23.Thm_UnitaryProducts_Paper_paperFrameMult_eq_series
public import Theorems.hex_97.hex_48.Thm_UnitaryProducts_Paper_roundedEvolution_endpoint
public import Theorems.hex_96.hex_ae.Thm_UnitaryProducts_Prose_regulated_of_continuousOn
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_06.hex_1d.Thm_UnitaryProducts_stepProduct_eq_pieceProduct
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] (T : ℕ) (hT : 0 < T)
    (H : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H) {w : ℝ}
    (hw : w < 2 * π) (hcH : ContDiffOn ℝ 2 H (Icc (0 : ℝ) 1))
    (hwidth : HasWidth H w) :
    let W := fun s ↦ evol (H s) 1
    let κ : ℝ → ℝ := fun x ↦ if x = 0 then 1 else (x / 2) / Real.sin (x / 2)
    ‖roundedEvolution H T T - evolution H T T‖ ≤ walkEnergy w W / T ∧
    HasInverseCubeGrowth (fun x ↦ cellConstant x * κ x) ∧
    HasInverseCubeGrowth (fun x ↦ (1 / 24 + frameMult x) * κ x) ∧
    HasInverseCubeGrowth paperWalkSquare ∧
    roundedEvolution H T T =
      evol (H 1) (1 / 2) * (walk W T).2 * evol (H 0) (-(1 / 2)) := by
  have hwidth := (hasWidth_iff hH).1 hwidth
  dsimp only
  have hw0 : 0 ≤ w := by
    simpa using hwidth 0 (by norm_num) (0 : Fin d) 0
  have hseries := unitary_products_series_bound T hT H hH hw hcH hwidth
  dsimp only at hseries
  have harc := fact_arc.2.2.2
  refine ⟨?_, harc.1, harc.2.1, harc.2.2, ?_⟩
  · rw [roundedEvolution_endpoint hT hH,
      div_eq_mul_one_div (walkEnergy w _) (T : ℝ),
      mul_comm (walkEnergy w _) (1 / (T : ℝ))]
    simp only [walkEnergy, paperWalkSquare]
    rw [paperFrameMult_eq_series hw0 hw, paperFrameMult_deriv_eq_series hw0 hw,
      paperFrameMult_eq_series (w := 0) le_rfl (by positivity)]
    have hprod : (walk (fun s ↦ evol (H s) 1) T).2 = (unitProduct H T).1 :=
      UnitaryProducts.stepProduct_eq_pieceProduct (fun _ _ ↦ rfl) T le_rfl
    rw [← hprod]
    exact hseries.1 _ (evolution_spec (Nat.cast_pos.mpr hT) hH
      (UnitaryProducts.Prose.regulated_of_continuousOn hcH.continuousOn))
  · have hprod : (walk (fun s ↦ evol (H s) 1) T).2 = (unitProduct H T).1 :=
      UnitaryProducts.stepProduct_eq_pieceProduct (fun _ _ ↦ rfl) T le_rfl
    rw [hprod]
    exact roundedEvolution_endpoint hT hH
end UnitaryProducts.PaperProof
