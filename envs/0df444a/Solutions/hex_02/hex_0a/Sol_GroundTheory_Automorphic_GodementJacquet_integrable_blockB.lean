-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.integrable_blockB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:53:43.176753+00:00
-- url     : https://prove2.me/submissions/a32c23c3-8988-4c1a-b677-c33a3bfd9d50

import Mathlib
import Definitions.hex_2e.hex_c4.Def_GroundTheory_AutomorphicForms_GL2_GJFEHeightsilinear
import Definitions.hex_70.hex_91.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockPoint
import Theorems.hex_ee.hex_84.Thm_GroundTheory_Automorphic_GodementJacquet_isCentralCoeff_coeff
import Theorems.hex_a8.hex_4f.Thm_GroundTheory_Automorphic_GodementJacquet_norm_inv_mul_qs_sub_lt_one
import Theorems.hex_9f.hex_59.Thm_GroundTheory_Automorphic_GodementJacquet_IsCentralCoeff_integrable_zeta
import Theorems.hex_d5.hex_dd.Thm_GroundTheory_Automorphic_GodementJacquet_IsCentralCoeff_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
variable [MeasurableSpace F] [BorelSpace F] [NeZero m]
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [TotallyDisconnectedSpace H]
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (GL (Fin m) F × H) W}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (hσ : IsSmooth σ) {α : ℂ} (hα0 : α ≠ 0)
    (hα : ∀ v, σ (centralUnif F m, 1) v = α • v)
    (hsupp : ∀ v : W, ∀ ℓ ∈ smoothVectors (Representation.dual σ),
      ∃ C : Set (GL (Fin m) F), IsCompact C ∧
        ∀ g, ℓ (σ (g, 1) v) ≠ 0 → ∃ j : ℤ, centralUnif F m ^ j * g ∈ C)
    (μ : Measure (GL (Fin m) F)) [μ.IsHaarMeasure] {Φ : Matrix (Fin m) (Fin m) F → ℂ}
    (hΦ : IsSchwartzBruhat Φ) (v : W) {ℓ : Module.Dual ℂ W}
    (hℓ : ℓ ∈ smoothVectors (Representation.dual σ)) {s : ℂ}
    (hs' : ((LocalField.residueCard F : ℝ) ^ m) ^ (-(m : ℤ)) < ‖α * qs F s ^ m‖) :
    Integrable (fun g : GL (Fin m) F =>
      Φ (g : Matrix (Fin m) (Fin m) F) * detPow g ((m : ℂ) - s) * ℓ (σ (g⁻¹, 1) v)) μ :=
  (isCentralCoeff_coeff hσ hα0 hα hsupp v hℓ).inv.integrable_zeta μ hΦ
    (norm_inv_mul_qs_sub_lt_one hα0 hs')
end GroundTheory.Automorphic.GodementJacquet
