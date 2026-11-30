-- Prove2me | solution 1 for GlobalTheory.Grow.integrable_of_lintegral_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:27:17.043965+00:00
-- url     : https://prove2.me/submissions/8a0736e0-587d-490d-9c23-3287ecf51e1e

import Mathlib
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_ce.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_QuotIntegrableIffCutoff
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {G : Type} [Group G] [MeasurableSpace G] {R : Subgroup G}
variable {μR : Measure R} {μG : Measure G} {f f' : G → ℂ} {z z' : ℂ}
namespace GlobalTheory.Grow
theorem _root_.solution {α : Type} [MeasurableSpace α] {μ : Measure α} {b : α → ℝ≥0} (hm : Measurable b)
    (h : ∫⁻ x, b x ∂μ = 1) : Integrable (fun x => (b x : ℝ)) μ ∧ ∫ x, (b x : ℝ) ∂μ = 1 := by
  have hi : Integrable (fun x => (b x : ℝ)) μ :=
    integrable_toReal_of_lintegral_ne_top (f := fun x => (b x : ℝ≥0∞)) hm.coe_nnreal_ennreal.aemeasurable
      (by rw [h]; exact ENNReal.one_ne_top)
  exact ⟨hi, ENNReal.ofReal_eq_one.1 ((lintegral_coe_eq_integral b hi).symm.trans h)⟩
end GlobalTheory.Grow
