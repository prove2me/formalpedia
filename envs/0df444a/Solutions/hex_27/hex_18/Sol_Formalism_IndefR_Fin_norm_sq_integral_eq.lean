-- Prove2me | solution 1 for Formalism.IndefR.Fin.norm_sq_integral_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:27:23.370627+00:00
-- url     : https://prove2.me/submissions/0fe30ea4-f5ab-49d6-8c61-67cedf9c81c4

import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} (S T : HSp D)
namespace Formalism.IndefR.Fin
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) {g g' : MO S T → ℂ} (hg : IsThetaFunO ψ S T g)
    (hg' : IsThetaFunO ψ S T g') (μ : Measure (MO S T)) (𝓕 : Set (MO S T)) (hμ : μ.IsAddHaarMeasure)
    (h𝓕 : IsAddFundamentalDomain (ratL T S) 𝓕 μ)
    (h : ∫⁻ w in 𝓕, ‖g w‖ₑ ^ 2 ∂μ = ∫⁻ w in 𝓕, ‖g' w‖ₑ ^ 2 ∂μ) :
    ∫ w in 𝓕, ‖g w‖ ^ 2 ∂μ = ∫ w in 𝓕, ‖g' w‖ ^ 2 ∂μ := by
  have key : ∀ k : MO S T → ℂ, Continuous k →
      ∫ w in 𝓕, ‖k w‖ ^ 2 ∂μ = (∫⁻ w in 𝓕, ‖k w‖ₑ ^ 2 ∂μ).toReal := by
    intro k hk
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun w => sq_nonneg _))
      (hk.norm.pow 2).aestronglyMeasurable]
    congr 1
    apply lintegral_congr
    intro w
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
  rw [key g hg.3, key g' hg'.3, h]
end Formalism.IndefR.Fin
