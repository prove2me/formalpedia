-- Prove2me | solution 1 for Formalism.IndefR.Fock.Skew.bdd_of_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:34:50.258254+00:00
-- url     : https://prove2.me/submissions/ffade77c-300d-4e44-8ac7-be7ae4432853

import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_e1.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IntegralTranslate
import Theorems.hex_6a.hex_7b.Thm_Formalism_IndefR_PHeisFC_FD_sub_compact
import Theorems.hex_9b.hex_5c.Thm_Formalism_IndefR_PHeisFC_exU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder Pointwise
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Skew
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fock.Skew
theorem _root_.solution {S T : HSp D} (F : WO S T → ℂ) (hc : Continuous F) (hinv : ∀ (γ : ratL T S) w, F (γ +ᵥ w) = F w) :
    ∃ C, ∀ x, ‖F x‖ ≤ C := by
  obtain ⟨K, hK, hsub⟩ := Formalism.IndefR.PHeisFC.FD_sub_compact T S
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun x => ?_⟩
  obtain ⟨γ, hγ, -⟩ := Formalism.IndefR.PHeisFC.exU T S x
  rw [← hinv γ x]
  exact hC _ (hsub hγ)
end Formalism.IndefR.Fock.Skew
