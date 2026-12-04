-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.coefInMv_comp_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:37:12.469575+00:00
-- url     : https://prove2.me/submissions/701aa511-0a7a-4991-aae4-450e8dd98a33

import Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_4b.hex_26.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgTrans
import Theorems.hex_bd.hex_25.Thm_Formalism_L2_KerInert_AlgP_coefIn_linSubst
import Theorems.hex_5d.hex_dc.Thm_Formalism_L2_Th1_H_taylorMvComp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv tens4 kernel4 alphaQ stdH matH)
open Formalism.L2.KerInert.AlgP
variable {W : Type} [Fintype W] [DecidableEq W]
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (G : (ι → ℂ) → ℂ) (hG : AnalyticAt ℂ G 0)
    (g : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (M : IntermediateField ℚ ℂ) (hg : ∀ i j, LinearMap.toMatrix' g i j ∈ M)
    (h : CoefInMv G M) : CoefInMv (fun z => G (g z)) M := by
  have e : (fun z => G (g z)) = fun z => G ((LinearMap.toMatrix' g).mulVec z) := by
    funext z
    rw [LinearMap.toMatrix'_mulVec]
  intro ν
  rw [e, Formalism.L2.Th1.H.taylorMvComp ι ι _ G hG]
  exact coefIn_linSubst M _ hg _ h ν
end Formalism.L2.KerInert.AlgP
