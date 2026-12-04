-- Prove2me | solution 1 for GlobalTheory.PrismS.IoDescent.theta_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:36:24.98068+00:00
-- url     : https://prove2.me/submissions/851f7d27-dc1e-4c7d-958c-7895305ebc19

import Mathlib
import Definitions.hex_88.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbWInjective
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_79.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachInclusionPowerSeriesIntoOneTmulAinf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_04.hex_17.Thm_GlobalTheory_UnramIdem_ringHom_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Prism GlobalTheory.PrismS
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PrismS GlobalTheory.PrismS.IoDescent
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.PrismS.IoDescent
theorem _root_.solution (K : FinExt l) (c : ℤ_[l]) :
    Formalism.Per.θ l (algebraMap ℤ_[l] (Ainf l) c) = intToOC K (algebraMap ℤ_[l] ↥(OL K) c) :=
  Subtype.ext ((GlobalTheory.UnramIdem.ringHom_eq ((Formalism.Per.θ l).comp (algebraMap ℤ_[l] (Ainf l))) c).trans
    (GlobalTheory.UnramIdem.ringHom_eq ((intToOC K).comp (algebraMap ℤ_[l] ↥(OL K))) c).symm)
end GlobalTheory.PrismS.IoDescent
