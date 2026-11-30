-- Prove2me | solution 1 for PI.OmLocU.Red.resAlg_of_eta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:45:43.308529+00:00
-- url     : https://prove2.me/submissions/4fedf658-e7c6-4343-8563-0af18181386e

import Mathlib
import Definitions.hex_f6.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ResAlgOfSpan
import Definitions.hex_2f.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ThetaSpanHolds
import Theorems.hex_14.hex_ab.Thm_PI_OmLocU_Red_thetaSpan_holds
import Theorems.hex_39.hex_fc.Thm_PI_OmLocU_Red_resAlg_of_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.Red
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Formalism.UG
open PI.VolStabSW PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))
namespace PI.OmLocU.Red
theorem _root_.solution (hE : EtaLink σ J ψ v) : ResAlg σ J ψ v :=
  resAlg_of_span σ J ψ v (thetaSpan_holds σ J ψ v) hE
end PI.OmLocU.Red
