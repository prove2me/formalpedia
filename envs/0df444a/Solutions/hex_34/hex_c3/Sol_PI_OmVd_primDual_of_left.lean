-- Prove2me | solution 1 for PI.OmVd.primDual_of_left
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:16:10.775065+00:00
-- url     : https://prove2.me/submissions/15120538-6fe4-4426-8d65-11128afb5757

import Mathlib
import Definitions.hex_9f.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVBadTOfFourX
import Definitions.hex_c4.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_PrimCosOf
import Definitions.hex_fe.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVBadTOfThreeX
import Theorems.hex_23.hex_94.Thm_PI_OmVd_oBas1_holds
import Theorems.hex_ba.hex_ca.Thm_PI_OmVd_primDual_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmVd
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
theorem solution (a : ℕ) (hLI : LeftInvO σ J ψ v (n := n) a) : PrimDual σ J ψ v Λ a := by
  exact primDual_of σ J ψ v Λ a (oBas1_holds σ J ψ v Λ) hLI
