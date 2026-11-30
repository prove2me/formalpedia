-- Prove2me | solution 1 for GlobalTheory.T.flagStep_locallyStandard_dualCoeff_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:57:41.550406+00:00
-- url     : https://prove2.me/submissions/1c562c93-4236-4b93-b766-86dc43659bd1

import Mathlib
import Definitions.hex_bc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagStepLocallyStandardDualCoeffIntegral
import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_96.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagStepLocallyStandardDualCoeffIntegralStatement
import Theorems.hex_5e.hex_8a.Thm_GlobalTheory_locCoef_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] {M : Formalism.MainNotions.S.Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : Formalism.MainNotions.S.Loc.HermSp M V} {r : ℕ} (Fr : Formalism.MainNotions.S.LocNG.FrameD H r) (n : V ≃ₗ[E] V), n ∈ Fr.N → ∀ (L : Submodule M.L.O (H.Wb Fr.f)) (a : Fin r) (v : V), v ∈ Fr.Fj (a.val + 1) → v ∈ Formalism.MainNotions.S.LocNG.img n (Fr.LamStd L) → H.h v (Fr.es a) ∈ M.L.O := by
  first | exact @GlobalTheory.locCoef_integral | exact GlobalTheory.locCoef_integral | (intros; apply GlobalTheory.locCoef_integral <;> assumption)
end _root_.GlobalTheory.T
