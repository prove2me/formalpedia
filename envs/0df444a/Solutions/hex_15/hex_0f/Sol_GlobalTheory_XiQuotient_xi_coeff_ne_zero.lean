-- Prove2me | solution 1 for GlobalTheory.XiQuotient.xi_coeff_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:21:20.658048+00:00
-- url     : https://prove2.me/submissions/cc1bc4ac-33c6-4bb9-b18a-c0cd544554c5

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorQuotientTorsionFreeComplete
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2f.hex_e6.Thm_P2M_Formalism_BasicNotions_LocAinf_isUnit_inclW___dfbc296eb1fb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.XiQuotient
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.XiQuotient
theorem _root_.solution : WittVector.constantCoeff AI.ξ ≠ 0 := by
  intro h
  have hu := AI.isUnit_inclW_ξ.map (WittVector.constantCoeff : WCb l →+* Cb l)
  apply hu.ne_zero
  change (inclW l AI.ξ).coeff 0 = 0
  rw [inclW, WittVector.map_coeff]
  change algebraMap (OCb l) (Cb l) (WittVector.constantCoeff AI.ξ) = 0
  rw [h, map_zero]
end GlobalTheory.XiQuotient
