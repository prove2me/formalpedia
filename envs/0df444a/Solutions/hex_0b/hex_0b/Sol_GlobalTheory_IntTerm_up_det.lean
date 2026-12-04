-- Prove2me | solution 1 for GlobalTheory.IntTerm.up_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:13:37.841178+00:00
-- url     : https://prove2.me/submissions/13678904-493d-47ee-96fe-470046df8b2b

import Mathlib
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IndepOfGqNeZero
import Definitions.hex_5c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMassConst
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Theorems.hex_f2.hex_6a.Thm_GlobalTheory_IntTerm_up_tri

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable {m : ℕ} {u v : Matrix (Fin m) (Fin m) E}
namespace GlobalTheory.IntTerm
theorem _root_.solution (hu : IsUp u) : u.det = 1 := by
  rw [Matrix.det_of_upperTriangular (up_tri hu)]
  exact Finset.prod_eq_one fun i _ => (hu i i).2 rfl
end GlobalTheory.IntTerm
