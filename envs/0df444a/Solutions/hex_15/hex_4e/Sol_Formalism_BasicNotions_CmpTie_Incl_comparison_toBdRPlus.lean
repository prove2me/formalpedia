-- Prove2me | solution 1 for Formalism.BasicNotions.CmpTie.Incl.comparison_toBdRPlus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:58:41.137769+00:00
-- url     : https://prove2.me/submissions/f1bfbaf4-1a20-4d79-b328-5790c3a4eb25

import Definitions.hex_1f.hex_91.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_JOCZero
import Definitions.hex_d0.hex_10.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_JOCBounded
import Definitions.hex_f5.hex_b1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LeafMain
import Theorems.hex_96.hex_74.Thm_Formalism_BasicNotions_CmpTie_Incl_eq_toBdRPlus_of_bounded
import Theorems.hex_9e.hex_9d.Thm_Formalism_BasicNotions_CmpTie_Incl_jOC_bounded
import Theorems.hex_14.hex_de.Thm_Formalism_BasicNotions_CmpTie_Incl_jOC_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie Formalism.BasicNotions.CmpTie.Incl
open GroundTheory.PAdicHodge
variable (l : ℕ) [Fact l.Prime]
namespace Formalism.BasicNotions.CmpTie.Incl
theorem _root_.solution (x : Reformulated.AutPerF.Acris l (Cmp6.OC l)) :
    Cmp6.cP l (Reformulated.AutPerF.Acris.toBdRPlus l (Cmp6.OC l) x) = ACris.iota ℂ_[l] l (Cmp6.cA l x) := by
  have h := eq_toBdRPlus_of_bounded (jOC l) (jOC_zero l) (jOC_bounded l)
  rw [← h]
  show Cmp6.cP l ((Cmp6.cP l).symm (iotaP l (Cmp6.cA l x))) = _
  rw [RingEquiv.apply_symm_apply]
  rfl
end Formalism.BasicNotions.CmpTie.Incl
