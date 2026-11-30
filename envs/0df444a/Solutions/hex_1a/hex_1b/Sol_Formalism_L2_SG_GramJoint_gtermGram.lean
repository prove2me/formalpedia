-- Prove2me | solution 1 for Formalism.L2.SG.GramJoint.gtermGram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:33:26.966615+00:00
-- url     : https://prove2.me/submissions/48466375-26a2-4ef6-810e-2154d36fe095

import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Theorems.hex_f2.hex_b7.Thm_Formalism_L2_SG_GramJoint_gramDetFlag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.GramJoint
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Lat
namespace Formalism.L2.SG.GramJoint
theorem _root_.solution (D : D7) : GtermGram D := by
  intro X u u' t
  rw [X.G_eq t, gramDetFlag D.host.E (hS D) D.R.rS _ _ (X.fl t).fl (X.fl' t).fl, ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_mul]
end Formalism.L2.SG.GramJoint
