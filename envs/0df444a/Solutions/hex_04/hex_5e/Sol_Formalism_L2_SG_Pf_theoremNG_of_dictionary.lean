-- Prove2me | solution 1 for Formalism.L2.SG.Pf.theoremNG_of_dictionary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:34:58.636897+00:00
-- url     : https://prove2.me/submissions/0e364562-3dd4-41f7-8b15-306f52aa1075

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
import Theorems.hex_c8.hex_1e.Thm_Formalism_L2_SG_Pf_glue_constant_thirty_nine
import Theorems.hex_72.hex_44.Thm_Formalism_L2_SG_NGDict_local_counting_bound_thirty_nine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.NGDict
namespace Formalism.L2.SG.Pf
theorem _root_.solution (k r : ℕ) (hk : 4 * r + 7 ≤ k) (hD : DictAll k r) :
    Formalism.MainNotions.NonGenericAndKTwoTheorems.NonGenericLocalBound k r 39 :=
  local_counting_bound_thirty_nine k r hk (glue_constant_thirty_nine k r) hD
end Formalism.L2.SG.Pf
