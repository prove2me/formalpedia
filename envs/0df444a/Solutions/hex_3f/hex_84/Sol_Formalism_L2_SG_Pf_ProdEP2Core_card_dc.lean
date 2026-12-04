-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdEP2Core.card_dc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:50:44.547054+00:00
-- url     : https://prove2.me/submissions/399b36d3-b393-4167-8a68-dcf3cec35570

import Mathlib
import Definitions.hex_c5.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_IdxCocycle
import Definitions.hex_b5.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IdxRatioConjSub
import Theorems.hex_5c.hex_ac.Thm_Formalism_L2_SG_Pf_ProdEP2Core_dcMap_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEP2Core
open Formalism.L2.SG.Pf.IndexCocycleOrbits
variable {K : Type} [Group K] (A : Subgroup K) (π : K →* A) (H : Subgroup K)
namespace Formalism.L2.SG.Pf.ProdEP2Core
theorem _root_.solution (hπ : ∀ a : A, π a = a) :
    Nat.card (Quotient (Setoid.ker (dcMap A π H))) = (H.map π).index := by
  rw [Subgroup.index, Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ (dcMap_surjective A π H hπ))]
end Formalism.L2.SG.Pf.ProdEP2Core
