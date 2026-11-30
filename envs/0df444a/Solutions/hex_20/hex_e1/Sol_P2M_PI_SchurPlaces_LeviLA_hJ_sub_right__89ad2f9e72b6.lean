-- Prove2me | solution 1 for P2M_PI_SchurPlaces_LeviLA_hJ_sub_right__89ad2f9e72b6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:52:40.52299+00:00
-- url     : https://prove2.me/submissions/cfc90b66-db0a-4d70-8011-3ff2a5d42d31

import Mathlib
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
open PI PI.SchurPlaces PI.SchurPlaces.LeviLA
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
namespace PI.SchurPlaces.LeviLA
theorem _root_.solution (x y y' : Fin n → ℂ) : hJ ε x (y - y') = hJ ε x y - hJ ε x y' := by
  unfold hJ; rw [Matrix.mulVec_sub, dotProduct_sub]
end PI.SchurPlaces.LeviLA
