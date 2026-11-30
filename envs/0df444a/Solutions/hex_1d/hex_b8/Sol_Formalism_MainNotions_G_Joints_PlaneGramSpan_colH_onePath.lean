-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.PlaneGramSpan.colH_onePath
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:06:46.482198+00:00
-- url     : https://prove2.me/submissions/88141d2f-4651-425a-a5ff-a6e21b4df152

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_89.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardFilterValLt
import Definitions.hex_5f.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpanG
import Theorems.hex_86.hex_71.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_colH_oneMu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.PlaneGramSpan
open Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints.PlaneGramSpan
theorem _root_.solution {n N : ℕ} {LL : Letters (Fin N)} {d : Fin N → ℕ} (P : PPath n N LL d) (c : ℤ)
    (i : Fin (N + 1)) (c' : ℤ) :
    colH ((onePath P c).mu i) c' = if c' + (if 1 ≤ c then 0 else 1) ≤ 0 then n
      else if c' + (if 1 ≤ c then 0 else 1) = 1 then colH (P.mu i) c else 0 :=
  colH_oneMu (fun i => colH (P.mu i) c) _ i (colH_le _ _) c'
end Formalism.MainNotions.G.Joints.PlaneGramSpan
