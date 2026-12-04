-- Prove2me | solution 1 for GlobalTheory.T.short_exact_vector_bundles_rank_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:59:01.129235+00:00
-- url     : https://prove2.me/submissions/0f707d34-bb61-46b0-9d6e-0de03d1afe6f

import Mathlib
import Definitions.hex_97.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesRankAdd
import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesRankAddStatement
import Theorems.hex_70.hex_67.Thm_P2M_GlobalTheory_VBExt_isVB_X__of_shortExact_69f73c0fc56c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (S : ShortComplex X.Modules) (r s : ℕ), S.ShortExact → IsVB S.X₁ r → IsVB S.X₃ s → IsVB S.X₂ (r + s) := by
  first | exact @GlobalTheory.VBExt.isVB_X₂_of_shortExact | exact GlobalTheory.VBExt.isVB_X₂_of_shortExact | (intros; apply GlobalTheory.VBExt.isVB_X₂_of_shortExact <;> assumption)
end _root_.GlobalTheory.T
