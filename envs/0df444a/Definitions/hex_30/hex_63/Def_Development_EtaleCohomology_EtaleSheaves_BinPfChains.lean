-- Prove2me | Definitions.hex_30.hex_63.Def_Development_EtaleCohomology_EtaleSheaves_BinPfChains
-- name    : Development_EtaleCohomology_EtaleSheaves_BinPfChains
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:58:22.523323+00:00
-- url     : https://prove2.me/theorems/3063c913-dafd-55c1-a565-e21e63ff8ee2
-- title:
--   Bin Pf Chains
-- statement:
--   Definitions and structural lemmas for Bin Pf Chains, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BinPfChains.lean

import Definitions.hex_4a.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ClsBiprodEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
namespace LateralTheory.E.BinPfChains
variable (R : Type) [CommRing R]
instance freeModPres : PreservesColimitsOfShape (Discrete WalkingPair) (ModuleCat.free.{1} (ULift.{1} R)) := by
  have := (ModuleCat.adj.{1} (ULift.{1} R)).leftAdjoint_preservesColimits
  infer_instance
instance freePres : PreservesColimitsOfShape (Discrete WalkingPair) (free R) := by unfold free freeP; infer_instance
instance whPres : PreservesColimitsOfShape (Discrete WalkingPair) ((SimplicialObject.whiskering PSh (Shv R)).obj (free R)) := by
  change PreservesColimitsOfShape (Discrete WalkingPair) ((Functor.whiskeringRight _ _ _).obj (free R))
  infer_instance
instance chainsPres : PreservesColimitsOfShape (Discrete WalkingPair) (chains R) := by
  unfold chains chainsN; infer_instance
end LateralTheory.E.BinPfChains


