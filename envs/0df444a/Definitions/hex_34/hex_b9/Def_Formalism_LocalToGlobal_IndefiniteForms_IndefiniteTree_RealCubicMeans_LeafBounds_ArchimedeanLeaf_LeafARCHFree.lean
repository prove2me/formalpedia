-- Prove2me | Definitions.hex_34.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_ArchimedeanLeaf_LeafARCHFree
-- name    : Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_ArchimedeanLeaf_LeafARCHFree
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:33:58.94685+00:00
-- url     : https://prove2.me/theorems/34b9b251-e6f3-4ba5-91be-6e03fa2783a1
-- title:
--   Leaf ARCHFree
-- statement:
--   Definitions and structural lemmas for Leaf ARCHFree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/ArchimedeanLeaf/LeafARCHFree.lean

import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_ab.hex_0f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundSingleLiftOfDefinitions
import Definitions.hex_0d.hex_31.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundOfConditionsWithErrorForFrames
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open IsDedekindDomain
open Finset
open Formalism.PairingDivisionLocalBalance (Pl wt HtLe meanInf)
open Formalism.HN (muMaxDef htMap)
open Formalism.DivisionValues
open Formalism.L2.Indef
open Formalism.L2.Indef.Tree
namespace Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
def ArchimedeanHeightBound {K : Type} [Field K] [NumberField K] {ι : Type} (zA zA' : ι → K) (B : ℝ) : Prop :=
  ∀ ij, meanInf K (fun v => Real.posLog ‖v.embedding (zA ij)‖) ≤ B ∧
    meanInf K (fun v => Real.posLog ‖v.embedding (zA' ij)‖) ≤ B
end Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts


