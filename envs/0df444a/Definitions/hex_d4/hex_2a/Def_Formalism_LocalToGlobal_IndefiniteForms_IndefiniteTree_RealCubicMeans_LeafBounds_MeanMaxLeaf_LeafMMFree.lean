-- Prove2me | Definitions.hex_d4.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
-- name    : Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:25:51.823801+00:00
-- url     : https://prove2.me/theorems/d42a2d9c-c458-49d2-b211-cc2b58338deb
-- title:
--   Leaf MMFree
-- statement:
--   Definitions and structural lemmas for Leaf MMFree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/MeanMaxLeaf/LeafMMFree.lean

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
def TestLatticeCondition {K : Type} [Field K] [NumberField K] [StarRing K] (n : ℕ) (X' : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ)
    (M : Submodule (𝓞 K) (Fin n → K)) (E : ℝ) : Prop :=
  M.FG ∧ M ≠ ⊥ ∧ (∀ v, IsUnit (X' v).det) ∧ muMaxDef (Pi.basisFun K (Fin n)) X' M ≤ E
end Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts


