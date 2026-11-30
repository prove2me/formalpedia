-- Prove2me | Definitions.hex_a6.hex_f4.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeansFree
-- name    : Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeansFree
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T11:04:57.324639+00:00
-- url     : https://prove2.me/theorems/a6f4a65d-1f6e-53b5-9adc-a811cf895d63
-- title:
--   Leaf Means Free
-- statement:
--   Definitions and structural lemmas for Leaf Means Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/LeafMeansFree.lean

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
open Formalism.DivisionValues
open Formalism.L2.Indef
open Formalism.L2.Indef.Tree
namespace Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
def SlopeMeansBounds {ι : Type} [Fintype ι] (X : ℝ) (sl : ι → ℝ) (T LL0 U E0 cc Qcc Ca Cb : ℝ) : Prop :=
  0 ≤ X ∧ -X ≤ (∑ c, sl c) / (Fintype.card ι : ℝ) ∧ T * X ≤ Ca * LL0 * (U + E0) ∧ T * cc ≤ Cb * LL0 * (U + E0) + T * Qcc
end Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts


