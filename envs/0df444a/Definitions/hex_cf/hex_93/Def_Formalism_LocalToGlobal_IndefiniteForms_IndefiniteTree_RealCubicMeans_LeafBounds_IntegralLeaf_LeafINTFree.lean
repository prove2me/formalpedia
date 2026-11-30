-- Prove2me | Definitions.hex_cf.hex_93.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_IntegralLeaf_LeafINTFree
-- name    : Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_IntegralLeaf_LeafINTFree
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T05:00:23.963583+00:00
-- url     : https://prove2.me/theorems/cf939a36-d30d-426b-9cfb-a698b22e8f0d
-- title:
--   Leaf INTFree
-- statement:
--   Definitions and structural lemmas for Leaf INTFree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/IntegralLeaf/LeafINTFree.lean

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
open Formalism.PairingDivisionLocalBalance (wt HtLe meanInf)
open Formalism.HN (muMaxDef htMap)
open Formalism.DivisionValues
open Formalism.L2.Indef
open Formalism.L2.Indef.Tree
namespace Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
def NonArchimedeanDefectBound {K : Type} [Field K] [NumberField K] {ι : Type} (dl : Formalism.PairingDivisionLocalBalance.Pl K → ℝ) (zA zA' : ι → K) (B : ℝ) : Prop :=
  (∀ w, 0 ≤ dl w) ∧ (∀ F : Finset (Formalism.PairingDivisionLocalBalance.Pl K), ∑ w ∈ F, lw w * dl w ≤ B) ∧
    ∀ ij, zA ij ≠ 0 ∧ zA' ij ≠ 0 ∧
      ∀ w, -(3 * dl w) ≤ (vw w (zA ij) : ℝ) ∧ -(3 * dl w) ≤ (vw w (zA' ij) : ℝ)
end Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts


