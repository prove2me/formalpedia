-- Prove2me | Definitions.hex_37.hex_dd.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_OneSquareLeaf_LeafOneSquareFree
-- name    : Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_OneSquareLeaf_LeafOneSquareFree
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:25:19.478983+00:00
-- url     : https://prove2.me/theorems/37dd42f0-5d77-5f91-a242-2af862414ff0
-- title:
--   Leaf One Square Free
-- statement:
--   Definitions and structural lemmas for Leaf One Square Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/OneSquareLeaf/LeafOneSquareFree.lean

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
def SquareCoefficientsCondition {K : Type} [Field K] [NumberField K] [StarRing K] {m : ℕ} {Sq : Type}
    (r0 : Fin m × Fin m → K) (rw : Formalism.PairingDivisionLocalBalance.Pl K → Fin m × Fin m → K) (Se Sd : Finset ℕ) (dd hd yy : Fin m × Fin m → ℕ)
    (N : ℕ) (S0 : Finset Sq) (cc qq ee : Sq → ℕ) (zA zA' : Fin m × Fin m → K) (zT : Fin m × Fin m → ℤ → K)
    (zTd : Fin m × Fin m → Bool → ℤ → K) (gT : Fin m × Fin m → ℤ → Formalism.PairingDivisionLocalBalance.Pl K → ℤ) (ch : Formalism.PairingDivisionLocalBalance.Pl K → Bool)
    (N0 : Fin m × Fin m → ℤ → ℕ → ℝ) (dl : Formalism.PairingDivisionLocalBalance.Pl K → ℝ) : Prop :=
  (∀ ij, r0 ij = 1) ∧ (∀ w ij, rw w ij ≠ 0) ∧ (∀ l ∈ Se, l.Prime) ∧
    (∀ ij, dd ij = 2 * hd ij) ∧ (∀ ij, dd ij ≤ 2 * N) ∧ (∀ ij, yy ij + 1 ≤ m) ∧
    (∀ q ∈ S0, cc q ≤ ee q) ∧
    ∀ w : Formalism.PairingDivisionLocalBalance.Pl K, ∀ ij, (vw w (rw w ij) : ℝ) ≤ |(vw w (zA ij) : ℝ)| + |(vw w (zA' ij) : ℝ)| +
      4 * (∑ s ∈ Finset.Icc (1 : ℤ) (hd ij), (|((vw w (zT ij s) + gT ij s w : ℤ) : ℝ)| +
        |((vw w (zTd ij (ch w) s) + gT ij s w : ℤ) : ℝ)|)) +
      5 * (∑ s ∈ Finset.Icc (1 : ℤ) (hd ij), wt Sd (N0 ij s) w) +
      dd ij * wt Se (fun l => 1 / (l : ℝ) ^ 2) w + 6 * dl w +
      yy ij * (2 * ∑ q ∈ S0, (cc q : ℝ) * (vw w (qq q : K) : ℝ))
end Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts


