-- Prove2me | Definitions.hex_db.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsParamImageNull
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsParamImageNull
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:16:04.029858+00:00
-- url     : https://prove2.me/theorems/dbf96ad7-97f5-58a8-9fdb-496d15f04922
-- title:
--   Statements Param Image Null
-- statement:
--   Definitions and structural lemmas for Statements Param Image Null, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsParamImageNull.lean

import Mathlib
import Definitions.hex_aa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPtsBddConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo
def ParamImageNull.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (d m : ℕ)
    (V A : Fin m → Set (Fin d → ℂ)) (γ : Fin m → (Fin d → ℂ) → (Σ k, ι k) → ℂ) (N : Set ((Σ k, ι k) → ℂ)),
    (∀ i, IsOpen (V i)) → (∀ i, A i ⊆ V i) → (∀ i, volume (A i) = 0) → (∀ i, AnalyticOnNhd ℂ (γ i) (V i)) →
    (∀ z ∈ N ∩ mcPts P, ∃ i, ∃ w ∈ A i, ∃ c : K → ℂ, (∀ k, c k ≠ 0) ∧ z = torusSmul c (γ i w)) →
    IsPtsNull P d N
end GroundTheory.Heights₂.Heights.LowerBoundFree


