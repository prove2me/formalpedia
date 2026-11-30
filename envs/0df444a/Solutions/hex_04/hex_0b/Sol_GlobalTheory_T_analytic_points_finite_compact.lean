-- Prove2me | solution 1 for GlobalTheory.T.analytic_points_finite_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:20:31.180305+00:00
-- url     : https://prove2.me/submissions/a54023ae-7c89-4e11-9591-7cc4082b9014

import Mathlib
import Definitions.hex_d3.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AnalyticPointsFiniteCompact
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_d2.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AnalyticPointsFiniteCompactStatement
import Theorems.hex_ea.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_TorusUnif_compact_of_finite_generic
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)]
    (y : (Σ k, J k) → Ω) (ξ : Sp Ω ⟶ X), (∀ q : X, genPt ξ ⤳ q) →
    CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) → ∀ (Z' : Scheme.{0}) (f : Z' ⟶ XQ X), IsFinite f →
    @CompactSpace (Sp ℂ ⟶ Z') (anTop Z') := by
  first | exact @GlobalTheory.CompanionTheory.Ar.TorusUnif.compact_of_finite_generic | exact GlobalTheory.CompanionTheory.Ar.TorusUnif.compact_of_finite_generic | (intros; apply GlobalTheory.CompanionTheory.Ar.TorusUnif.compact_of_finite_generic <;> assumption)
end _root_.GlobalTheory.T
