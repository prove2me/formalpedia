-- Prove2me | solution 1 for PositivityTheory.Xgn.TorusUniformizationCompact.ev_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:41:14.238138+00:00
-- url     : https://prove2.me/submissions/3b50d425-e427-472c-ac05-8977f0a664aa

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_d7.hex_e6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationCompact
import Theorems.hex_1f.hex_da.Thm_PositivityTheory_Xgn_TorusUniformizationCompact_ev_apply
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
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TorusUniformizationCompact
open GlobalTheory.CompanionTheory.Ar.RootHt
namespace PositivityTheory.Xgn.TorusUniformizationCompact
theorem _root_.solution {S : Scheme.{0}} {U V : S.Opens} (h : V ≤ U) (z : Sp ℂ ⟶ S) (hz : centre z ∈ V) (t : Γ(S, U)) :
    ev V z hz (S.presheaf.map (homOfLE h).op t) = ev U z (h hz) t := by
  rw [ev_apply, ev_apply, TopCat.Presheaf.germ_res_apply]
end PositivityTheory.Xgn.TorusUniformizationCompact
