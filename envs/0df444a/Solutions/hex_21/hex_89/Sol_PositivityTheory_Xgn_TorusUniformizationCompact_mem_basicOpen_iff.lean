-- Prove2me | solution 1 for PositivityTheory.Xgn.TorusUniformizationCompact.mem_basicOpen_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:39:29.398502+00:00
-- url     : https://prove2.me/submissions/787c337a-8c9f-4e32-a222-9b2d2ef48092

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
theorem _root_.solution {S : Scheme.{0}} {U : S.Opens} (z : Sp ℂ ⟶ S) (hz : centre z ∈ U) (g : Γ(S, U)) :
    centre z ∈ S.basicOpen g ↔ ev U z hz g ≠ 0 := by
  rw [Scheme.mem_basicOpen S g (centre z) hz, ev_apply, ← isUnit_iff_ne_zero]
  exact ⟨fun h => h.map _, fun h => (Scheme.isLocalHom_stalkClosedPointTo' z).map_nonunit _ h⟩
end PositivityTheory.Xgn.TorusUniformizationCompact
