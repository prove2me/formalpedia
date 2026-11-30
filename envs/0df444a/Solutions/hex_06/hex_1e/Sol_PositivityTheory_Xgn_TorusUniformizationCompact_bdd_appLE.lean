-- Prove2me | solution 1 for PositivityTheory.Xgn.TorusUniformizationCompact.bdd_appLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:49:11.692996+00:00
-- url     : https://prove2.me/submissions/730cff1d-7f66-4aee-b505-9867cdc6692f

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_d7.hex_e6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationCompact
import Theorems.hex_3f.hex_65.Thm_PositivityTheory_Xgn_TorusUniformizationCompact_ev_appLE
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
theorem _root_.solution {S T : Scheme.{0}} (g : T ⟶ S) {U : S.Opens} {V : T.Opens} (h : V ≤ g ⁻¹ᵁ U)
    {β : Type} {F : Filter β} {p : β → (Sp ℂ ⟶ T)} {t : Γ(S, U)} (ht : t ∈ bdd F (fun i => p i ≫ g) U) :
    g.appLE U V h t ∈ bdd F p V := by
  obtain ⟨C, hC⟩ := ht
  refine ⟨C, ?_⟩
  filter_upwards [hC] with i hi hV
  rw [ev_appLE g h (p i) hV (h hV)]
  exact hi _
end PositivityTheory.Xgn.TorusUniformizationCompact
