-- Prove2me | solution 1 for PositivityTheory.Xgn.TorusUniformizationCompact.ev_appLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:38:36.962934+00:00
-- url     : https://prove2.me/submissions/29e86971-d161-4ee9-ab29-17dc71f3562d

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_d7.hex_e6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationCompact
import Theorems.hex_1a.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchC_germ_closedPoint
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution {S T : Scheme.{0}} (g : T ⟶ S) {U : S.Opens} {V : T.Opens} (h : V ≤ g ⁻¹ᵁ U) (z : Sp ℂ ⟶ T)
    (hz : centre z ∈ V) (hz' : centre (z ≫ g) ∈ U) (t : Γ(S, U)) :
    ev V z hz (g.appLE U V h t) = ev U (z ≫ g) hz' t := by
  have e1 := ArchC.germ_closedPoint (R := .of ℂ) z V hz
  have e2 := ArchC.germ_closedPoint (R := .of ℂ) (z ≫ g) U hz'
  have e3 : g.appLE U V h ≫ (T.presheaf.germ V (centre z) hz ≫ Scheme.stalkClosedPointTo z) =
      S.presheaf.germ U (centre (z ≫ g)) hz' ≫ Scheme.stalkClosedPointTo (z ≫ g) := by
    refine (congrArg (fun q => g.appLE U V h ≫ q) e1).trans (Eq.trans ?_ e2.symm)
    rw [← Category.assoc, Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun q => q.hom t) e3
end PositivityTheory.Xgn.TorusUniformizationCompact
