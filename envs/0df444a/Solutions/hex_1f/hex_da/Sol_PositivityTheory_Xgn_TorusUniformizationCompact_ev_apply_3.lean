-- Prove2me | solution 3 for PositivityTheory.Xgn.TorusUniformizationCompact.ev_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:10:12.554192+00:00
-- url     : https://prove2.me/submissions/f789d9ff-243e-484a-a595-56329cb9798d

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_d7.hex_e6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationCompact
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
theorem solution {S : Scheme.{0}} (U : S.Opens) (z : Sp ℂ ⟶ S) (hz : centre z ∈ U) (t : Γ(S, U)) :
    ev U z hz t = (Scheme.stalkClosedPointTo z).hom (S.presheaf.germ U (centre z) hz t) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Scheme.stalkClosedPointTo; try unfold S.presheaf.germ; try unfold centre; first | rfl | simp_all | ring | omega | grind | aesop)
