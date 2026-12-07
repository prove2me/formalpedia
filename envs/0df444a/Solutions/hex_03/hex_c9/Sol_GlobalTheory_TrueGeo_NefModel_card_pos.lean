-- Prove2me | solution 1 for GlobalTheory.TrueGeo.NefModel.card_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:13:30.025227+00:00
-- url     : https://prove2.me/submissions/176bccfe-bc8d-46a6-aeae-d7c5c58571c1

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_28.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatValEqValAt
import Definitions.hex_1f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEmbeddingsCard
import Definitions.hex_73.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointAlgebraic
import Definitions.hex_2a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MSmoothAndSemiPosIff
import Definitions.hex_54.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfInducedOfInduced
import Definitions.hex_0b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharZeroResidueField
import Theorems.hex_92.hex_e3.Thm_GlobalTheory_AnalyticLineDerivative_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_7b.hex_fe.Thm_GlobalTheory_LengthDualFunctional_main
import Theorems.hex_1f.hex_56.Thm_GlobalTheory_LengthQuotientSpanValuation_main
import Theorems.hex_cc.hex_99.Thm_GlobalTheory_Mean4O_ArMod_finrank_pos
import Theorems.hex_f8.hex_b2.Thm_GlobalTheory_TrueGeo_ClosurePts_main
import Theorems.hex_35.hex_15.Thm_GlobalTheory_TrueGeo_ExtConj_main
import Theorems.hex_12.hex_08.Thm_GlobalTheory_TrueGeo_ExtConj_pts
import Theorems.hex_9b.hex_7d.Thm_GlobalTheory_TrueGeo_FinSum_main
import Theorems.hex_37.hex_f7.Thm_GlobalTheory_TrueGeo_HorizPt_main
import Theorems.hex_5d.hex_e6.Thm_GlobalTheory_TrueGeo_HorizRing_main
import Theorems.hex_c1.hex_1b.Thm_GlobalTheory_TrueGeo_ModelFn_main
import Theorems.hex_03.hex_09.Thm_GlobalTheory_TrueGeo_PlaceFormula_main
import Theorems.hex_ab.hex_43.Thm_GlobalTheory_TrueGeo_ResidueCard_main
import Theorems.hex_af.hex_60.Thm_GlobalTheory_TrueGeo_ValGroup_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.NefModel
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
namespace GlobalTheory.TrueGeo.NefModel
theorem _root_.solution (M : TrueGeo.Model Y) {x : Y.X} (hx : IsClosed ({x} : Set Y.X)) :
    0 < Nat.card (M.X.residueField (M.j x) →+* ℂ) := by
  obtain ⟨_, _⟩ := ExtConj.pts Y x hx
  rw [ResidueCard.main F Y M x hx]
  exact mul_pos Module.finrank_pos Nat.card_pos
end GlobalTheory.TrueGeo.NefModel
