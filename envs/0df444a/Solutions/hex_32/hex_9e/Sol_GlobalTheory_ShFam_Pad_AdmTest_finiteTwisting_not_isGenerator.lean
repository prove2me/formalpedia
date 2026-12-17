-- Prove2me | solution 1 for GlobalTheory.ShFam.Pad.AdmTest.finiteTwisting_not_isGenerator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:10:07.026397+00:00
-- url     : https://prove2.me/submissions/f8912ff4-0985-4935-979b-79b0976d314a

import Mathlib
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_cb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationLtOneOfInvNotMem
import Definitions.hex_e3.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteTwistingNotIsGenerator
import Theorems.hex_d8.hex_a6.Thm_GlobalTheory_ProjSpace_Model_not_isGen_O1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.AdmTest
namespace GlobalTheory.ShFam.Pad.AdmTest
theorem _root_.solution (R : Type) [CommRing R] [Nontrivial R] (N : ℕ) (t : (finiteCoverTwistingSheaf R (N + 1)).lb.Gen) : ¬ t.IsGen :=
  GlobalTheory.ProjSpace.Model.not_isGen_O1 t
end GlobalTheory.ShFam.Pad.AdmTest
