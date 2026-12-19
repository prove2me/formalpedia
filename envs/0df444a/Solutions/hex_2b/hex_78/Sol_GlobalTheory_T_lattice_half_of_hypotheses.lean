-- Prove2me | solution 1 for GlobalTheory.T.lattice_half_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T14:42:28.091115+00:00
-- url     : https://prove2.me/submissions/2c26584f-a99a-4813-a087-4e436b3480af

import Mathlib
import Definitions.hex_20.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeHalfOfPublished
import Definitions.hex_4c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatHalfSt
import Definitions.hex_df.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeHalfOfPrintedResultsStatement
import Theorems.hex_38.hex_55.Thm_GlobalTheory_ChainPts_latHalfSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → GlobalTheory.Published.PrismaticDieudonnePerfd → GlobalTheory.GroupBplus.GroupAllSt → LatHalfSt := by
  first | exact @GlobalTheory.ChainPts.latHalfSt | exact GlobalTheory.ChainPts.latHalfSt | (intros; apply GlobalTheory.ChainPts.latHalfSt <;> assumption)
end _root_.GlobalTheory.T
