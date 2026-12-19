-- Prove2me | solution 1 for GlobalTheory.ChainPts.latHalfSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T14:28:27.906484+00:00
-- url     : https://prove2.me/submissions/8611c46b-6a82-4b9f-941c-ee0b40a676ff

import Mathlib
import Definitions.hex_4c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatHalfSt
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransport
import Definitions.hex_7d.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUniquenessOfCoveringStatement
import Definitions.hex_9d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainCoverOfPrintedResultsStatement
import Definitions.hex_20.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeHalfOfPublished
import Theorems.hex_a0.hex_b1.Thm_GlobalTheory_ChainPts_latHalfSt_of
import Theorems.hex_b5.hex_14.Thm_GlobalTheory_T_chain_cover_of_hypotheses
import Theorems.hex_47.hex_76.Thm_GlobalTheory_T_lattice_uniqueness_of_covering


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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory GlobalTheory.ChainPts
namespace GlobalTheory.ChainPts
theorem _root_.solution (h₁ : GlobalTheory.CovTop.Hypotheses2) (h₂ : GlobalTheory.CovHt.HypothesesH) (h₃ : GlobalTheory.Published.PrismaticDieudonnePerfd)
    (h₄ : GlobalTheory.GroupBplus.GroupAllSt) : LatHalfSt :=
  latHalfSt_of (GlobalTheory.T.lattice_uniqueness_of_covering h₁) (GlobalTheory.T.chain_cover_of_hypotheses h₁ h₂ h₃ h₄)
end GlobalTheory.ChainPts
