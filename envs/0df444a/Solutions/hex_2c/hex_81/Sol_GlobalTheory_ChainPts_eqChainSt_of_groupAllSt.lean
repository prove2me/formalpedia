-- Prove2me | solution 1 for GlobalTheory.ChainPts.eqChainSt_of_groupAllSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T16:06:29.094069+00:00
-- url     : https://prove2.me/submissions/301bd966-eda9-4238-bea2-109ec81964b9

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_4c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatHalfSt
import Definitions.hex_ec.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateOneOfPrintedResultsStatement
import Definitions.hex_61.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelVerticalLettersSetupStatement
import Definitions.hex_df.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeHalfOfPrintedResultsStatement
import Definitions.hex_a0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantChainPointsHyp
import Theorems.hex_1c.hex_16.Thm_GlobalTheory_ChainPts_htHalfSt_of_htOneSt
import Theorems.hex_d1.hex_82.Thm_GlobalTheory_ChainPts_eqChainSt_of_halves
import Theorems.hex_59.hex_7d.Thm_GlobalTheory_T_hodge_tate_one_of_prismaticDieudonne
import Theorems.hex_2b.hex_78.Thm_GlobalTheory_T_lattice_half_of_hypotheses


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory GlobalTheory.ChainPts
namespace GlobalTheory.ChainPts
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → GlobalTheory.Published.PrismaticDieudonnePerfd →
    GlobalTheory.GroupBplus.GroupAllSt → EqChainSt := fun h₁ h₂ h₃ h₄ =>
  eqChainSt_of_halves (htHalfSt_of_htOneSt (GlobalTheory.T.hodge_tate_one_of_prismaticDieudonne h₁ h₂ h₃ h₄)) (GlobalTheory.T.lattice_half_of_hypotheses h₁ h₂ h₃ h₄)
end GlobalTheory.ChainPts
