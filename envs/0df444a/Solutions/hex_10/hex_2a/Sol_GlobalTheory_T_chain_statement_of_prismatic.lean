-- Prove2me | solution 1 for GlobalTheory.T.chain_statement_of_prismatic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T17:14:48.713781+00:00
-- url     : https://prove2.me/submissions/001a9586-85a1-44d0-b257-60260b9a2958

import Mathlib
import Definitions.hex_39.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainStatementOfPrismatic
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_a4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainStatementOfPrismaticStatement
import Theorems.hex_f9.hex_a3.Thm_GlobalTheory_MixedLocalChains_chainSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CovTop.HypothesesXH → GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → GlobalTheory.Published.PrismaticDieudonnePerfd → ChainSt := by
  first | exact @GlobalTheory.MixedLocalChains.chainSt | exact GlobalTheory.MixedLocalChains.chainSt | (intros; apply GlobalTheory.MixedLocalChains.chainSt <;> assumption)
end _root_.GlobalTheory.T
