-- Prove2me | solution 1 for GlobalTheory.T.chart_embedding_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:34:37.82696+00:00
-- url     : https://prove2.me/submissions/fefc24db-b37e-4230-9ba6-c78abf7d29c0

import Mathlib
import Definitions.hex_e4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartEmbeddingHolds
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_6f.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartEmbeddingHoldsStatement
import Theorems.hex_7f.hex_b2.Thm_GlobalTheory_LocM_Cht_embSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.LocM.Cht.EmbSt := by
  first | exact @GlobalTheory.LocM.Cht.embSt | exact GlobalTheory.LocM.Cht.embSt | (intros; apply GlobalTheory.LocM.Cht.embSt <;> assumption)
end _root_.GlobalTheory.T
