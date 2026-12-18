-- Prove2me | solution 1 for GlobalTheory.CovHt.RankInj.exOf_none
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T21:57:07.470831+00:00
-- url     : https://prove2.me/submissions/9fbb087b-56e6-4541-9bac-004d18e9b519

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_c5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentsBijectModuliComponentsStatement
import Definitions.hex_fc.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArcZeroCuspSec
import Definitions.hex_10.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoPowMulExp
import Definitions.hex_90.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueRuleOfRegular
import Definitions.hex_b3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrPtOfEigFrame
import Definitions.hex_27.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaDictionaryComparison
import Definitions.hex_f9.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CanonicalExponents
import Definitions.hex_46.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentsPeterssonOrthogonalAndMasses
import Definitions.hex_38.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormRankLeSections
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_84.hex_e4.Thm_GlobalTheory_AllWt_wtOf_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField Filter Topology
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.RankInj
open GlobalTheory.AllWt GlobalTheory.CovHt.Link
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}
namespace GlobalTheory.CovHt.RankInj
theorem _root_.solution (la : GlobalTheory.AllWt.Weight S.Dw) : exOf S.Dw la 0 none = 0 := by
  show (wtOf S.Dw la 0).2 = 0
  rw [wtOf_snd, mul_zero]
end GlobalTheory.CovHt.RankInj
