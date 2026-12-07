-- Prove2me | solution 1 for GlobalTheory.HilbertSamuel.Data.complexify_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:55:06.439581+00:00
-- url     : https://prove2.me/submissions/4f415004-661a-418d-9cc8-054a94f07bc6

import Mathlib
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_5d.hex_2f.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopRankPowers
import Definitions.hex_9f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtOfNotIsReal
import Definitions.hex_25.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtBaseChange
import Definitions.hex_24.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifyStatement
import Theorems.hex_c8.hex_04.Thm_GlobalTheory_HilbertSamuel_Data_IntegralBound_baseChange
import Theorems.hex_cc.hex_0d.Thm_GlobalTheory_HilbertSamuel_Data_MulBound_mulBoundAt
import Theorems.hex_7f.hex_bd.Thm_GlobalTheory_HilbertSamuel_Geo_Positivity_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange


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
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
open GlobalTheory GlobalTheory.HilbertSamuel GlobalTheory.HilbertSamuel.Data
namespace GlobalTheory.HilbertSamuel.Data
theorem _root_.solution : Complexify := by
  intro F _ _ X β hF _ hS hB
  haveI := hF
  exact ⟨fun σ => hB.mulBoundAt σ, fun E _ _ _ => hS.baseChange E⟩
end GlobalTheory.HilbertSamuel.Data
