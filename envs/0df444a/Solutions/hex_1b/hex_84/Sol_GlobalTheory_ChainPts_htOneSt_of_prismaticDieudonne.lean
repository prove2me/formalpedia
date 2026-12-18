-- Prove2me | solution 1 for GlobalTheory.ChainPts.htOneSt_of_prismaticDieudonne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T11:13:13.327137+00:00
-- url     : https://prove2.me/submissions/d45bdd5e-88e7-447c-bd55-498c4edf7096

import Mathlib
import Definitions.hex_4c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatHalfSt
import Definitions.hex_ce.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelWithPresentationStatement
import Definitions.hex_ff.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelLettersPresentationStatement
import Definitions.hex_bf.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateOneOfPublished
import Theorems.hex_78.hex_89.Thm_GlobalTheory_LocM_isDiscreteValuationRing_V
import Theorems.hex_a1.hex_8a.Thm_GlobalTheory_T_exists_normal_model_with_presentation
import Theorems.hex_03.hex_05.Thm_GlobalTheory_T_local_model_letters_presentation
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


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
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → GlobalTheory.Published.PrismaticDieudonnePerfd →
    GlobalTheory.GroupBplus.GroupAllSt → HTOneSt := by
  intro h1 h2 h3 h4 D O hO p _ W hW jc hj z
  haveI := isDiscreteValuationRing_V z.Z.i.c (Fact.out : p.Prime) hW
  intro c
  obtain ⟨B₁, f₁, hn, hr, oo, π, u, hπ, hu, hoo⟩ := GlobalTheory.T.exists_normal_model_with_presentation h1 h2 h3 h4 D O hO p W hW jc hj z c
  obtain ⟨lw, wl, hwl, hlw⟩ := GlobalTheory.T.local_model_letters_presentation z.Z (f₁.f ≫ (nmodel z.Z).compι c) (xAll O.S) oo π u hu hoo
  exact ⟨B₁, f₁, hn, hr, lw, oo, ⟨π, wl, hπ, hwl⟩, hlw, hoo⟩
end GlobalTheory.ChainPts
