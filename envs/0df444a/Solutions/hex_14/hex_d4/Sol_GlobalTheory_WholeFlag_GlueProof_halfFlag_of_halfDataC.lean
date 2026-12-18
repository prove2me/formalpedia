-- Prove2me | solution 1 for GlobalTheory.WholeFlag.GlueProof.halfFlag_of_halfDataC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T22:34:37.788396+00:00
-- url     : https://prove2.me/submissions/224817f8-77ab-439c-b015-b8c7c036586c

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsAtOfNorms
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_36.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfFlag
import Definitions.hex_a0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtZero
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_65.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtMulTriangular
import Definitions.hex_fb.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartMinorValuationStatement
import Definitions.hex_e6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartHeightBoundStatement
import Definitions.hex_a0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartNormComparisonStatement
import Definitions.hex_7b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartSectionDivisorStatement
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartDegreeFormulaStatement
import Definitions.hex_48.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfFlagOfHalfData
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_62.hex_c7.Thm_GlobalTheory_T_hodge_chart_degree_formula
import Theorems.hex_5e.hex_43.Thm_GlobalTheory_T_hodge_chart_height_bound
import Theorems.hex_6b.hex_66.Thm_GlobalTheory_T_hodge_chart_minor_valuation
import Theorems.hex_3c.hex_10.Thm_GlobalTheory_T_hodge_chart_norm_comparison
import Theorems.hex_c4.hex_b7.Thm_GlobalTheory_T_hodge_chart_section_divisor
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_92.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_T0_LocAt_unitAt_one
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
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
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open MvPolynomial Formalism.BasicNotions.DV
open GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag
open GlobalTheory.Cartier GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.WholeFlag
open IsDedekindDomain GlobalTheory.WholeFlag.Glue
open scoped Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.GlueProof
namespace GlobalTheory.WholeFlag.GlueProof
theorem _root_.solution {F : Type} [Field F] [NumberField F] {Y : Var F} {C : CxSt F} {g : ℕ}
    (A : Fin g → Adl C Y) (p : ℕ) (hp : p.Prime) (hD : HalfDataC A p) : HalfFlag A p := by
  obtain ⟨V, W, ι, U, H, J, d, T, L, m, hJ, hW, hm, hcov, hLcov, hT, hgd, hN, hreg, htest⟩ := hD
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · refine ⟨V, W, ι, U, fun _ => 0, J, fun _ i => i.elim0, hJ, hW, hcov, fun a x _ _ => ⟨fun i => i.elim0, ?_⟩,
      fun a i => i.elim0, fun v _ e y _ z yt _ _ a _ => ⟨fun i => i.elim0, fun i => i.elim0, fun b _ k => k.elim0⟩⟩
    haveI : IsEmpty (Fin (0 + 0)) := ⟨fun i => i.elim0⟩
    rw [Matrix.det_isEmpty]
    exact unitAt_one x
  choose r hr1 hr2 hr3 using hN
  have hyp : Hyp A p V W U H J d T L m r :=
    ⟨hp, hg, hJ, hW, hm, hcov, hLcov, hT, hgd, hr2, fun i v hv e y z yt c h1 h2 h3 => hr3 i v hv e y trivial z yt c h1 h2 h3,
      hreg, htest⟩
  refine ⟨V, W, Idx ι L, chartOpen V U H L m r, chartM V H J, J, chartC V H, hJ, hW,
    GlobalTheory.T.hodge_chart_minor_valuation A p V W U H J d T L m r hyp, GlobalTheory.T.hodge_chart_height_bound A p V W U H J d T L m r hyp, GlobalTheory.T.hodge_chart_norm_comparison A p V W U H J d T L m r hyp, ?_⟩
  intro v hv e y hy z yt hz hyt q hq
  exact ⟨(GlobalTheory.T.hodge_chart_section_divisor A p V W U H J d T L m r hyp v hv e y hy z yt hz hyt q hq).1,
    (GlobalTheory.T.hodge_chart_section_divisor A p V W U H J d T L m r hyp v hv e y hy z yt hz hyt q hq).2,
    fun b hb k i => GlobalTheory.T.hodge_chart_degree_formula A p V W U H J d T L m r hyp v hv e y hy z yt hz hyt q b hq hb k i⟩
end GlobalTheory.WholeFlag.GlueProof
