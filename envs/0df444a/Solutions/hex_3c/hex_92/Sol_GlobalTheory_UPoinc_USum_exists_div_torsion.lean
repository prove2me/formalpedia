-- Prove2me | solution 1 for GlobalTheory.UPoinc.USum.exists_div_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T03:36:29.618486+00:00
-- url     : https://prove2.me/submissions/2a238365-8736-47a7-bed9-2974b5dcb735

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_ac.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameOfUSame
import Definitions.hex_01.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsFrameTwoLevels
import Definitions.hex_c3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSystemValueEqRootMulThetaConstant
import Definitions.hex_56.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenNonemptyCrystallineTrait
import Definitions.hex_76.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTraitLabelsSurjectiveKernel
import Definitions.hex_a6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabelsUnitaryClassicalTraitStatement
import Definitions.hex_f4.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassicalPointCentredClosedPointArithmetic
import Definitions.hex_be.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryEqReflOfCongrModGeThree
import Definitions.hex_62.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeClassSumsOfTermsPrescribedNormsStatement
import Definitions.hex_bf.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisAutConjugateFieldPointsCoverStatement
import Definitions.hex_b1.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryThetaFourierClassSumsDeeperIntegral
import Theorems.hex_7f.hex_ac.Thm_GlobalTheory_UPoinc_USum_gLab_of
import Theorems.hex_c0.hex_35.Thm_GlobalTheory_UPoinc_USum_be_nonneg
import Theorems.hex_64.hex_b9.Thm_GlobalTheory_UPoinc_USum_sc_pos
import Theorems.hex_31.hex_09.Thm_GlobalTheory_UPoinc_USum_prime_eq_of_cen
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_47.hex_59.Thm_Formalism_MainNotions_Lnk_sc_pos
import Theorems.hex_e0.hex_e4.Thm_GlobalTheory_AdLat_Tower_exists_div
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_a8.hex_80.Thm_GlobalTheory_Discrepancy_DivOver_Through_of_specializes
import Theorems.hex_84.hex_ad.Thm_GlobalTheory_Poinc_exists_cen_main
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_9e.hex_28.Thm_GlobalTheory_SecLift_exists_div
import Theorems.hex_92.hex_67.Thm_GlobalTheory_ShFam_GradedDiv_exists_div
import Theorems.hex_a6.hex_49.Thm_GlobalTheory_T_exists_labels_unitaryClassicalTrait
import Theorems.hex_93.hex_db.Thm_GlobalTheory_TateSeq_exists_div
import Theorems.hex_79.hex_2b.Thm_GlobalTheory_TwistSplit_exists_div
import Theorems.hex_13.hex_cb.Thm_GlobalTheory_UPoinc_UCTraitEx_exists_uCTrait_of_open
import Theorems.hex_0a.hex_e7.Thm_GlobalTheory_UPoinc_UIsLabW_uIsLab
import Theorems.hex_b2.hex_cd.Thm_GlobalTheory_UPoinc_USetup_hasDiv
import Theorems.hex_8e.hex_28.Thm_GlobalTheory_UPoinc_USum_GLab_exists_div
import Theorems.hex_3f.hex_e2.Thm_GlobalTheory_UPoinc_nonempty_uWit
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_ZH_RatModel_Div_of_specializes
import Theorems.hex_13.hex_de.Thm_GlobalTheory_ZH_TorsCrd_cen
import Theorems.hex_de.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_exists_div
import Theorems.hex_f4.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_div
import Theorems.hex_8c.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionDivision_exists_div
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.USum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {cf : Coeff l} {C : UCompact Xo cf}
namespace GlobalTheory.UPoinc.USum
theorem _root_.solution (hpq : 1 ≤ Dw.p + Dw.q) (X : USetup C) (z : X.M.Z) {k : ℕ} (hk : 2 ≤ k)
    (hd : k ∣ X.S.r * X.S.N) : ∃ a : X.S.Gam, k • a = 0 ∧ X.M.Div X.S.th a z := by
  haveI := X.M.qc
  haveI : CompactSpace X.M.Z := QuasiCompact.compactSpace_of_compactSpace X.M.s
  obtain ⟨z', hz', hcl⟩ := (isClosed_closure (s := {z})).exists_closed_singleton ⟨z, subset_closure rfl⟩
  have hsp : z ⤳ z' := specializes_iff_mem_closure.2 hz'
  obtain ⟨p, _, y₀, hy₀, -⟩ := exists_cen_main _ _ X.M z' hcl ⊤ ⟨z, trivial⟩
  obtain ⟨U, hU, hct⟩ := UCTraitEx.exists_uCTrait_of_open E H Dw hpq l Xo cf C X p
  obtain ⟨p', _, y, hy, hyU⟩ := exists_cen_main _ _ X.M z' hcl U hU
  obtain rfl : p = p' := prime_eq_of_cen hy₀ hy
  obtain ⟨ct, -⟩ := hct y hyU
  obtain ⟨wi⟩ := nonempty_uWit X
  obtain ⟨yy, hyy⟩ := GlobalTheory.T.exists_labels_unitaryClassicalTrait E H Dw hpq l Xo cf C X wi p _ ct
  obtain ⟨a, ha, hdv⟩ := (gLab_of hyy.uIsLab).exists_div X.hasDiv ct.cen
    (fun x => div_nonneg (mul_nonneg (sc_pos ct).le (by exact_mod_cast be_nonneg ct.T x)) zero_le_two) hk hd
  exact ⟨a, ha, hdv.of_specializes (hy ▸ hsp)⟩
end GlobalTheory.UPoinc.USum
