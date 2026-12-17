-- Prove2me | solution 1 for GlobalTheory.ConstLat.MinorQuot.colMinor_insert_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:05:35.199482+00:00
-- url     : https://prove2.me/submissions/7bb10beb-b04a-4d96-aac8-998820d4236c

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_da.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnMinorNormInequality
import Theorems.hex_2e.hex_01.Thm_GlobalTheory_ConstLat_MinorQuot_colMinor_nonneg
import Theorems.hex_85.hex_2f.Thm_GlobalTheory_ConstLat_MinorQuot_le_colMinor
import Theorems.hex_b7.hex_3a.Thm_GlobalTheory_ConstLat_MinorQuot_colMinor_le
import Theorems.hex_7c.hex_59.Thm_GlobalTheory_ConstLat_MinorQuot_exists_equiv_insert
import Theorems.hex_95.hex_c2.Thm_GlobalTheory_ConstLat_MinorQuot_det_expand
import Theorems.hex_09.hex_96.Thm_GlobalTheory_ConstLat_MinorQuot_apply_sum_le
import Theorems.hex_84.hex_af.Thm_Formalism_L2_PjFree_supN_nonneg
import Theorems.hex_fa.hex_cd.Thm_Formalism_L2_Pj_supN_nonneg
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c2.hex_fa.Thm_GlobalTheory_ConstLat_le_supN
import Theorems.hex_71.hex_3a.Thm_GlobalTheory_ConstLat_supN_nonneg
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_66.hex_87.Thm_GlobalTheory_Toroidal_IsMonomial_nonneg
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a7.hex_1e.Thm_GlobalTheory_VB_IsMaxSubDeg_nonneg
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.MinorQuot
variable {K : Type} [Field K] (w : AbsoluteValue K ℝ) {n g : ℕ} (H : Matrix (Fin n) (Fin g) K)
namespace GlobalTheory.ConstLat.MinorQuot
theorem _root_.solution (hw : IsNonarchimedean w) (S : Finset (Fin g)) {i : Fin g} (hi : i ∉ S)
    (u : Fin g → K) (hu1 : u i = 1) (hu : ∀ l, l ∉ S → l ≠ i → u l = 0) :
    colMinor w H (insert i S) ≤ colMinor w H S * supN w (H.mulVec u) := by
  let e := S.equivFin.symm
  obtain ⟨e', h0, hs⟩ := exists_equiv_insert e hi
  have hr : 0 ≤ colMinor w H S * supN w (H.mulVec u) := mul_nonneg (colMinor_nonneg w H S) (supN_nonneg w _)
  refine colMinor_le w H e' hr fun τ => ?_
  rw [det_expand H e e' h0 hs u hu1 hu]
  refine apply_sum_le w hw _ _ hr fun r _ => ?_
  rw [map_mul, map_mul, map_pow, w.map_neg, map_one, one_pow, one_mul, mul_comm]
  exact mul_le_mul (le_colMinor w H e _) (le_supN w _ _) (w.nonneg _) (colMinor_nonneg w H S)
end GlobalTheory.ConstLat.MinorQuot
