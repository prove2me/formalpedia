-- Prove2me | solution 1 for GlobalTheory.DetLine.FlatMul.exists_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:42:32.729714+00:00
-- url     : https://prove2.me/submissions/d00c3741-ca0f-4f19-99e2-987436bffbb4

import Mathlib
import Definitions.hex_6c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFramedChartSnc
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionOfChg
import Definitions.hex_1d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDerivAt0CompLinear
import Definitions.hex_5f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigFrameMatch
import Definitions.hex_e6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerValMulWedgeCoord
import Definitions.hex_e7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVecEquiv
import Definitions.hex_30.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsComponentSamePeriodSpaceStatement
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_03.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodsInFrameOffBoundary
import Definitions.hex_99.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodLinearAlgebraHodgeSequenceExact
import Definitions.hex_9e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalCoordinateLatticeIsometryDetOne
import Definitions.hex_7f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlatOfConstMulPeriodDeterminant
import Theorems.hex_e9.hex_8b.Thm_GlobalTheory_DetLine_FlatMul_eq_zero_of_real_smul_mem
import Theorems.hex_25.hex_73.Thm_GlobalTheory_DetLine_FlatMul_sub_mem_of_ex_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_f4.hex_e1.Thm_GlobalTheory_HolSecAlg_sub_mem_of_ex_eq
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_42.hex_b5.Thm_GlobalTheory_PELPeriod_sub_mem_of_ex_eq
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianCompactForm GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.DetLine
open GlobalTheory GlobalTheory.DetLine GlobalTheory.DetLine.FlatMul
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Geo.Tor.Host E} {D : Datum H} {l : Level H}
namespace GlobalTheory.DetLine.FlatMul
theorem _root_.solution {s s' : Sp ℂ ⟶ Sp (KA l)} {o : Obj D l (baseKA l) s} {o' : Obj D l (baseKA l) s'} {g g' : ℕ}
    {u : HolUnif o.t.G o.t.PP.L g} {u' : HolUnif o'.t.G o'.t.PP.L g'} {Hm : Matrix (Fin g) (Fin g) ℂ}
    {Hm' : Matrix (Fin g') (Fin g') ℂ} {φ : (Fin g → ℂ) ≃ₗ[ℝ] (Fin g' → ℂ)} (hφ : IsTransport o o' u u' Hm Hm' φ)
    {Di : Datum H} {t : D.La →ₗ[𝓞 E] Di.La} (ht : ∀ b, ∃ a e, b = t a + l.M' • e)
    {P : Di.La →+ (Fin g → ℂ)} {P' : Di.La →+ (Fin g' → ℂ)} (hP : Marked o u Di t P) (hP' : Marked o' u' Di t P') :
    ∃ gm : Di.La ≃ₗ[𝓞 E] Di.La, IsLev l Di gm ∧ ∀ a, φ (P a) = P' (gm a) := by
  obtain ⟨i1, r1, a1, e1⟩ := hP
  obtain ⟨i2, r2, a2, e2⟩ := hP'
  obtain ⟨hΛ, hact, -, heta, -⟩ := hφ
  choose f hf using fun a => (r2 _).1 ((hΛ (P a)).2 ((r1 _).2 ⟨a, rfl⟩))
  have hsm : ∀ (a : 𝓞 E) v, f (a • v) = a • f v := fun a v => by
    obtain ⟨T, hT, hTP⟩ := a1 a
    obtain ⟨T', hT', hTP'⟩ := a2 a
    have := u'.discrete
    refine i2 ?_
    rw [hf, hTP, hTP', hf, ← sub_eq_zero]
    refine eq_zero_of_real_smul_mem u'.Λ fun r => ?_
    rw [smul_sub, ← map_smul φ, ← map_smul T, ← map_smul T', ← map_smul φ]
    exact sub_mem_of_ex_eq u' ((hact a _ _ (hT _)).trans (hT' _).symm)
  let F : Di.La →ₗ[𝓞 E] Di.La := ⟨⟨f, fun a b => i2 (by rw [map_add, hf, hf, hf, map_add, map_add])⟩, hsm⟩
  have hb : Function.Bijective F := by
    refine ⟨fun a b h => i1 (φ.injective ?_), fun b => ?_⟩
    · rw [← hf, ← hf]; exact congrArg P' h
    · obtain ⟨a, ha⟩ := (r1 _).1 ((hΛ (φ.symm (P' b))).1 (by rw [φ.apply_symm_apply]; exact (r2 _).2 ⟨b, rfl⟩))
      exact ⟨a, i2 ((hf a).trans (by rw [ha, φ.apply_symm_apply]))⟩
  refine ⟨LinearEquiv.ofBijective F hb, fun a ha => ?_, fun a => (hf a).symm⟩
  have hM : (l.M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := l.three_le; omega)
  show ∃ e, F a = a + l.M • e
  refine Submodule.smul_induction_on ha (fun r hr b _ => ?_) ?_
  · obtain ⟨a₀, e₀, rfl⟩ := ht b
    have hm := Submodule.smul_mem_smul hr (Submodule.mem_top (R := 𝓞 E) (x := a₀))
    obtain ⟨e, he⟩ := (r2 _).1 (sub_mem_of_ex_eq u' ((heta _ _ (e1 _ hm)).trans (e2 _ hm).symm))
    have h1 : F (t (r • a₀)) = t (r • a₀) + l.M • e := i2 (by
      rw [map_add, map_nsmul, he, map_smul φ, ← hf, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hM,
        add_sub_cancel]
      rfl)
    obtain ⟨k, hk⟩ : l.M ∣ l.M' := Nat.dvd_lcm_left _ _
    refine ⟨e + k • (F (r • e₀) - r • e₀), ?_⟩
    rw [smul_add, ← map_smul t, smul_comm r l.M', map_add, h1, map_nsmul, hk, mul_smul, mul_smul, smul_add, smul_sub,
      smul_sub]
    abel
  · rintro a b ⟨e, he⟩ ⟨e', he'⟩
    exact ⟨e + e', by rw [map_add, he, he', smul_add]; abel⟩
end GlobalTheory.DetLine.FlatMul
