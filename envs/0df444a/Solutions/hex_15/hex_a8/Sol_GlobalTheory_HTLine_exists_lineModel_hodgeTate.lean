-- Prove2me | solution 1 for GlobalTheory.HTLine.exists_lineModel_hodgeTate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T06:38:53.327316+00:00
-- url     : https://prove2.me/submissions/f69b841b-6e7c-4ef7-81af-bb339f9a3c3c

import Mathlib
import Definitions.hex_40.hex_b3.Def_Development_AbelianVarietyTheory_Statements_HeightBoundStatement_HTBoundSt
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_c2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMapStatement
import Definitions.hex_b4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelExistsStatement
import Definitions.hex_87.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDeRhamFlagStatement
import Definitions.hex_40.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LineModelTrueOfFalseStatement
import Definitions.hex_15.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelWithRatioStatement
import Definitions.hex_23.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasRatioOfHasDRGaloisStatement
import Definitions.hex_86.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemLevelGrowth
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_44.hex_24.Thm_GlobalTheory_CoverGlue_mem_range
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_a2.hex_2c.Thm_GlobalTheory_T_exists_de_rham_flag
import Theorems.hex_d5.hex_1e.Thm_GlobalTheory_T_exists_model_with_ratio
import Theorems.hex_ee.hex_81.Thm_GlobalTheory_T_hasRatio_of_hasDR_galois
import Theorems.hex_79.hex_ba.Thm_GlobalTheory_T_lineModel_true_of_false
import Theorems.hex_9b.hex_27.Thm_GlobalTheory_T_local_system_model_exists
import Theorems.hex_df.hex_f5.Thm_GlobalTheory_T_local_system_model_map
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.HTLine
namespace GlobalTheory.HTLine
theorem _root_.solution : HTBoundSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsGalois ℚ E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p), p.Prime → (p : ℂ) ∈ W.nonunits → (N2 Y ∧ ∀ i, (Y i).SplitFibres ∧ (Y i).N3 ∧ (Y i).N4) → ∀ (i : Idx H p) (n : ℕ), i₀.l.Dvd i.l → i₀.c.F ≤ i.c.F → p ^ n ∣ i.l.A → 1 + 1 / ((p : ℝ) - 1) < n → ∀ st x, letterOf Dw st = some x → ∃ Z : Mdl Y i₀, Z.i = i ∧ (Z.ty = fun τ => Finset.range (Dw.mult τ + 1)) ∧ Nonempty (LineModel Z true st x) := by
  intro hB E _ _ _ hG H Dw Xo p W Y i₀ hp hW hY i n hd hF hpn hn st x hx
  obtain ⟨Z₀, rfl, hty, hL⟩ := GlobalTheory.T.local_system_model_exists E H Dw Xo p W Y i₀ hp hW hY i hd hF st x hx
  obtain ⟨Z₁, h₁, hDR, ⟨f₁, hf₁⟩, -⟩ := GlobalTheory.T.exists_de_rham_flag E H Dw Xo p W hp hW Y i₀ Z₀ (fun σ => by rw [hty])
  have hn1 : 1 ≤ n := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h3 : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    have h4 : (1 : ℝ) < n := by linarith
    exact_mod_cast h4.le
  have full₀ : ∀ τ k, k ≤ Dw.mult τ → k ∈ Z₀.ty τ := fun τ k hk => by
    rw [hty]; exact Finset.mem_range.2 (Nat.lt_succ_of_le hk)
  have full₁ : ∀ τ k, k ≤ Dw.mult τ → k ∈ Z₁.ty τ := fun τ k hk => by
    rw [hDR.1]; exact Finset.mem_range.2 (Nat.lt_succ_of_le hk)
  have hR := GlobalTheory.T.hasRatio_of_hasDR_galois hB E H Dw Xo p W Y i₀ hp hW hG Z₁ hDR (h₁ ▸ (dvd_pow_self p (by omega)).trans hpn) st x hx
  obtain ⟨Z₂, f₂, h₂, hty₂, hf₂, hP⟩ := GlobalTheory.T.exists_model_with_ratio hB E H Dw Xo p W Y i₀ hp hW hY.1 Z₁ st x hx full₁ hR
  have hL₁ := GlobalTheory.T.local_system_model_map hB E H Dw Xo p W Y i₀ hp hW hY Z₀ Z₁ f₁ hf₁ full₀ false st x hx hL
  have hL₂ := GlobalTheory.T.local_system_model_map hB E H Dw Xo p W Y i₀ hp hW hY Z₁ Z₂ f₂ hf₂ full₁ false st x hx hL₁
  exact ⟨Z₂, h₂.trans h₁, hty₂.trans (funext hDR.1), GlobalTheory.T.lineModel_true_of_false E H Dw Xo p W Y i₀ hp hW Z₂ st x hP hL₂⟩
end GlobalTheory.HTLine
