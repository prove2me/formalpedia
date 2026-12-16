-- Prove2me | solution 1 for GlobalTheory.SlopeDesc.rdU_mem_holSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:01:05.163764+00:00
-- url     : https://prove2.me/submissions/30b45427-5be1-49dd-92c6-9573faa972e2

import Mathlib
import Definitions.hex_ce.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_La1sqEqOfUnXEq
import Definitions.hex_41.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSecReadingDecreasingIntegerExponents
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_d6.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPnormEq
import Theorems.hex_eb.hex_af.Thm_GlobalTheory_SlopeDesc_exists_pnorm_eq
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_87.hex_ed.Thm_Formalism_L2_PjFree_holCusp_mem_holSub
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_87.hex_68.Thm_Formalism_L2_Pj_holCusp_mem_holSub
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_37.hex_e3.Thm_GlobalTheory_CuspUnif_mem_SS_of_decay
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_86.hex_9d.Thm_GlobalTheory_SS_Slope_exists_min
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_4c.hex_90.Thm_GlobalTheory_SS_WeakNeronEx_exists_min
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d5.hex_7a.Thm_GlobalTheory_ZH_Weights_exists_min
import Theorems.hex_73.hex_0a.Thm_P2M_Formalism_L2_Pj_abelian__holSub_SS_208100f4f966
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0c.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_la1_pos_of_mem_dom
import Theorems.hex_ae.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_cuspidalDecay_holds
import Theorems.hex_4a.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_FD_siegelSpaceAlgebra_holds
import Theorems.hex_ca.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_FD_spectralGap_holds
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.SlopeDesc
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM Formalism.L2.Pj
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT GlobalTheory.OrthoMetric GlobalTheory.SupFull GlobalTheory.CuspUnif GlobalTheory.AllWt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
namespace GlobalTheory.SlopeDesc
theorem _root_.solution {U U' : Unf Xo c σ r} (hσ : GoodEmb c σ) (hU : IsUnf U) (hU' : IsUnf U')
    (hpq : 1 ≤ Dw.p + Dw.q) {xr : ℝ} (hξ : ∀ k (τ : E →+* ℂ), ‖τ (U.X k).ξ0‖ = xr)
    (hξ' : ∀ k (τ : E →+* ℂ), ‖τ (U'.X k).ξ0‖ = xr) {e : Ix Dw → ℤ} {f : Rul Xo c} (hf : f ∈ GlobalTheory.AllWt.secZ Xo c e)
    {la : ∀ k, FD.Wt (U.X k).Ψ r} {la' : ∀ k, FD.Wt (U'.X k).Ψ r}
    (hs' : ∀ k', (U'.X k').IsSec (la' k') (rdU U' f k'))
    (h : rdU U f ∈ holSub U.X la) : rdU U' f ∈ holSub U'.X la' := by
  have hr : 0 < r := by have := hU.1; omega
  have hS := Formalism.L2.Pj.abelian₂.holSub_SS FD.siegelSpaceAlgebra_holds _ _ h
  choose B hB using fun k => (hS k).1.2
  choose c₀ hc₀ hgt using fun k => FD.spectralGap_holds r _ _ _ (hS k)
  choose C hC using fun k => FD.cuspidalDecay_holds r _ _ _ _ (hc₀ k).le (hgt k)
  obtain ⟨c₁, hc₁, hle⟩ : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ k, c₁ ≤ c₀ k := by
    cases isEmpty_or_nonempty U.Comp with
    | inl _ => exact ⟨1, one_pos, fun k => isEmptyElim k⟩
    | inr _ =>
      obtain ⟨k, hk⟩ := Finite.exists_min c₀
      exact ⟨c₀ k, hc₀ k, hk⟩
  refine holCusp_mem_holSub _ _ fun k' => ?_
  have hE := exists_pnorm_eq hσ hU hU' hpq hξ hξ' hf la k' (hs' k')
  refine mem_SS_of_decay _ hr _ _ ⟨hs' k', ∑ k, |B k|, fun x₁ hx₁ => ?_⟩ (C := ∑ k, |C k|) (c := 2 * Real.pi * c₁)
    (by positivity) fun x₁ hx₁ => ?_
  · obtain ⟨k, x, -, h2⟩ := hE x₁ hx₁
    rw [h2]
    exact ((hB k x.1 x.2).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun k => |B k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k))
  obtain ⟨k, x, h1, h2⟩ := hE x₁ hx₁
  have hl : 0 < (U.X k).firstMinimumSq x.1 := Real.sqrt_pos.1 (AR.Inst.la1_pos_of_mem_dom _ hr x.2)
  have h3 : Real.exp (-2 * Real.pi * c₀ k / (U.X k).firstMinimumSq x.1) ≤ Real.exp (-(2 * Real.pi * c₁) / (U.X k).firstMinimumSq x.1) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by nlinarith [hle k, Real.pi_pos]) hl.le)
  rw [h2, ← h1]
  calc _ ≤ |C k| * Real.exp (-(2 * Real.pi * c₁) / (U.X k).firstMinimumSq x.1) :=
        (hC k x.1 x.2).trans (mul_le_mul (le_abs_self _) h3 (Real.exp_pos _).le (abs_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun k => |C k|)
          (fun k _ => by positivity) (Finset.mem_univ k)) (Real.exp_pos _).le
end GlobalTheory.SlopeDesc
