-- Prove2me | solution 1 for GlobalTheory.HtMahler.quotHeight_le_of_no_short
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T19:06:52.419813+00:00
-- url     : https://prove2.me/submissions/902e65a6-3b02-4f4f-907c-8204b381d49d

import Mathlib
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicVectorSizeSeenOrthogonalSummandLe
import Definitions.hex_a0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeAdelicVectorSizeProductMulUnitaryQuotientHeigh
import Definitions.hex_50.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicUnitaryEveryPointHasCuspScale
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointNearCuspScale
import Definitions.hex_ea.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_QuantitativeMahlerCriterionUnitaryGroup
import Definitions.hex_5b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryGroupTwoModelsRationalRealUnipotentDictio
import Definitions.hex_f6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightLeOfNoShortVector
import Theorems.hex_da.hex_f2.Thm_GlobalTheory_HtMahler_exists_vsize_le
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_d3.hex_d6.Thm_Formalism_IndefR_Eqv_brg_mem_GinfC
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_0a.hex_07.Thm_GlobalTheory_AdelicU_height_mul_le
import Theorems.hex_6b.hex_a3.Thm_GlobalTheory_AutFunCompare_isInfEmb_infEmb
import Theorems.hex_74.hex_4b.Thm_GlobalTheory_BridgeDict_bridge_dict
import Theorems.hex_68.hex_65.Thm_GlobalTheory_CuspDecay_quotHeight_le
import Theorems.hex_87.hex_75.Thm_GlobalTheory_CuspGeo_brgFin_apply
import Theorems.hex_3e.hex_6e.Thm_GlobalTheory_CuspGeo_brg_entry_bounds
import Theorems.hex_46.hex_ae.Thm_GlobalTheory_CuspGeo_continuous_brgFin
import Theorems.hex_06.hex_c5.Thm_GlobalTheory_CuspGeo_nearInst
import Theorems.hex_7e.hex_35.Thm_GlobalTheory_Grow_exists_height_le_of_isCompact
import Theorems.hex_ae.hex_c2.Thm_GlobalTheory_Grow_normInf_height_comparison
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_39.hex_d5.Thm_GlobalTheory_SeenSize_exists_seen_mul
import Theorems.hex_a6.hex_f3.Thm_GlobalTheory_SmoothForms_HeightCoset_height_mul_le
import Theorems.hex_61.hex_23.Thm_GlobalTheory_htMin_of_reduced
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HtMahler
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.HtOrth Formalism.MainNotions.S Formalism.IndefR.Eqv GlobalTheory.CuspGeo
open scoped NNReal TensorProduct
variable {D : D7}
namespace GlobalTheory.HtMahler
theorem _root_.solution : ∀ (D : D7) (V : HSp D), ∃ (C : ℝ) (b : ℕ), ∀ (g : GA D V) (t : ℝ), 0 < t → t ≤ 1 →
    (∀ ξ : Fin V.rank → D.host.E, ξ ≠ 0 → t ≤ GlobalTheory.HtOrth.vsize (GlobalTheory.HtOrth.seen V g ξ)) →
      GlobalTheory.Grow.quotHeight V g * t ^ b ≤ C := by
  intro D V
  classical
  obtain ⟨θ, hθ⟩ : ∃ θ : D.what₂.Tau → (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ),
      IsInfFam θ :=
    ⟨fun ρ => GlobalTheory.AutFunCompare.infEmb D.sp.cm (tauE D ρ),
      fun ρ => GlobalTheory.AutFunCompare.isInfEmb_infEmb D.sp.cm (tauE D ρ)⟩
  let fr := UI.framesV D V
  obtain ⟨hGQ, h2, -⟩ := GlobalTheory.BridgeDict.bridge_dict D θ hθ V fr
  obtain ⟨S, hS0, hS⟩ := GlobalTheory.CuspGeo.brg_entry_bounds fr h2
  obtain ⟨-, Ch, d, hCh⟩ := GlobalTheory.Grow.normInf_height_comparison D V θ hθ
  obtain ⟨b0, C0, δ0, K, hδ0, hK, hred⟩ :=
    GlobalTheory.CuspGeo.nearInst (UI.instV fr) ⊤ isOpen_univ
  obtain ⟨b1, C1, K1, hK1, hmin⟩ := GlobalTheory.htMin_of_reduced (UI.instV fr)
  obtain ⟨B, hB⟩ := GlobalTheory.Grow.exists_height_le_of_isCompact V
    (hK.image (GlobalTheory.CuspGeo.continuous_brgFin fr))
  obtain ⟨B2, hB2⟩ := GlobalTheory.Grow.exists_height_le_of_isCompact V
    (((hK1.prod hK).image continuous_mul).image (GlobalTheory.CuspGeo.continuous_brgFin fr))
  obtain ⟨A, hA1, hA⟩ := exists_vsize_le V fr B
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hA1
  refine ⟨max Ch 0 * ((1 + S * max C1 1) * A ^ b1) ^ d * max B2 1, b1 * d, ?_⟩
  intro g t ht0 ht1 hno
  obtain ⟨δ, -, -, ⟨γ1, hγ1, hk, -⟩, -⟩ := hred ((UI.brg fr).symm g)
  have hγ1Q : UI.brg fr γ1 ∈ GQ V := (hGQ γ1).mpr hγ1
  have hbx : UI.brg fr (γ1 * (UI.brg fr).symm g) = UI.brg fr γ1 * g := by
    rw [map_mul, ContinuousMulEquiv.apply_symm_apply]
  have hprod : UI.brg fr ((γ1 * (UI.brg fr).symm g).1, 1) * UI.brg fr (1, (γ1 * (UI.brg fr).symm g).2) =
      UI.brg fr γ1 * g := by
    rw [← map_mul, ← hbx]
    exact congrArg (UI.brg fr) (Prod.ext (mul_one _) (one_mul _))
  have hbk : GlobalTheory.Grow.height V (UI.brg fr (1, (γ1 * (UI.brg fr).symm g).2)) ≤ B :=
    hB _ ⟨_, hk, GlobalTheory.CuspGeo.brgFin_apply fr _⟩
  have htA0 : 0 < t / A := div_pos ht0 hA0
  have htA1 : t / A ≤ 1 := div_le_one_of_le₀ (ht1.trans hA1) hA0.le
  have hns : GlobalTheory.CuspGeo.NoShort (UI.instV fr) (γ1 * (UI.brg fr).symm g).1 (t / A) := by
    intro u hu hu0
    by_contra hlt
    push Not at hlt
    have hle1 : ‖vec (UI.instV fr) (γ1 * (UI.brg fr).symm g).1 u‖ ≤ 1 := hlt.le.trans htA1
    have h1 := hA (γ1 * (UI.brg fr).symm g).1 (UI.brg fr (1, (γ1 * (UI.brg fr).symm g).2)) hbk u hu hu0 hle1
    rw [hprod] at h1
    obtain ⟨η, hη0, hη⟩ := GlobalTheory.SeenSize.exists_seen_mul (inv_mem hγ1Q) (UI.brg fr γ1 * g) hu0
    rw [inv_mul_cancel_left] at hη
    have h3 := hno η hη0
    rw [hη] at h3
    have h4 : A * ‖vec (UI.instV fr) (γ1 * (UI.brg fr).symm g).1 u‖ < t := by
      calc A * ‖vec (UI.instV fr) (γ1 * (UI.brg fr).symm g).1 u‖ < A * (t / A) :=
            mul_lt_mul_of_pos_left hlt hA0
        _ = t := by field_simp
    linarith
  obtain ⟨γ2, hγ2, hk2, hent⟩ := hmin (γ1 * (UI.brg fr).symm g).1 (t / A) htA0 htA1 hns
  have hγ2Q : UI.brg fr γ2 ∈ GQ V := (hGQ γ2).mpr hγ2
  have hT0 : 0 < (t / A) ^ b1 := pow_pos htA0 _
  have hc1 : (1 : ℝ) ≤ max C1 1 := le_max_right _ _
  have hentc : ∀ v i j, ‖uMat ((γ2.1 * (γ1 * (UI.brg fr).symm g).1) v) i j‖ ≤ max C1 1 / (t / A) ^ b1 :=
    fun v i j => by
      rw [le_div_iff₀ hT0]
      exact (hent v i j).trans (le_max_left _ _)
  have hc0 : 0 ≤ max C1 1 / (t / A) ^ b1 := div_nonneg (zero_le_one.trans hc1) hT0.le
  have hnI := (hS (γ2.1 * (γ1 * (UI.brg fr).symm g).1) (max C1 1 / (t / A) ^ b1)).1 hentc
  have hmemI : UI.brg fr (γ2.1 * (γ1 * (UI.brg fr).symm g).1, 1) ∈ GinfC V :=
    (Formalism.IndefR.Eqv.brg_mem_GinfC fr _).mpr rfl
  have hN0 : 0 ≤ Formalism.L2.Theta.normInf θ V (UI.brg fr (γ2.1 * (γ1 * (UI.brg fr).symm g).1, 1)) := by
    unfold Formalism.L2.Theta.normInf
    positivity
  have hCh0 : (0 : ℝ) ≤ max Ch 0 := le_max_right _ _
  have hH1 : GlobalTheory.Grow.height V (UI.brg fr (γ2.1 * (γ1 * (UI.brg fr).symm g).1, 1)) ≤
      max Ch 0 * (1 + S * (max C1 1 / (t / A) ^ b1)) ^ d := by
    calc _ ≤ Ch * (1 + Formalism.L2.Theta.normInf θ V (UI.brg fr (γ2.1 * (γ1 * (UI.brg fr).symm g).1, 1))) ^ d :=
          hCh _ hmemI
      _ ≤ max Ch 0 * (1 + Formalism.L2.Theta.normInf θ V (UI.brg fr (γ2.1 * (γ1 * (UI.brg fr).symm g).1, 1))) ^ d :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) _)
      _ ≤ max Ch 0 * (1 + S * (max C1 1 / (t / A) ^ b1)) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) d) hCh0
  have hbk2 : GlobalTheory.Grow.height V (UI.brg fr (1, γ2.2 * (γ1 * (UI.brg fr).symm g).2)) ≤ max B2 1 :=
    (hB2 _ ⟨_, ⟨(γ2.2, (γ1 * (UI.brg fr).symm g).2), ⟨hk2, hk⟩, rfl⟩, GlobalTheory.CuspGeo.brgFin_apply fr _⟩).trans
      (le_max_left _ _)
  have hsplit : UI.brg fr γ2 * UI.brg fr γ1 * g =
      UI.brg fr (γ2.1 * (γ1 * (UI.brg fr).symm g).1, 1) * UI.brg fr (1, γ2.2 * (γ1 * (UI.brg fr).symm g).2) := by
    rw [mul_assoc, ← hbx, ← map_mul, ← map_mul]
    exact congrArg (UI.brg fr) (Prod.ext (mul_one _).symm (one_mul _).symm)
  have hq : GlobalTheory.Grow.quotHeight V g ≤ max Ch 0 * (1 + S * (max C1 1 / (t / A) ^ b1)) ^ d * max B2 1 := by
    calc GlobalTheory.Grow.quotHeight V g ≤ GlobalTheory.Grow.height V (UI.brg fr γ2 * UI.brg fr γ1 * g) :=
          GlobalTheory.Grow.quotHeight_le V g (mul_mem hγ2Q hγ1Q)
      _ = GlobalTheory.Grow.height V (UI.brg fr (γ2.1 * (γ1 * (UI.brg fr).symm g).1, 1) *
            UI.brg fr (1, γ2.2 * (γ1 * (UI.brg fr).symm g).2)) := by rw [hsplit]
      _ ≤ GlobalTheory.Grow.height V (UI.brg fr (γ2.1 * (γ1 * (UI.brg fr).symm g).1, 1)) *
            GlobalTheory.Grow.height V (UI.brg fr (1, γ2.2 * (γ1 * (UI.brg fr).symm g).2)) := GlobalTheory.Grow.height_mul_le V _ _
      _ ≤ (max Ch 0 * (1 + S * (max C1 1 / (t / A) ^ b1)) ^ d) * max B2 1 :=
          mul_le_mul hH1 hbk2 (GlobalTheory.Grow.height_pos V _).le (mul_nonneg hCh0 (pow_nonneg (by positivity) _))
  have htb : 0 < t ^ b1 := pow_pos ht0 _
  have htb1 : t ^ b1 ≤ 1 := pow_le_one₀ ht0.le ht1
  have hAb : 1 ≤ A ^ b1 := one_le_pow₀ hA1
  have hcT : max C1 1 / (t / A) ^ b1 * t ^ b1 = max C1 1 * A ^ b1 := by
    rw [div_pow]
    field_simp
  have hkey : (1 + S * (max C1 1 / (t / A) ^ b1)) * t ^ b1 ≤ (1 + S * max C1 1) * A ^ b1 := by
    have e : (1 + S * (max C1 1 / (t / A) ^ b1)) * t ^ b1 = t ^ b1 + S * (max C1 1 * A ^ b1) := by
      rw [← hcT]; ring
    rw [e]
    nlinarith
  calc GlobalTheory.Grow.quotHeight V g * t ^ (b1 * d)
      ≤ (max Ch 0 * (1 + S * (max C1 1 / (t / A) ^ b1)) ^ d * max B2 1) * (t ^ b1) ^ d := by
        rw [pow_mul]
        exact mul_le_mul_of_nonneg_right hq (pow_nonneg htb.le _)
    _ = max Ch 0 * max B2 1 * ((1 + S * (max C1 1 / (t / A) ^ b1)) * t ^ b1) ^ d := by rw [mul_pow]; ring
    _ ≤ max Ch 0 * max B2 1 * ((1 + S * max C1 1) * A ^ b1) ^ d := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCh0 (by positivity))
        exact pow_le_pow_left₀ (by positivity) hkey d
    _ = max Ch 0 * ((1 + S * max C1 1) * A ^ b1) ^ d * max B2 1 := by ring
end GlobalTheory.HtMahler
