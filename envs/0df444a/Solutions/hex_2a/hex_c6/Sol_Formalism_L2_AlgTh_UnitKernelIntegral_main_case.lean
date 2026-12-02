-- Prove2me | solution 1 for Formalism.L2.AlgTh.UnitKernelIntegral.main_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T14:47:50.743158+00:00
-- url     : https://prove2.me/submissions/2130d6e2-51b0-4ee3-912b-2b67a6251107

import Definitions.hex_a8.hex_0c.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementB
import Definitions.hex_06.hex_7d.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NeZeroOfNorm
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_8c.hex_94.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversalLaw
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_8e.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_FacShapeZero
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_10.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_IsogenyFormulaInstance
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_90.hex_24.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_UnitKer
import Theorems.hex_14.hex_43.Thm_Formalism_L2_AlgTh_UnitKernelIntegral_prod_int
import Theorems.hex_93.hex_a6.Thm_Formalism_L2_AlgTh_UnitKernelIntegral_gauss_roots
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_0e.hex_7c.Thm_Formalism_L2_Th1_A_shortInv
import Theorems.hex_e4.hex_39.Thm_Formalism_L2_Th1_C_Pts_constantCoeff_mulBy
import Theorems.hex_78.hex_d3.Thm_Formalism_L2_Th1_C_curveFrame
import Theorems.hex_a1.hex_e6.Thm_Formalism_L2_Th1_C_inv_mem_unitBall
import Theorems.hex_31.hex_1c.Thm_Formalism_L2_Th1_C_isogenyIffBar
import Theorems.hex_87.hex_cf.Thm_Formalism_L2_Th1_C_isogenyU
import Theorems.hex_f8.hex_71.Thm_Formalism_L2_Th1_C_phOIsPh
import Theorems.hex_b1.hex_da.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_isEndoZ_map
import Theorems.hex_71.hex_02.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_mul_bar
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
import Theorems.hex_11.hex_fc.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_lt
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one
import Theorems.hex_07.hex_54.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_one_of_close
import Theorems.hex_7e.hex_f3.Thm_Formalism_L2_Th1_E_AnaSys_px_ptOf
import Theorems.hex_da.hex_14.Thm_Formalism_L2_Th1_E_AnaSys_wpBridge
import Theorems.hex_24.hex_ff.Thm_Formalism_L2_Th1_E_ScaledModelNorms_px_ptOf
import Theorems.hex_ab.hex_d4.Thm_Formalism_L2_Th1_E_ScaledModelNorms_py_ptOf
import Theorems.hex_a1.hex_dc.Thm_Formalism_L2_Th1_E_wpBridge
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_cc.hex_ef.Thm_Formalism_L2_Th1_F_endoZInstance
import Theorems.hex_2f.hex_94.Thm_Formalism_L2_Th1_F_hasCMByIsogeny
import Theorems.hex_26.hex_5b.Thm_Formalism_L2_Th1_F_hasCMByStable
import Theorems.hex_a4.hex_bb.Thm_Formalism_L2_Th1_G_WeierstrassCurveSeries_inv_mem_unitBall
import Theorems.hex_3f.hex_64.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_coeffIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.AlgTh.UnitKernelIntegral
open PowerSeries
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.E (IntCurve curveL ptOf px py GaussOne IntS)
open Formalism.L2.Th1.A (logSer expSer wpReg xS)
open Formalism.L2.Th1.C (IntPS IntMv LG Cong mvExp mulBy EndInt PhNormAt IsEndoZ)
open Formalism.L2.Th1.D (normInt)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_lt normZ_one normZ_le norm_one_of_close)
open Formalism.L2.Th1.Top.CalcPAux
open Formalism.G (unitBall)
namespace Formalism.L2.AlgTh.UnitKernelIntegral
theorem _root_.solution {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) {dK : ℕ} (L : PeriodPair) (hmod : dK % 4 = 3)
    (hcm : HasCMBy dK L) (hW : IntCurve (curveL p L ι)) (m n : ℤ)
    (hα1 : ‖ι ((m : ℂ) + (n : ℂ) * omegaK dK)‖ = 1)
    (hEI : EndInt (unitBall ℂ_[p]) (logSer (curveL p L ι)) (expSer (curveL p L ι))
        (ι ((m : ℂ) + (n : ℂ) * omegaK dK)) ∧
      PhNormAt (unitBall ℂ_[p]) (logSer (curveL p L ι)) (expSer (curveL p L ι))
        (Formalism.L2.Th1.Top.phC p L ι) (ι ((m : ℂ) + (n : ℂ) * omegaK dK))
        (ι ((m : ℂ) + (n : ℂ) * (1 - omegaK dK))))
    (t : ℂ) (hαt : ((m : ℂ) + (n : ℂ) * omegaK dK) * t ∈ L.lattice) (ht : t ∉ L.lattice) :
    ‖px (curveL p L ι) (ptOf p L ι t)‖ ≤ 1 ∧ ‖py (curveL p L ι) (ptOf p L ι t)‖ ≤ 1 := by
  have hα0p : ι ((m : ℂ) + (n : ℂ) * omegaK dK) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hα1
    exact zero_ne_one hα1
  have hα0 : (m : ℂ) + (n : ℂ) * omegaK dK ≠ 0 := by
    intro h
    rw [h, map_zero] at hα0p
    exact hα0p rfl
  have hmn : (m, n) ≠ (0, 0) := by
    intro h
    rw [Prod.mk.injEq] at h
    apply hα0
    rw [h.1, h.2]
    simp
  have hd : 0 < dK := by omega
  obtain ⟨S, hS, hcard, hIso, -⟩ := Formalism.L2.Th1.F.hasCMByIsogeny dK L hcm m n hmn hd
  obtain ⟨hst, -⟩ := Formalism.L2.Th1.F.hasCMByStable dK L hcm m n
  have hprod : ((m : ℂ) + (n : ℂ) * omegaK dK) * ((m : ℂ) + (n : ℂ) * (1 - omegaK dK)) =
      (S.card : ℂ) + 1 := by
    rw [Formalism.L2.Th1.D.CurveNormEndomorphisms.mul_bar]
    have := congrArg (fun x : ℝ => (x : ℂ)) hcard
    push_cast at this
    rw [this]
  have hcardS : ((m : ℂ) + (n : ℂ) * omegaK dK) * ((m : ℂ) + (n : ℂ) * (1 - omegaK dK)) =
      (Fintype.card S : ℂ) + 1 := by
    rw [Fintype.card_coe]
    exact hprod
  obtain ⟨neg, -, hE⟩ := Formalism.L2.Th1.F.endoZInstance L _ S hα0 hst hS
  have hE0 : IsEndoZ (Formalism.L2.Th1.F.pSeries L) neg (fun P : S => L.weierstrassP (P : ℂ) + 0)
      (fun P : S => Formalism.L2.Th1.F.taylor0 (fun z => L.weierstrassP (z + (P : ℂ))))
      ((m : ℂ) + (n : ℂ) * omegaK dK) := by
    simpa using hE
  have hs2C := (Formalism.L2.Th1.C.isogenyIffBar ℂ (Formalism.L2.Th1.F.pSeries L) (Formalism.L2.Th1.F.s2 L) S neg
    (fun P : S => L.weierstrassP (P : ℂ)) 0 _ _ _ hα0 hcardS hE0).1 (by simpa using hIso)
  have hb2 : (curveL p L ι).b₂ = 0 := (Formalism.L2.Th1.A.shortInv ℂ_[p] _ _).1
  have hΔ : (curveL p L ι).Δ ≠ 0 := by
    intro h
    have := hW.2.2.2.2.2
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hEp := Formalism.L2.Th1.D.CurveNormEndomorphisms.isEndoZ_map (ι : ℂ →+* ℂ_[p]) hE
  rw [← Formalism.L2.Th1.E.wpBridge p L ι] at hEp
  have hEp' : IsEndoZ (wpReg (curveL p L ι)) neg
      (fun P : S => ι (L.weierstrassP (P : ℂ)) + (curveL p L ι).b₂ / 12)
      (fun P : S => PowerSeries.map (ι : ℂ →+* ℂ_[p])
        (Formalism.L2.Th1.F.taylor0 (fun z => L.weierstrassP (z + (P : ℂ)))))
      (ι ((m : ℂ) + (n : ℂ) * omegaK dK)) := by
    rw [hb2]
    simpa using hEp
  have hNp : ι ((m : ℂ) + (n : ℂ) * omegaK dK) * ι ((m : ℂ) + (n : ℂ) * (1 - omegaK dK)) =
      (Fintype.card S : ℂ_[p]) + 1 := by
    rw [← map_mul, hcardS]
    simp
  have hs2p : ι ((m : ℂ) + (n : ℂ) * omegaK dK) *
      (ι ((m : ℂ) + (n : ℂ) * omegaK dK) - ι ((m : ℂ) + (n : ℂ) * (1 - omegaK dK))) *
      ι (Formalism.L2.Th1.F.s2 L) = ∑ P : S, (ι (L.weierstrassP (P : ℂ)) + (curveL p L ι).b₂ / 12) := by
    rw [hb2]
    have := congrArg ι hs2C
    simpa [map_mul, map_sub, map_sum] using this
  have hIsoP := (Formalism.L2.Th1.C.isogenyIffBar ℂ_[p] (wpReg (curveL p L ι)) (ι (Formalism.L2.Th1.F.s2 L)) S neg
    (fun P : S => ι (L.weierstrassP (P : ℂ))) ((curveL p L ι).b₂ / 12) _ _ _ hα0p hNp hEp').2 hs2p
  obtain ⟨hLP, hXW, hA, -, -⟩ := Formalism.L2.Th1.C.curveFrame ℂ_[p] (unitBall ℂ_[p]) (curveL p L ι)
    (Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas.coeffIn hW)
  have hPh := (Formalism.L2.Th1.C.phOIsPh ℂ_[p] (wpReg (curveL p L ι)) (logSer (curveL p L ι))
    (ι (Formalism.L2.Th1.F.s2 L)) hLP.1 hLP.2.1).2
  have hU := Formalism.L2.Th1.C.isogenyU ℂ_[p] (wpReg (curveL p L ι)) (ι (Formalism.L2.Th1.F.s2 L))
    (logSer (curveL p L ι)) (expSer (curveL p L ι)) _ (xS (curveL p L ι)) ((curveL p L ι).b₂ / 12) S
    (fun P : S => ι (L.weierstrassP (P : ℂ))) _ hLP hPh hXW hIsoP
  have hali : (ι ((m : ℂ) + (n : ℂ) * omegaK dK))⁻¹ ∈ unitBall ℂ_[p] :=
    Formalism.L2.Th1.C.inv_mem_unitBall hα1
  have hPi := prod_int (unitBall ℂ_[p]) (mulBy (logSer (curveL p L ι)) (expSer (curveL p L ι))
      (ι ((m : ℂ) + (n : ℂ) * omegaK dK))) (Formalism.L2.Th1.Top.phC p L ι) (xS (curveL p L ι))
    (fun P : S => ι (L.weierstrassP (P : ℂ))) _ ((Fintype.card S : ℂ_[p]) + 1) hα0p hali
    (Formalism.L2.Th1.C.Pts.constantCoeff_mulBy hLP _) hEI.1 hPh.1 (by rw [← hNp]; exact hEI.2) hU
  have hxP := gauss_roots (xS (curveL p L ι)) hA.1 (fun n => hA.2 n)
    (fun P : S => ι (L.weierstrassP (P : ℂ))) (fun n => hPi n)
  obtain ⟨P, hP, htP⟩ := hS.2.2 t hαt ht
  have hwp : L.weierstrassP t = L.weierstrassP P := by
    have e : t = P + ((⟨t - P, htP⟩ : L.lattice) : ℂ) := by simp
    rw [e, L.weierstrassP_add_coe]
  have hx : ‖ι (L.weierstrassP t)‖ ≤ 1 := by
    rw [hwp]
    exact hxP ⟨P, hP⟩
  rw [Formalism.L2.Th1.E.ScaledModelNorms.px_ptOf p L ι hΔ t ht, Formalism.L2.Th1.E.ScaledModelNorms.py_ptOf p L ι hΔ t ht]
  refine ⟨hx, ?_⟩
  have heq := (Formalism.L2.Th1.E.ScaledModelNorms.nonsing p L ι hΔ t ht).1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  have h1 : (curveL p L ι).a₁ = 0 := rfl
  have h2 : (curveL p L ι).a₂ = 0 := rfl
  have h3 : (curveL p L ι).a₃ = 0 := rfl
  rw [h1, h2, h3] at heq
  have hy2 : (ι (L.derivWeierstrassP t) / 2) ^ 2 = ι (L.weierstrassP t) ^ 3 +
      (curveL p L ι).a₄ * ι (L.weierstrassP t) + (curveL p L ι).a₆ := by
    linear_combination heq
  have hn : ‖(ι (L.derivWeierstrassP t) / 2) ^ 2‖ ≤ 1 := by
    rw [hy2]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) hW.2.2.2.2.1)
    · rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hx
    · rw [norm_mul]
      exact mul_le_one₀ hW.2.2.2.1 (norm_nonneg _) hx
  rw [norm_pow] at hn
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hn
end Formalism.L2.AlgTh.UnitKernelIntegral
