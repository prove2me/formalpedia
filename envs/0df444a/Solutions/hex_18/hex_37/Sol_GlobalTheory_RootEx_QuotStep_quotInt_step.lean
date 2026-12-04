-- Prove2me | solution 1 for GlobalTheory.RootEx.QuotStep.quotInt_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:08:07.464033+00:00
-- url     : https://prove2.me/submissions/657816ba-05e4-4ca3-b4ac-b2390846a148

import Mathlib
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_ac.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingTriangular
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilFormulaRootExchangeParabolicIntersection
import Theorems.hex_02.hex_c2.Thm_GlobalTheory_RootEx_QuotStep_exists_average
import Theorems.hex_92.hex_9c.Thm_GlobalTheory_RootEx_QuotStep_chart_zero
import Theorems.hex_61.hex_d9.Thm_GlobalTheory_RootEx_QuotStep_continuous_chart
import Theorems.hex_9e.hex_28.Thm_GlobalTheory_RootEx_QuotStep_integral_chart_mul_right
import Theorems.hex_a6.hex_d3.Thm_GlobalTheory_RootEx_QuotStep_mem_inf_iff
import Theorems.hex_ca.hex_d2.Thm_GlobalTheory_RootEx_QuotStep_chartB_mem
import Theorems.hex_24.hex_1c.Thm_GlobalTheory_RootEx_QuotStep_exists_of_mem_inf
import Theorems.hex_2f.hex_42.Thm_GlobalTheory_RootEx_QuotStep_continuous_embX
import Theorems.hex_63.hex_7a.Thm_GlobalTheory_RootEx_QuotStep_proper_chart
import Theorems.hex_e9.hex_1f.Thm_GlobalTheory_RootEx_QuotStep_isSplit_col
import Theorems.hex_f4.hex_e7.Thm_GlobalTheory_RootEx_QuotStep_isSplit_row
import Theorems.hex_f2.hex_55.Thm_GlobalTheory_RootEx_QuotStep_average_step
import Theorems.hex_73.hex_3b.Thm_GlobalTheory_RootEx_QuotStep_integral_conj
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5d.hex_af.Thm_GlobalTheory_RootEx_Radical_Uni_mul
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_8c.hex_05.Thm_GlobalTheory_SplitWeil_Model_nabs_mul
import Theorems.hex_93.hex_9b.Thm_GlobalTheory_SplitWeil_isLocallyConstant_nabs
import Theorems.hex_19.hex_f1.Thm_GlobalTheory_SplitWeil_nabs_mul
import Theorems.hex_87.hex_0e.Thm_GlobalTheory_SplitWeil_secondCountable
import Theorems.hex_ae.hex_b8.Thm_GlobalTheory_SplitWeil_t2Space
import Theorems.hex_60.hex_be.Thm_P2M_GlobalTheory_SplitWeil_nabs_pos__162ed63212bf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.QuotStep
namespace GlobalTheory.RootEx.QuotStep
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (n : Type) [Fintype n] [DecidableEq n] (c p : ℕ) (_ : 1 ≤ p) (_ : p < c) (ν : Measure k) [ν.IsAddHaarMeasure] (μX : Measure (GL n k)) [μX.IsHaarMeasure] (μG : Measure (GL (n ⊕ Fin c) k)) [μG.IsHaarMeasure] (f : GL (n ⊕ Fin c) k → ℂ) (_ : IsLocallyConstant f) (_ : ∃ Ω, IsCompact Ω ∧ ∀ h, f h ≠ 0 → ∃ r ∈ R k n c p ⊓ R k n c (p + 1), ∃ w ∈ Ω, h = r * w) (_ : ∀ (x : GL n k), ∀ u ∈ N k n c p ⊓ N k n c (p + 1), ∀ h, f (embX c x * u * h) = ((nabs k (Matrix.GeneralLinearGroup.det x) ^ ((c : ℝ) - 2 * p) : ℝ) : ℂ) * f h), ∃ z, IsQuotInt ν μX μG p (fun h => ∫ β : n → k, f (colE c (p + 1) β * h) ∂(Measure.pi fun _ => ν)) z ∧ IsQuotInt ν μX μG (p + 1) (fun h => ∫ u : n → k, f (rowE c p u * h) ∂(Measure.pi fun _ => ν)) z := by
  intro k _ _ _ _ _ _ n _ _ c p hp1 hp ν _ μX _ μG _ f hf hΩ hfe
  haveI := secondCountable k
  haveI := t2Space k
  obtain ⟨Ω, hΩ, hsupp⟩ := hΩ
  let δ : GL n k → ℝ := fun x => nabs k (Matrix.GeneralLinearGroup.det x) ^ ((c : ℝ) - 2 * p)
  have hδm : ∀ x y, δ (x * y) = δ x * δ y := fun x y => by
    simp only [δ, map_mul, Model.nabs_mul]
    exact Real.mul_rpow (nabs_pos' _).le (nabs_pos' _).le
  have hδc : Continuous δ := (((isLocallyConstant_nabs k).comp_continuous Matrix.GeneralLinearGroup.continuous_det).comp
    (fun t : ℝ => t ^ ((c : ℝ) - 2 * p))).continuous
  refine (exists_average μX (Measure.pi fun _ : {rs // Both n c p rs} => ν) (KO k (n ⊕ Fin c))
    SplitFlip.isOpen_KO SplitFlip.isCompact_KO (fun t => embX c t.1 * chartB p t.2)
    ((continuous_embX.comp continuous_fst).mul ((continuous_chart _).comp continuous_snd)) (1, 0)
    (by simp [chart_zero]) (proper_chart _ fun e => (chartB_mem p e).1) δ hδc
    (fun x => Real.rpow_pos_of_pos (nabs_pos' _) _) ?_ f hf Ω hΩ ?_
    (fun t h => hfe t.1 _ (chartB_mem p t.2) h)).elim fun F ⟨hF, hav⟩ => ?_
  · rintro φ hφ ⟨y, m⟩
    have e : ∀ x, ∫ u, (δ x : ℂ) * φ (embX c x * chartB p u * (embX c y * chartB p m)) ∂(Measure.pi fun _ => ν) =
        ∫ u, (δ (x * y) : ℂ) * φ (embX c (x * y) * chartB p u) ∂(Measure.pi fun _ => ν) := fun x => by
      have h1 := integral_conj ν hp1 hp y⁻¹ (fun g => φ (embX c (x * y) * (g * chartB p m)))
        (hφ.comp (continuous_const.mul (continuous_id.mul continuous_const)))
      have h2 := integral_chart_mul_right (b := lev p) (S := Both n c p) (fun _ h => h.1) ν (chartB p m)
        ((mem_inf_iff _).1 (chartB_mem p m)) (fun e => (mem_inf_iff _).1 (mul_mem (chartB_mem p e) (chartB_mem p m)))
        (fun g => φ (embX c (x * y) * g)) (hφ.comp (continuous_const.mul continuous_id))
      have h3 : nabs k (Matrix.GeneralLinearGroup.det y⁻¹) ^ (-((c : ℝ) - 2 * p)) = δ y := by
        have : nabs k (Matrix.GeneralLinearGroup.det y⁻¹) = (nabs k (Matrix.GeneralLinearGroup.det y))⁻¹ := by
          simp [nabs]
        rw [this, Real.inv_rpow (nabs_pos' _).le, Real.rpow_neg (nabs_pos' _).le, inv_inv]
      rw [h2, h3] at h1
      rw [integral_const_mul, integral_const_mul, hδm, Complex.ofReal_mul, mul_assoc, ← h1]
      simp only [map_mul, map_inv, inv_inv, mul_assoc, mul_inv_cancel_left]
    refine (integral_congr_ae (Filter.Eventually.of_forall e)).trans ?_
    exact integral_mul_right_eq_self
      (fun x => ∫ u, (δ x : ℂ) * φ (embX c x * chartB p u) ∂(Measure.pi fun _ => ν)) y
  · intro h hh
    obtain ⟨r, hr, w, hw, rfl⟩ := hsupp h hh
    obtain ⟨x, e, rfl⟩ := exists_of_mem_inf hr
    exact ⟨(x, e), w, hw, rfl⟩
  · refine ⟨∫ h, F h ∂μG, ⟨F, hF, fun h => ?_, rfl⟩, ⟨F, hF, fun h => ?_, rfl⟩⟩
    · simp only [hav]
      exact average_step ν (isSplit_col ν hp) μX hF h
    · simp only [hav]
      exact average_step ν (isSplit_row ν hp1 hp) μX hF h
end GlobalTheory.RootEx.QuotStep
