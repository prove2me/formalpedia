-- Prove2me | solution 1 for PositivityTheory.KB.LocalOverlapAverage.SimpM.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:55.989627+00:00
-- url     : https://prove2.me/submissions/0b186358-9fd0-4cc7-aa26-80009d36fdd1

import Mathlib
import Definitions.hex_70.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_SimpBdM
import Theorems.hex_8f.hex_c8.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_bary_sum
import Theorems.hex_d9.hex_cb.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_mem_KS
import Theorems.hex_f0.hex_39.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_isCompact_KS
import Theorems.hex_c4.hex_d6.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_isClosed_Sx
import Theorems.hex_43.hex_24.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_vol_Sx
import Theorems.hex_e1.hex_1a.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_nm_prob
import Theorems.hex_93.hex_8b.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_nm_fin
import Theorems.hex_7c.hex_b1.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_ae_mem_pi
import Theorems.hex_62.hex_bd.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_integ_iS
import Theorems.hex_ab.hex_7a.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_coord_step
import Theorems.hex_b0.hex_03.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_pt_eqA
import Theorems.hex_46.hex_d6.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_exists_big
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace PositivityTheory.KB.LocalOverlapAverage.SimpM
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
private theorem exists_ne_zero_smul_mem_of_mem_span' (μ : Measure V) [μ.IsAddHaarMeasure] {q : ℕ} (A : Fin (q + 1) → V ≃L[ℝ] V) {B : Set V}
    (hB : IsCompact B) (ω : V → V [⋀^Fin q]→L[ℝ] ℝ) (hω : ContinuousOn ω (KS (fun j => (A j : V →L[ℝ] V)) B))
    (b : Fin (q + 1) → Bool) (y₀ : V) (hy₀ : y₀ ∈ B) :
    Integrable (fun y : Fin (q + 1) → V => iS ω fun j => A j (if b j then y j else y₀))
      (Measure.pi fun _ => nm μ B) := by
  have hw : Continuous fun y : Fin (q + 1) → V => fun j => if b j then y j else y₀ := by
    refine continuous_pi fun j => ?_
    by_cases h : b j = true
    · simp only [h, if_true]
      exact continuous_apply j
    · simp only [h]
      exact continuous_const
  have hwB : ∀ y ∈ Set.univ.pi (fun _ : Fin (q + 1) => B),
      (fun j => if b j then y j else y₀) ∈ Set.univ.pi fun _ : Fin (q + 1) => B := by
    intro y hy j _
    by_cases h : b j = true
    · simp only [h, if_true]
      exact hy j (Set.mem_univ j)
    · simp only [h]
      exact hy₀
  exact integ_iS μ (fun j => (A j : V →L[ℝ] V)) hB ω hω _ hw hwB
private theorem main_lemma_2 {q : ℕ} (f : V [⋀^Fin q]→L[ℝ] ℝ) (m : Fin q → V) (K : ℝ) (hK0 : 0 ≤ K)
    (hm : ∏ j, ‖m j‖ ≤ K) : ‖f m‖ₑ ≤ ENNReal.ofReal K * (‖f‖₊ : ℝ≥0∞) := by
  have h1 : ‖f m‖ ≤ K * ‖f‖ :=
    calc ‖f m‖ ≤ ‖f‖ * ∏ j, ‖m j‖ := f.le_opNorm m
      _ ≤ ‖f‖ * K := mul_le_mul_of_nonneg_left hm (norm_nonneg _)
      _ = K * ‖f‖ := mul_comm _ _
  rw [← ofReal_norm_eq_enorm]
  refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hK0]
  congr 1
  rw [ofReal_norm_eq_enorm]
  rfl
end PositivityTheory.KB.LocalOverlapAverage.SimpM
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage PositivityTheory.KB.LocalOverlapAverage.SimpM
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
namespace PositivityTheory.KB.LocalOverlapAverage.SimpM
theorem _root_.solution (μ : Measure V) [μ.IsAddHaarMeasure] (q : ℕ) (A : Fin (q + 1) → V ≃L[ℝ] V) (B : Set V)
    (hB : IsCompact B) : ∃ C : ℝ, ∀ ω : V → V [⋀^Fin q]→L[ℝ] ℝ,
      ContinuousOn ω (KS (fun j => (A j : V →L[ℝ] V)) B) →
      (∀ (b : Fin (q + 1) → Bool) (y₀ : V), y₀ ∈ B →
        Integrable (fun y : Fin (q + 1) → V => iS ω fun j => A j (if b j then y j else y₀))
          (Measure.pi fun _ => nm μ B)) ∧
      ENNReal.ofReal (∫ y, |iS ω fun j => A j (y j)| ∂(Measure.pi fun _ => nm μ B)) ≤
        ENNReal.ofReal C * ∫⁻ p in KS (fun j => (A j : V →L[ℝ] V)) B, ‖ω p‖₊ ∂μ := by
  classical
  have hBm : MeasurableSet B := hB.isClosed.measurableSet
  have hBt : μ B ≠ ⊤ := hB.measure_lt_top.ne
  haveI := nm_fin μ B hBt
  obtain ⟨r, hr⟩ := hB.isBounded.exists_norm_le
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ∑ j, ‖(A j : V →L[ℝ] V)‖ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ Finset.sum_nonneg fun j _ => norm_nonneg _
  have hr0 : 0 ≤ max r 0 := le_max_right _ _
  have hAx : ∀ j, ∀ x ∈ B, ‖A j x‖ ≤ a * max r 0 := by
    intro j x hx
    calc ‖A j x‖ = ‖(A j : V →L[ℝ] V) x‖ := rfl
      _ ≤ ‖(A j : V →L[ℝ] V)‖ * ‖x‖ := (A j : V →L[ℝ] V).le_opNorm x
      _ ≤ a * max r 0 := mul_le_mul (ha ▸ Finset.single_le_sum (f := fun i => ‖(A i : V →L[ℝ] V)‖)
            (fun i _ => norm_nonneg _) (Finset.mem_univ j))
          ((hr x hx).trans (le_max_left _ _)) (norm_nonneg _) ha0
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (2 * a * max r 0) ^ q := ⟨_, rfl⟩
  have hc0 : 0 ≤ 2 * a * max r 0 := mul_nonneg (mul_nonneg (by norm_num) ha0) hr0
  have hK0 : 0 ≤ K := hK ▸ pow_nonneg hc0 _
  have hprod : ∀ y ∈ Set.univ.pi (fun _ : Fin (q + 1) => B),
      ∏ j : Fin q, ‖A j.succ (y j.succ) - A 0 (y 0)‖ ≤ K := by
    intro y hy
    have hy' : ∀ j, y j ∈ B := fun j => hy j (Set.mem_univ j)
    calc ∏ j : Fin q, ‖A j.succ (y j.succ) - A 0 (y 0)‖ ≤ ∏ _j : Fin q, (2 * a * max r 0) :=
          Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => by
            calc ‖A j.succ (y j.succ) - A 0 (y 0)‖ ≤ ‖A j.succ (y j.succ)‖ + ‖A 0 (y 0)‖ := norm_sub_le _ _
              _ ≤ a * max r 0 + a * max r 0 := add_le_add (hAx _ _ (hy' _)) (hAx _ _ (hy' _))
              _ = 2 * a * max r 0 := by ring
      _ = K := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hK]
  by_cases h0 : μ B = 0
  · refine ⟨0, fun ω hω => ⟨fun b y₀ hy₀ => exists_ne_zero_smul_mem_of_mem_span' μ A hB ω hω b y₀ hy₀, ?_⟩⟩
    have hnm : nm μ B = 0 := by simp [nm, Measure.restrict_eq_zero.2 h0]
    have hP : Measure.pi (fun _ : Fin (q + 1) => nm μ B) = 0 := by
      rw [hnm]
      refine Measure.measure_univ_eq_zero.1 ?_
      rw [Measure.pi_univ]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
    rw [hP, integral_zero_measure]
    simp
  haveI := nm_prob μ B h0 hBt
  obtain ⟨S, hS⟩ : ∃ S : ℝ≥0∞, S = ∑ i, ENNReal.ofReal (((q : ℝ) + 1) ^ Module.finrank ℝ V *
      |(LinearMap.det ((A i : V →L[ℝ] V) : V →ₗ[ℝ] V))⁻¹|) := ⟨_, rfl⟩
  have hSt : S ≠ ⊤ := hS ▸ ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top
  obtain ⟨Cε, hCε⟩ : ∃ C : ℝ≥0∞, C = ENNReal.ofReal K * ((μ B)⁻¹ * S) * volume (Sx q) := ⟨_, rfl⟩
  have hCt : Cε ≠ ⊤ := hCε ▸ ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 h0) hSt)) (vol_Sx q).ne
  refine ⟨Cε.toReal, fun ω hω => ⟨fun b y₀ hy₀ => exists_ne_zero_smul_mem_of_mem_span' μ A hB ω hω b y₀ hy₀, ?_⟩⟩
  rw [ENNReal.ofReal_toReal hCt]
  obtain ⟨G, hGdef⟩ : ∃ G : V → ℝ≥0∞, G = (KS (fun j => (A j : V →L[ℝ] V)) B).indicator
      (fun p => (‖ω p‖₊ : ℝ≥0∞)) := ⟨_, rfl⟩
  have hKSm : MeasurableSet (KS (fun j => (A j : V →L[ℝ] V)) B) :=
    (isCompact_KS _ hB).isClosed.measurableSet
  have hGm : Measurable G := by
    rw [hGdef, ← Set.piecewise_eq_indicator]
    exact ContinuousOn.measurable_piecewise
      ((ENNReal.continuous_coe.comp continuous_nnnorm).comp_continuousOn hω) continuousOn_const hKSm
  have hGint : ∫⁻ x, G x ∂μ = ∫⁻ p in KS (fun j => (A j : V →L[ℝ] V)) B, ‖ω p‖₊ ∂μ := by
    rw [hGdef]
    exact lintegral_indicator hKSm _
  have hpt : ∀ y ∈ Set.univ.pi (fun _ : Fin (q + 1) => B),
      ENNReal.ofReal |iS ω fun j => A j (y j)| ≤
        ∫⁻ t in Sx q, ENNReal.ofReal K * G (A 0 (y 0) + ∑ j, t j • (A j.succ (y j.succ) - A 0 (y 0))) := by
    intro y hy
    have hy' : ∀ j, y j ∈ B := fun j => hy j (Set.mem_univ j)
    rw [← Real.enorm_eq_ofReal_abs]
    simp only [iS]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine setLIntegral_mono ?_ ?_
    · exact measurable_const.mul (hGm.comp (continuous_const.add
        (continuous_finset_sum _ fun j _ => (continuous_apply j).smul continuous_const)).measurable)
    · intro t ht
      have hmem : A 0 (y 0) + ∑ j, t j • (A j.succ (y j.succ) - A 0 (y 0)) ∈
          KS (fun j => (A j : V →L[ℝ] V)) B := mem_KS _ B ht hy'
      rw [hGdef, Set.indicator_of_mem hmem]
      exact main_lemma_2 _ _ K hK0 (hprod y hy)
  have h1 : ENNReal.ofReal (∫ y, |iS ω fun j => A j (y j)| ∂(Measure.pi fun _ => nm μ B)) ≤
      ∫⁻ y, ENNReal.ofReal |iS ω fun j => A j (y j)| ∂(Measure.pi fun _ => nm μ B) := by
    refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
    rw [← Real.enorm_eq_ofReal_abs]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    congr 1
    ext y
    rw [Real.enorm_eq_ofReal_abs, abs_abs]
  have h2 := lintegral_mono_ae ((ae_mem_pi μ hBm hBt q).mono fun y hy => hpt y hy)
  have hmeas : Measurable (Function.uncurry fun (y : Fin (q + 1) → V) (t : Fin q → ℝ) =>
      ENNReal.ofReal K * G (A 0 (y 0) + ∑ j, t j • (A j.succ (y j.succ) - A 0 (y 0)))) := by
    refine measurable_const.mul (hGm.comp ?_)
    fun_prop
  have h3 := lintegral_lintegral_swap (μ := Measure.pi fun _ : Fin (q + 1) => nm μ B)
    (ν := volume.restrict (Sx q)) hmeas.aemeasurable
  have h4 : ∀ t ∈ Sx q, ∫⁻ y, ENNReal.ofReal K * G (A 0 (y 0) + ∑ j, t j • (A j.succ (y j.succ) - A 0 (y 0)))
      ∂(Measure.pi fun _ => nm μ B) ≤ ENNReal.ofReal K * ((μ B)⁻¹ * S * ∫⁻ x, G x ∂μ) := by
    intro t ht
    have hmt : Measurable fun y : Fin (q + 1) → V => A 0 (y 0) + ∑ j, t j • (A j.succ (y j.succ) - A 0 (y 0)) := by
      fun_prop
    rw [lintegral_const_mul (ENNReal.ofReal K)
      (f := fun y : Fin (q + 1) → V => G (A 0 (y 0) + ∑ j, t j • (A j.succ (y j.succ) - A 0 (y 0)))) (hGm.comp hmt)]
    gcongr ENNReal.ofReal K * ?_
    simp_rw [pt_eqA A t]
    obtain ⟨i, hi⟩ := exists_big (bary t) (bary_sum t)
    refine (coord_step μ A B h0 hBt hGm (bary t) i hi).trans ?_
    gcongr (μ B)⁻¹ * ?_ * _
    rw [hS]
    exact Finset.single_le_sum (f := fun i => ENNReal.ofReal (((q : ℝ) + 1) ^ Module.finrank ℝ V *
      |(LinearMap.det ((A i : V →L[ℝ] V) : V →ₗ[ℝ] V))⁻¹|)) (fun _ _ => zero_le) (Finset.mem_univ i)
  have h5 := (setLIntegral_mono' (isClosed_Sx q).measurableSet h4).trans
    (le_of_eq (setLIntegral_const (μ := volume) _ _))
  refine h1.trans (h2.trans ((le_of_eq h3).trans (h5.trans (le_of_eq ?_))))
  rw [hCε, ← hGint]
  ring
end PositivityTheory.KB.LocalOverlapAverage.SimpM
