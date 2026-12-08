-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.deterministicZeroBarrierCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:19:43.867843+00:00
-- url     : https://prove2.me/submissions/0d6727a5-6a1e-4163-b0ac-e4be9251bdf0

import Theorems.hex_6f.hex_85.Thm_AvramDividend_Classical_barrierStrategy_self_eq_runningSup
import Theorems.hex_f5.hex_16.Thm_AvramDividend_Classical_barrierStrategy_initial_dividendMeasure_atom_formula
import Theorems.hex_39.hex_b7.Thm_AvramDividend_Classical_runningSup_drift_prefix_discounted_stieltjes_eq_scaled_volume
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (hc : 0 ≤ L.drift)
    (hpath : ∀ᵐ w ∂P, (∀ t : ℝ≥0, runningSup L t w = L.drift * (t : ℝ)) ∧
      ruinTime L 0 (barrierStrategy L 0 0) w = ⊤) :
    dividendValue L q 0 (barrierStrategy L 0 0) = ENNReal.ofReal (L.drift/q) := by
  letI : IsProbabilityMeasure P := L.isProbability
  let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-(q*x)))
  let A (n : ℕ) := Ioc (0 : ℝ) (n : ℝ)
  have he : (⋃ n : ℕ, A n) = Ioi (0 : ℝ) := by
    ext x
    simp only [A, mem_iUnion, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨_, hx, _⟩
      exact hx
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact ⟨n,hx,hn⟩
  have hd : Directed (· ⊆ ·) A := by
    intro m n
    exact ⟨max m n, Ioc_subset_Ioc_right (by exact_mod_cast le_max_left m n),
      Ioc_subset_Ioc_right (by exact_mod_cast le_max_right m n)⟩
  have hD : barrierStrategy L 0 0 = runningSup L :=
    funext fun t => funext fun w => barrierStrategy_self_eq_runningSup L 0 w t
  have hI : IntegrableOn (fun x : ℝ => Real.exp (-(q*x))) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) (0 : ℝ)
  have hI' : (∫⁻ x in Ioi (0 : ℝ), f x) = ENNReal.ofReal (1/q) := by
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal hI]
    · have hForm : (∫ x in Ioi (0 : ℝ), Real.exp (-(q*x))) = 1/q := by
        simpa [neg_mul] using integral_exp_mul_Ioi (neg_neg_of_pos hq) (0 : ℝ)
      rw [hForm]
    · exact Eventually.of_forall (fun _ => (Real.exp_pos _).le)
  have hPay : paymentTimes (⊤ : ℝ≥0∞) = Ici (0 : ℝ) := by
    ext t
    simp [paymentTimes, ENNReal.ofReal_lt_top]
  unfold dividendValue
  change (∫⁻ w, ∫⁻ t in paymentTimes (ruinTime L 0 (barrierStrategy L 0 0) w), f t
      ∂(dividendMeasure (barrierStrategy L 0 0) w) ∂P) = _
  have hcst : (∫⁻ _ : Ω, ENNReal.ofReal (L.drift/q) ∂P) =
      ENNReal.ofReal (L.drift/q) := by simp
  rw [← hcst]
  apply lintegral_congr_ae
  filter_upwards [hpath] with w hw
  rw [hw.2,hPay,← Icc_union_Ioi_eq_Ici (a := (0 : ℝ)) (b := 0) le_rfl, Icc_self,
    lintegral_union measurableSet_Ioi (by simp)]
  have hAtom : dividendMeasure (barrierStrategy L 0 0) w ({0} : Set ℝ) = 0 := by
    simpa using barrierStrategy_initial_dividendMeasure_atom_formula L 0 0 le_rfl le_rfl w
  rw [Measure.restrict_eq_zero.mpr hAtom,lintegral_zero_measure,zero_add,hD,← he,
      setLIntegral_iUnion_of_directed f hd]
  have hw' (n : ℕ) : ∀ u : ℝ, 0 ≤ u → u ≤ (n : ℝ) →
      runningSup L u.toNNReal w = L.drift * u := by
    intro u hu _
    rw [hw.1, Real.coe_toNNReal _ hu]
  calc
    _ = ⨆ n : ℕ, ∫⁻ y in A n, f y ∂((ENNReal.ofReal L.drift) • volume) := by
      congr 1
      funext n
      exact runningSup_drift_prefix_discounted_stieltjes_eq_scaled_volume L w (n : ℝ)
        (Nat.cast_nonneg n) (hw' n) hc f
    _ = _ := by
      rw [← setLIntegral_iUnion_of_directed f hd, he,
          Measure.restrict_smul, lintegral_smul_measure, hI', smul_eq_mul,
          ← ENNReal.ofReal_mul hc]
      <;> simp [div_eq_mul_inv]
