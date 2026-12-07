-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.canonical_cbi_family_from_positive_starts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:28:32.982485+00:00
-- url     : https://prove2.me/submissions/2fd89576-7289-4649-bd55-316b397aced6

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_9a.hex_d4.Thm_Kyprianou_Ch10_Grey_zero_start_population_cluster
import Theorems.hex_b3.hex_48.Thm_Kyprianou_Ch10_Grey_immigration_laplace_continuous_at_zero
import Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (P : Time → ProbabilityMeasure (Time → Mass))
    (I : Immigration.Parameters) (u : Time → Time → Time) (hU : ∀ s θ, u s θ ≤ θ)
    (hS : ∀ x : Time, 0 < x → (P x : Measure (Time → Mass)) {p | p 0 = (x : Mass)} = 1)
    (hL : ∀ (x : Time), 0 < x → ∀ t θ,
      (∫⁻ p, expNegMass θ (p t) ∂(P x : Measure (Time → Mass))) =
        expNegMass (u t θ) (x : Mass) *
        Immigration.expNegExtended (∫⁻ s in Icc (0 : ℝ) (t : ℝ),
          Immigration.phi I (u (t-Real.toNNReal s) θ) ∂volume)) :
    ∃ B : Immigration.CBIRaw (Time → Mass), Immigration.HasCBILaplace B I u ∧
      B.state = (fun t p => p t) ∧
      ∀ x : Time, 0 < x → B.original x = (P x : Measure (Time → Mass)) := by
  classical
  let F : Time → Time → Mass := fun t θ => ∫⁻ s in Icc (0 : ℝ) (t : ℝ),
      Immigration.phi I (u (t-Real.toNNReal s) θ) ∂volume
  let J : Time → Time → Mass := fun t θ => Immigration.expNegExtended (F t θ)
  have h0 (t : Time) : J t 0 = 1 := by
    dsimp [J,F]
    rw [(Kyprianou.Ch10.Grey.immigration_laplace_continuous_at_zero I u hU t).2]
    simp [Immigration.expNegExtended]
  have hC (t : Time) : ContinuousAt (J t) 0 :=
    (Kyprianou.Ch10.Grey.immigration_laplace_continuous_at_zero I u hU t).1
  have hJ (t θ : Time) : J t θ ≤ 1 := by
    unfold J Immigration.expNegExtended
    split
    · exact zero_le_one
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg))
  obtain ⟨ν,hν⟩ := Kyprianou.Ch10.Grey.zero_start_population_cluster P u J hJ h0 hC hL
  have hF0 (θ : Time) : F 0 θ = 0 := by
    rw [show F 0 θ = ∫⁻ s in Icc (0 : ℝ) (0 : ℝ), Immigration.phi I (u (0-Real.toNNReal s) θ) ∂volume from rfl,
      Icc_self, Measure.restrict_eq_zero.mpr (by simp),lintegral_zero_measure]
  have hInit : (ν : Measure (Time → Mass)) {p | p 0 = 0} = 1 := by
    let m := (ν : Measure (Time → Mass))
    let L : (Time → Mass) → Mass := fun p => expNegMass 1 (p 0)
    have hM : Measurable L := (Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous 1 zero_lt_one).1.measurable.comp
      (measurable_pi_apply 0)
    have hI : (∫⁻ p, L p ∂m) = 1 := by
      rw [show (∫⁻ p, L p ∂m) = J 0 1 from hν 0 1]
      simp [J,hF0,Immigration.expNegExtended]
    have hE : ∀ᵐ p ∂m, L p = 1 := by
      have hb (p : Time → Mass) : L p ≤ 1 := by
        unfold L expNegMass
        split
        · exact zero_le_one
        · rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
            (mul_nonneg (NNReal.coe_nonneg 1) ENNReal.toReal_nonneg)))
      have hd : (∫⁻ p, (1-L p) ∂m) = 0 := by
        rw [lintegral_sub hM (by simp [hI])
          (Eventually.of_forall hb),hI]
        simp
      filter_upwards [(lintegral_eq_zero_iff (measurable_const.sub hM)).mp hd] with p hp
      exact le_antisymm (hb p) (tsub_eq_zero_iff_le.mp hp)
    have hS : MeasurableSet {p : Time → Mass | p 0 = 0} :=
      measurableSet_eq_fun (measurable_pi_apply (0 : Time)) measurable_const
    change m {p | p 0 = 0} = 1
    apply (mem_ae_iff_prob_eq_one hS).mp
    filter_upwards [hE] with p hp
    change p 0 = 0
    by_contra hz
    by_cases ht : p 0 = ⊤
    · simp [L,expNegMass,ht] at hp
    · have hpR : 0 < (p 0).toReal := ENNReal.toReal_pos hz ht
      have H : expNegMass 1 (p 0) < 1 := by
        unfold expNegMass
        rw [if_neg ht, ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (Real.exp_lt_one_iff.mpr (by simpa using hpR))
      exact H.ne hp
  let B : Immigration.CBIRaw (Time → Mass) := {
    state := fun t p => p t
    original := fun x => if x = 0 then (ν : Measure (Time → Mass)) else P x
    original_probability := by intro x; by_cases h : x = 0 <;> simp [h] <;> infer_instance
    coordinate_measurable := measurable_pi_apply
    starts_at := by
      intro x
      by_cases hx : x = 0
      · subst x; simpa using hInit
      · simpa [hx] using hS x (pos_iff_ne_zero.mpr hx) }
  refine ⟨B,?_,rfl,fun x hx => if_neg hx.ne'⟩
  intro x t θ
  by_cases hx : x = 0
  · subst x
    simpa [B,J,F,expNegMass] using hν t θ
  · simpa [B,hx] using hL x (pos_iff_ne_zero.mpr hx) t θ
