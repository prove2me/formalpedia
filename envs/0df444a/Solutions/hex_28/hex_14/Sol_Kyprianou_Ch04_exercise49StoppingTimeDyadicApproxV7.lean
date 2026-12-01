-- Prove2me | solution 1 for Kyprianou.Ch04.exercise49StoppingTimeDyadicApproxV7
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T00:42:43.643199+00:00
-- url     : https://prove2.me/submissions/0bb39d94-7c33-454a-96d2-49458333fcc2

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
set_option autoImplicit false

noncomputable def dyUp (k : ℕ) (x : NNReal) : NNReal := ((⌊x * 2 ^ k⌋₊ + 1 : ℕ) : NNReal) / 2 ^ k

lemma dyUp_gt (k : ℕ) (x : NNReal) : x < dyUp k x := by
  unfold dyUp
  rw [lt_div_iff₀ (by positivity)]
  exact_mod_cast Nat.lt_floor_add_one (x * 2 ^ k)

lemma dyUp_le (k : ℕ) (x : NNReal) : dyUp k x ≤ x + 1 / 2 ^ k := by
  unfold dyUp
  rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
  push_cast
  gcongr
  exact Nat.floor_le (by positivity)

lemma dyUp_le_iff (k : ℕ) (x t : NNReal) :
    dyUp k x ≤ t ↔ x < (⌊t * 2 ^ k⌋₊ : NNReal) / 2 ^ k := by
  unfold dyUp
  rw [div_le_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  constructor
  · intro h
    have h1 : ⌊x * 2 ^ k⌋₊ + 1 ≤ ⌊t * 2 ^ k⌋₊ := Nat.le_floor (by exact_mod_cast h)
    have h2 : ⌊x * 2 ^ k⌋₊ < ⌊t * 2 ^ k⌋₊ := by omega
    exact (Nat.floor_lt (by positivity)).mp h2
  · intro h
    have h2 : ⌊x * 2 ^ k⌋₊ < ⌊t * 2 ^ k⌋₊ := (Nat.floor_lt (by positivity)).mpr h
    have h3 : ((⌊x * 2 ^ k⌋₊ + 1 : ℕ) : NNReal) ≤ (⌊t * 2 ^ k⌋₊ : NNReal) := by
      exact_mod_cast h2
    exact h3.trans (Nat.floor_le (by positivity))

theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (τ : Ω → WithTop NNReal) (hτ : IsStoppingTime F τ) :
    ∃ τ' : ℕ → Ω → WithTop NNReal,
      (∀ k, IsStoppingTime F (τ' k)) ∧
      (∀ k w, τ w ≤ τ' k w) ∧
      (∀ k, (Set.range (τ' k)).Countable) ∧
      (∀ w, Tendsto (fun k => τ' k w) atTop (nhds (τ w))) := by
  refine ⟨fun k w => (τ w).map (dyUp k), ?_, ?_, ?_, ?_⟩
  · intro k t
    set s : NNReal := (⌊t * 2 ^ k⌋₊ : NNReal) / 2 ^ k
    have hst : s ≤ t := by
      simp only [s]
      rw [div_le_iff₀ (by positivity)]
      exact Nat.floor_le (by positivity)
    have hset : {w | (τ w).map (dyUp k) ≤ (t : WithTop NNReal)} = {w | τ w < (s : WithTop NNReal)} := by
      ext w
      simp only [mem_setOf_eq]
      generalize τ w = y
      induction y using WithTop.recTopCoe with
      | top => simp only [WithTop.map_top, top_le_iff, WithTop.coe_ne_top, not_top_lt]
      | coe x =>
        simp only [WithTop.map_coe, WithTop.coe_le_coe, WithTop.coe_lt_coe]
        exact dyUp_le_iff k x t
    rw [hset]
    exact F.mono hst _ (hτ.measurableSet_lt s)
  · intro k w
    simp only
    generalize τ w = y
    induction y using WithTop.recTopCoe with
    | top => simp
    | coe x => simp only [WithTop.map_coe, WithTop.coe_le_coe]; exact (dyUp_gt k x).le
  · intro k
    apply Set.Countable.mono (s₂ := insert ⊤ (Set.range (fun n : ℕ => ((((n : ℕ) : NNReal) / 2 ^ k : NNReal) : WithTop NNReal))))
    · rintro _ ⟨w, rfl⟩
      simp only
      generalize τ w = y
      induction y using WithTop.recTopCoe with
      | top => simp
      | coe x =>
        right
        exact ⟨⌊x * 2 ^ k⌋₊ + 1, by rw [WithTop.map_coe]; rfl⟩
    · exact (Set.countable_range _).insert _
  · intro w
    rcases h : τ w with _ | x
    · simp only [h]; exact tendsto_const_nhds
    · simp only [h]
      show Tendsto (fun k => ((dyUp k x : NNReal) : WithTop NNReal)) atTop (𝓝 (x : WithTop NNReal))
      apply (WithTop.continuous_coe.tendsto x).comp
      have hlim : Tendsto (fun k : ℕ => x + 1 / 2 ^ k) atTop (𝓝 (x + 0)) := by
        apply tendsto_const_nhds.add
        simp only [one_div, ← inv_pow]
        exact NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      rw [add_zero] at hlim
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun k => (dyUp_gt k x).le) (fun k => dyUp_le k x)
