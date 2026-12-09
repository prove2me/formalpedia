-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.unboundedPassageRewardSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:36:37.175428+00:00
-- url     : https://prove2.me/submissions/6ea202ed-75fb-49b7-a9f3-f39ef7e301f2

import Theorems.hex_f4.hex_85.Thm_Renaud2019_Parisian_Bridges_finitePassageRewardSplit
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Cut an extended stopping time at increasing deterministic horizons. On
the event of a genuine hit the past discount is frozen at the hit and the
whole shifted Lévy path is independent of it. Infinite hits contribute zero. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime 𝓕 (fun ω => (T ω : WithTop ℝ≥0)))
    (d : ℝ≥0 → Ω → ℝ≥0∞) (hd : IsStronglyProgressive 𝓕 d)
    (G : (ℝ≥0 → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ ω, if T ω < ⊤ then d (T ω).toNNReal ω *
        G (fun u => L.X ((T ω).toNNReal + u) ω - L.X (T ω).toNNReal ω) else 0 ∂P) =
      (∫⁻ ω, if T ω < ⊤ then d (T ω).toNNReal ω else 0 ∂P) *
      (∫⁻ ω, G (fun u => L.X u ω) ∂P) := by
  let c (n : ℕ) : ℝ≥0 := n
  let S (n : ℕ) (ω : Ω) : ℝ≥0∞ := min (T ω) (c n : ℝ≥0∞)
  let s (n : ℕ) (ω : Ω) : ℝ≥0 := (S n ω).toNNReal
  let E (n : ℕ) : Set Ω := {ω | T ω ≤ (c n : ℝ≥0∞)}
  have hS (n : ℕ) : IsStoppingTime 𝓕 (fun ω => (S n ω : WithTop ℝ≥0)) :=
    hT.min_const (c n)
  have hfinite (n : ℕ) (ω : Ω) : S n ω ≠ ⊤ :=
    ne_of_lt ((min_le_right _ _).trans_lt ENNReal.coe_lt_top)
  have hsS (n : ℕ) (ω : Ω) : (s n ω : ℝ≥0∞) = S n ω :=
    ENNReal.coe_toNNReal (hfinite n ω)
  have hEqS (n : ℕ) : (fun ω => (s n ω : WithTop ℝ≥0)) = (fun ω => (S n ω : WithTop ℝ≥0)) :=
    funext (hsS n)
  have hS' (n : ℕ) : IsStoppingTime 𝓕 (fun ω => (s n ω : WithTop ℝ≥0)) := hEqS n ▸ hS n
  have hEs (n : ℕ) : MeasurableSet[(hS' n).measurableSpace] (E n) := by
    have H : MeasurableSet[𝓕 (c n)] (E n) := hT.measurableSet_le (c n)
    refine ⟨(le_iSup (fun t => 𝓕 t) (c n)) _ H, fun r => ?_⟩
    by_cases h : c n ≤ r
    · exact (𝓕.mono h _ H).inter ((hS' n).measurableSet_le r)
    · have h' : (r:ℝ≥0∞) < c n := ENNReal.coe_lt_coe.mpr (lt_of_not_ge h)
      have he : E n ∩ {ω | (s n ω : WithTop ℝ≥0) ≤ r} = {ω | T ω ≤ (r:ℝ≥0∞)} := by
        ext ω
        change (T ω ≤ (c n : ℝ≥0∞) ∧ (s n ω : ℝ≥0∞) ≤ r) ↔ _
        rw [hsS, show S n ω = min (T ω) (c n : ℝ≥0∞) from rfl, min_le_iff]
        constructor
        · intro K
          exact K.2.resolve_right h'.not_ge
        · intro K
          exact ⟨K.trans h'.le, Or.inl K⟩
      rw [he]
      exact hT.measurableSet_le r
  have hdS (n : ℕ) : Measurable[(hS' n).measurableSpace] (fun ω => d (s n ω) ω) := by
    have H := measurable_stoppedValue hd (hS' n)
    have he : stoppedValue d (fun ω => (s n ω : WithTop ℝ≥0)) = (fun ω => d (s n ω) ω) := by
      funext ω
      rfl
    rwa [he] at H
  let w (n : ℕ) (ω : Ω) := if ω ∈ E n then d (s n ω) ω else 0
  have hw (n : ℕ) : Measurable[(hS' n).measurableSpace] (w n) :=
    Measurable.ite (hEs n) (hdS n) measurable_const
  have hwm (n : ℕ) : Measurable (w n) := (hw n).mono (hS' n).measurableSpace_le le_rfl
  have hsM (n : ℕ) : Measurable (s n) := by
    have H : Measurable (fun ω => (s n ω : ℝ≥0∞)) :=
      (hS' n).measurable.mono (hS' n).measurableSpace_le le_rfl
    simpa only [ENNReal.toNNReal_coe] using H.ennreal_toNNReal
  have hXm : Measurable (Function.uncurry L.X) :=
    chat04_levy_joint_time_state_measurable L
  let G' (t : ℝ≥0) (ω : Ω) := G (fun u => L.X (t+u) ω - L.X t ω)
  have hG' (n : ℕ) : Measurable (fun ω => G' (s n ω) ω) :=
    hG.comp (measurable_pi_lambda _ fun u =>
      (hXm.comp (((hsM n).add_const u).prodMk measurable_id)).sub
        (hXm.comp ((hsM n).prodMk measurable_id)))
  let v (n : ℕ) (ω : Ω) := w n ω * G' (s n ω) ω
  have hv (n : ℕ) : Measurable (v n) := (hwm n).mul (hG' n)
  have hStep (n : ℕ) : (∫⁻ ω, v n ω ∂P) =
      (∫⁻ ω, w n ω ∂P) * (∫⁻ ω, G (fun u => L.X u ω) ∂P) := by
    exact Bridges.finitePassageRewardSplit L (s n) (hS' n) (w n) (hw n) G hG
  have hsE (n : ℕ) (ω : Ω) (h : ω ∈ E n) : s n ω = (T ω).toNNReal := by
    exact congrArg ENNReal.toNNReal (min_eq_left h)
  let V (ω : Ω) := d (T ω).toNNReal ω * G' (T ω).toNNReal ω
  let J (ω : Ω) := d (T ω).toNNReal ω
  have hvE (n : ℕ) (ω : Ω) : v n ω = if ω ∈ E n then V ω else 0 := by
    by_cases h : ω ∈ E n
    · simp [v,w,h,V,hsE n ω h]
    · simp [v,w,h]
  have hwE (n : ℕ) (ω : Ω) : w n ω = if ω ∈ E n then J ω else 0 := by
    by_cases h : ω ∈ E n
    · simp [w,h,J,hsE n ω h]
    · simp [w,h]
  have hEm (i j : ℕ) (h : i ≤ j) : E i ⊆ E j := by
    intro ω hw'
    change T ω ≤ (c j : ℝ≥0∞)
    exact (show T ω ≤ (c i : ℝ≥0∞) from hw').trans (by dsimp [c]; exact_mod_cast h)
  have hmono (a : ℕ → Ω → ℝ≥0∞) (k : Ω → ℝ≥0∞)
      (ha : ∀ n ω, a n ω = if ω ∈ E n then k ω else 0) : Monotone a := by
    intro i j hij ω
    by_cases h : ω ∈ E i
    · simp only [ha, if_pos h, if_pos (hEm i j hij h), le_refl]
    · simp [ha i ω,h]
  have hlim (a : ℕ → Ω → ℝ≥0∞) (k : Ω → ℝ≥0∞)
      (ha : ∀ n ω, a n ω = if ω ∈ E n then k ω else 0) (ω : Ω) :
      (⨆ n, a n ω) = if T ω < ⊤ then k ω else 0 := by
    by_cases hω : T ω < ⊤
    · obtain ⟨n,hn⟩ := exists_nat_ge (T ω).toNNReal
      have h : ω ∈ E n := by
        change T ω ≤ (c n : ℝ≥0∞)
        rw [←ENNReal.coe_toNNReal hω.ne]
        exact ENNReal.coe_le_coe.mpr hn
      rw [if_pos hω]
      refine le_antisymm (iSup_le (fun i => ?_)) ?_
      · rw [ha]
        split <;> simp
      · exact le_iSup_of_le n (by rw [ha,if_pos h])
    · have he (n : ℕ) : ω ∉ E n := fun h =>
        hω ((show T ω ≤ (c n : ℝ≥0∞) from h).trans_lt ENNReal.coe_lt_top)
      simp [ha,he,hω]
  change (∫⁻ ω, if T ω < ⊤ then V ω else 0 ∂P) =
    (∫⁻ ω, if T ω < ⊤ then J ω else 0 ∂P) * _
  simp_rw [←hlim v V hvE,←hlim w J hwE]
  rw [lintegral_iSup hv (hmono v V hvE),lintegral_iSup hwm (hmono w J hwE)]
  simp_rw [hStep]
  rw [ENNReal.iSup_mul]
