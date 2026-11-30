-- Prove2me | solution 1 for partial_trace_counting
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:19:45.496919+00:00
-- url     : https://prove2.me/submissions/968732bf-8dc8-4d02-8962-38ec22bc1c56

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_28.hex_d3.Thm_crossings_of_resonances
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_80.hex_8b.Thm_holonomy_path
public import Theorems.hex_ce.hex_05.Thm_phase_cost


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {m : ℕ} (hm : 1 ≤ m)
    (hlam : dirichletEigenvalue (F '' ball 0 1) m ≤ ENNReal.ofReal (k ^ 2)) :
    ENNReal.ofReal (2 * π * m) ≤ ∫⁻ r in Ico 0 1, kyFan m (holL F k r) := by
  obtain ⟨α₀, hα₀, hcross⟩ := crossings_of_resonances F U hU hDU hF hinj hk hlam
  have hball : ball (0 : ℂ) 1 ⊆ U := ball_subset_closedBall.trans hDU
  have hG := hF.mono hball
  have hinj' := hinj.mono hball
  have key : ∀ α ∈ Ioo (max α₀ 0) (2 * π),
      ENNReal.ofReal (α * m) ≤ ∫⁻ r in Ico 0 1, kyFan m (holL F k r) := by
    intro α hα
    have hc := hcross α ⟨(le_max_left _ _).trans_lt hα.1, hα.2⟩
    have hlt : ((m - 1 : ℕ) : ℕ∞) < crossingCount (holU F k) α (Ioo 0 1) :=
      lt_of_lt_of_le (by exact_mod_cast Nat.sub_lt hm one_pos) hc
    unfold crossingCount at hlt
    obtain ⟨s, hs⟩ := lt_iSup_iff.1 hlt
    obtain ⟨hsI, hs'⟩ := lt_iSup_iff.1 hs
    have hms : (m : ℕ∞) ≤ ∑ t ∈ s, crossingMult (holU F k) α t := by
      have h1 := Order.add_one_le_of_lt hs'
      have e : ((m - 1 : ℕ) : ℕ∞) + 1 = m := by
        rw [← Nat.cast_one (R := ℕ∞), ← Nat.cast_add, Nat.sub_add_cancel hm]
      rwa [e] at h1
    obtain ⟨b, hb0, hb1, hsb⟩ : ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ↑s ⊆ Ioo 0 b := by
      by_cases hsne : s.Nonempty
      · have hM : s.max' hsne ∈ Ioo (0 : ℝ) 1 := hsI (s.max'_mem hsne)
        refine ⟨(s.max' hsne + 1) / 2, by linarith [hM.1], by linarith [hM.2],
          fun t ht => ⟨(hsI ht).1, ?_⟩⟩
        have := s.le_max' t ht
        linarith [hM.2]
      · rw [Finset.not_nonempty_iff_eq_empty] at hsne
        subst hsne
        exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
    obtain ⟨hpath, hgen, -, -⟩ := holonomy_path k hG hinj' hk hb0 hb1
    have hα0 : 0 < α := (le_max_right _ _).trans_lt hα.1
    have hcb : (m : ℕ∞) ≤ crossingCount (holU F k) α (Ioo 0 b) :=
      hms.trans (le_iSup₂_of_le s hsb le_rfl)
    calc ENNReal.ofReal (α * m)
        ≤ ∫⁻ t in Icc 0 b, kyFan m (generator (holU F k) b t) :=
          (phase_cost hpath hα0 hα.2).2 m hm hcb
      _ = ∫⁻ t in Icc 0 b, kyFan m (holL F k t) :=
          setLIntegral_congr_fun measurableSet_Icc fun t ht => by rw [hgen t ht]
      _ ≤ ∫⁻ t in Ico 0 1, kyFan m (holL F k t) :=
          lintegral_mono_set (Icc_subset_Ico_right hb1)
  by_contra hcon
  push_neg at hcon
  set X := ∫⁻ r in Ico 0 1, kyFan m (holL F k r) with hXdef
  have hX : X ≠ ⊤ := ne_top_of_lt hcon
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hy : X.toReal / m < 2 * π := by
    rw [div_lt_iff₀ hm0]
    have := (ENNReal.toReal_lt_toReal hX ENNReal.ofReal_ne_top).2 hcon
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  set a := max (max α₀ 0) (X.toReal / m) with ha_def
  have ha : a < 2 * π := max_lt (max_lt hα₀ (by positivity)) hy
  have h1 := key ((a + 2 * π) / 2)
    ⟨by linarith [le_max_left (max α₀ 0) (X.toReal / m)], by linarith⟩
  have h2 : X < ENNReal.ofReal ((a + 2 * π) / 2 * m) := by
    rw [← ENNReal.ofReal_toReal hX]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have : X.toReal / m < (a + 2 * π) / 2 := by
      linarith [le_max_right (max α₀ 0) (X.toReal / m)]
    rwa [div_lt_iff₀ hm0] at this
  exact absurd h1 (not_le.2 h2)
