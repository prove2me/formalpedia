-- Prove2me | solution 1 for AdaptiveRefresh.Main.true_counter_continuous
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-09T20:03:06.217252+00:00
-- url     : https://prove2.me/submissions/c58fbfd4-d3c5-4186-b70a-8456861beae0

import Mathlib
import Definitions.hex_d2.hex_d6.Def_AdaptiveRefresh_Main_RefreshProcess
import Theorems.hex_d3.hex_e1.Thm_AdaptiveRefresh_Main_estimated_counter
import Theorems.hex_c3.hex_45.Thm_AdaptiveRefresh_Main_counter_error_continuous

set_option autoImplicit false
open MeasureTheory
open AdaptiveRefresh.Main

private lemma le_foldl_max (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b bs ih =>
    exact le_trans (le_max_left a b) (ih (max a b))

private lemma mem_le_foldl_max {l : List ℝ} {x a : ℝ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons b bs ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_trans (le_max_right a x) (le_foldl_max bs (max a x))
    · exact ih hx

private lemma degree_le_initialMaxDegree (n : ℕ) (G : Graph) (u : Fin n) :
    degree n G u ≤ initialMaxDegree n G := by
  apply mem_le_foldl_max
  exact List.mem_ofFn.mpr ⟨u, rfl⟩

private lemma pairWeights_sum_eq_incident_length (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v ∧ e.weight = 1) (u : Fin n) :
    (∑ v : Fin n, pairWeights n L u v) = ((incident L u.val).length : ℝ) := by
  induction L with
  | nil =>
    simp [pairWeights, incident]
  | cons e es ih =>
    have he := hL e (by simp)
    have hes : ∀ f ∈ es, f.u < n ∧ f.v < n ∧ f.u ≠ f.v ∧ f.weight = 1 :=
      fun f hf => hL f (by simp [hf])
    have ih' := ih hes
    simp only [pairWeights, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih' ⊢
    rw [ih']
    simp only [incident, List.filter_cons]
    have hstep :
        (∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val) then e.weight else 0) =
          if e.u = u.val ∨ e.v = u.val then (1 : ℝ) else 0 := by
      rcases he with ⟨hu_lt, hv_lt, huv, hw⟩
      rw [hw]
      by_cases h1 : e.u = u.val
      · have h2 : e.v ≠ u.val := fun h => huv (h1.trans h.symm)
        have hiff : ∀ v : Fin n,
            ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.v, hv_lt⟩ := by
          intro v
          simp [h1, h2, Fin.ext_iff, eq_comm]
        simp only [h1, true_or, ↓reduceIte]
        trans ∑ v : Fin n, if v = ⟨e.v, hv_lt⟩ then (1 : ℝ) else 0
        · refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v.val = e.v
          · have hv' : v = ⟨e.v, hv_lt⟩ := Fin.ext hv
            simp [hv', h2]
          · have hv' : v ≠ ⟨e.v, hv_lt⟩ := fun h => hv (congrArg Fin.val h)
            simp [hv, hv', h2, eq_comm]
        · simp
      · by_cases h2 : e.v = u.val
        · have hiff : ∀ v : Fin n,
              ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.u, hu_lt⟩ := by
            intro v
            simp [h1, h2, Fin.ext_iff, eq_comm]
          simp only [h2, or_true, ↓reduceIte]
          trans ∑ v : Fin n, if v = ⟨e.u, hu_lt⟩ then (1 : ℝ) else 0
          · refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : v.val = e.u
            · have hv' : v = ⟨e.u, hu_lt⟩ := Fin.ext hv
              simp [hv', h1]
            · have hv' : v ≠ ⟨e.u, hu_lt⟩ := fun h => hv (congrArg Fin.val h)
              simp [hv, hv', h1, eq_comm]
          · simp
        · simp [h1, h2]
    rw [hstep]
    by_cases hcond : e.u = u.val ∨ e.v = u.val
    · simp [hcond, add_comm]
    · simp [hcond]

private lemma initialMaxDegree_le_length (n : ℕ) (G : Graph)
    (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) :
    initialMaxDegree n G ≤ (G.length : ℝ) := by
  unfold initialMaxDegree
  suffices h : ∀ (l : List ℝ) (a : ℝ), (∀ x ∈ l, x ≤ (G.length : ℝ)) →
      a ≤ (G.length : ℝ) → l.foldl max a ≤ (G.length : ℝ) by
    apply h
    · intro x hx
      obtain ⟨u, _, rfl⟩ := List.mem_ofFn.mp hx
      have hdeg : degree n G u = ((incident G u.val).length : ℝ) :=
        pairWeights_sum_eq_incident_length n G
          (fun e he =>
            let ⟨hu, hv, huv, _⟩ := hG.2 e he
            ⟨hu, hv, huv, hw e he⟩) u
      rw [hdeg]
      exact Nat.cast_le.mpr (List.length_filter_le _ _)
    · exact Nat.cast_nonneg _
  intro l
  induction l with
  | nil => intro a _ ha; exact ha
  | cons b bs ih =>
    intro a hl ha
    apply ih
    · exact fun x hx => hl x (by simp [hx])
    · exact max_le ha (hl b (by simp))

private lemma nine_lt_log_of_samplingContext {n : ℕ} {G : Graph} {η : ℝ}
    (hctx : SamplingContext n G η) :
    9 < Real.log G.length := by
  have hG := hctx.1
  have hw := hctx.2.1
  have hη_pos : 0 < η := hctx.2.2.2.2.1
  have hη_lt : η < 1 / 2 := hctx.2.2.2.2.2.1
  have hΔ_pos : 0 < initialMaxDegree n G := hctx.2.2.2.2.2.2.1
  have hp_pos : 0 < samplingRate η (initialMaxDegree n G) G.length := hctx.2.2.2.2.2.2.2.1
  have hp_lt : samplingRate η (initialMaxDegree n G) G.length < 1 := hctx.2.2.2.2.2.2.2.2
  have hrate_lt : 10 ^ 4 * (initialMaxDegree n G)⁻¹ * η⁻¹ ^ 2 * Real.log G.length ^ 2 < 1 := by
    simpa [samplingRate] using hp_lt
  have hlog_ne : Real.log G.length ≠ 0 := by
    intro h0
    simp [samplingRate, h0] at hp_pos
  have hm_ge2 : 2 ≤ G.length := by
    by_contra hm_lt
    have hm_le1 : G.length ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le1 with h0 | h1
    · simp [h0] at hlog_ne
    · simp [h1] at hlog_ne
  have hm_pos : (0 : ℝ) < G.length := by exact_mod_cast (by omega : 0 < G.length)
  have hΔ_le_m : initialMaxDegree n G ≤ G.length := initialMaxDegree_le_length n G hG hw
  have hm_inv_le : (G.length : ℝ)⁻¹ ≤ (initialMaxDegree n G)⁻¹ :=
    inv_anti₀ hΔ_pos hΔ_le_m
  have hη_inv : 2 < η⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hη_pos]
    linarith
  have hη_inv2 : 4 < η⁻¹ ^ 2 := by nlinarith
  have hlog2_pos : 0 < Real.log G.length ^ 2 := sq_pos_of_ne_zero hlog_ne
  have h4e4 : 4 * 10 ^ 4 * (G.length : ℝ)⁻¹ * Real.log G.length ^ 2 < 1 := by
    have h1 : 4 * 10 ^ 4 * (G.length : ℝ)⁻¹ * Real.log G.length ^ 2 ≤
        4 * 10 ^ 4 * (initialMaxDegree n G)⁻¹ * Real.log G.length ^ 2 := by
      gcongr
    have h2 : 4 * 10 ^ 4 * (initialMaxDegree n G)⁻¹ * Real.log G.length ^ 2 <
        10 ^ 4 * (initialMaxDegree n G)⁻¹ * η⁻¹ ^ 2 * Real.log G.length ^ 2 := by
      have hpos_factor : 0 < 10 ^ 4 * (initialMaxDegree n G)⁻¹ * Real.log G.length ^ 2 := by positivity
      nlinarith
    linarith
  have hm_gt : 40000 * Real.log G.length ^ 2 < (G.length : ℝ) := by
    rw [← div_lt_one hm_pos]
    calc
      (40000 * Real.log G.length ^ 2) / (G.length : ℝ)
        = 4 * 10 ^ 4 * (G.length : ℝ)⁻¹ * Real.log G.length ^ 2 := by ring
      _ < 1 := h4e4
  have hlog_ge2 : Real.log 2 ≤ Real.log G.length :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hm_ge2)
  have hlog2_lb : (0.69 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog_sq_lb : (0.4761 : ℝ) < Real.log G.length ^ 2 := by nlinarith
  by_contra hle9
  push Not at hle9
  have hexp_le : (G.length : ℝ) ≤ Real.exp 9 := by
    rw [← Real.exp_log hm_pos]
    exact Real.exp_le_exp.mpr hle9
  have hexp1 : Real.exp 1 < (2.8 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hexp9 : Real.exp 9 < (2.8 : ℝ) ^ 9 := by
    have h9 : Real.exp 9 = Real.exp (((9 : ℕ) : ℝ) * 1) := by norm_num
    rw [h9, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ hexp1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have hpow9 : (2.8 : ℝ) ^ 9 < 19000 := by norm_num
  linarith

private lemma abs_diag_entry_le_opNorm {n : ℕ} (f : Fin n → ℝ) (v : Fin n) :
    |f v| ≤ opNorm (Matrix.diagonal f) := by
  let e : Fin n → ℝ := Pi.single v 1
  let ve : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 e
  have hnorm : ‖ve‖ = 1 := by
    have hsq1 : ∀ x : Fin n, e x ^ 2 = if x = v then 1 else 0 := by
      intro x
      by_cases hx : x = v <;> simp [e, hx]
    have hsq : ‖ve‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [ve, Real.norm_eq_abs, sq_abs, hsq1]
    nlinarith [norm_nonneg ve]
  have hinner : f v = @inner ℝ (EuclideanSpace ℝ (Fin n)) _ ve
      (Matrix.toEuclideanCLM.toFun (Matrix.diagonal f) ve) := by
    have h1 : @inner ℝ (EuclideanSpace ℝ (Fin n)) _ ve
        (Matrix.toEuclideanCLM.toFun (Matrix.diagonal f) ve) =
        e ⬝ᵥ Matrix.mulVec (Matrix.diagonal f) e :=
      Matrix.inner_toEuclideanCLM (Matrix.diagonal f) ve ve
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    have hterm : ∀ x : Fin n,
        e x * (f x * e x) = if x = v then f v else 0 := by
      intro x
      by_cases hx : x = v <;> simp [e, hx]
    simp [hterm]
  rw [hinner]
  have hcs := abs_real_inner_le_norm ve (Matrix.toEuclideanCLM.toFun (Matrix.diagonal f) ve)
  have hop := (Matrix.toEuclideanCLM.toFun (Matrix.diagonal f)).le_opNorm ve
  calc
    |@inner ℝ (EuclideanSpace ℝ (Fin n)) _ ve (Matrix.toEuclideanCLM.toFun (Matrix.diagonal f) ve)|
      ≤ ‖ve‖ * ‖Matrix.toEuclideanCLM.toFun (Matrix.diagonal f) ve‖ := hcs
    _ ≤ ‖ve‖ * (opNorm (Matrix.diagonal f) * ‖ve‖) :=
        mul_le_mul_of_nonneg_left hop (norm_nonneg ve)
    _ = opNorm (Matrix.diagonal f) := by rw [hnorm]; ring

theorem solution (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (hS : Measurable S) :
    ENNReal.ofReal (1 - (G.length : ℝ)⁻¹ ^ 10) ≤ continuousTapeLaw {ω | ∀ i : ℕ,
      BeforeRefreshHorizon G.length (refreshRun n G η t false S ω i) →
      (∀ v : Fin n, (refreshRun n G η t false S ω i).trueCounter v <
        9 * initialMaxDegree n G + 42 * initialMaxDegree n G * Real.log G.length) ∧
      9 * initialMaxDegree n G + 42 * initialMaxDegree n G * Real.log G.length <
        43 * initialMaxDegree n G * Real.log G.length} := by
  have herr := counter_error_continuous n G η t hctx S hS
  have hlog9 : 9 < Real.log G.length := nine_lt_log_of_samplingContext hctx
  have hΔ_pos : 0 < initialMaxDegree n G := hctx.2.2.2.2.2.2.1
  have h9_43 : 9 * initialMaxDegree n G + 42 * initialMaxDegree n G * Real.log G.length <
      43 * initialMaxDegree n G * Real.log G.length := by
    nlinarith
  refine le_trans herr (measure_mono ?_)
  intro ω hω i hi
  refine ⟨?_, h9_43⟩
  intro v
  have hest := estimated_counter n G η t hctx S ω i v
  have hce := hω i hi
  have hdiff : (refreshRun n G η t false S ω i).trueCounter v -
      (refreshRun n G η t false S ω i).estimated v ≤
      42 * initialMaxDegree n G * Real.log G.length := by
    have h1 := le_trans (le_abs_self _) (abs_diag_entry_le_opNorm
      (fun u => (refreshRun n G η t false S ω i).trueCounter u -
        (refreshRun n G η t false S ω i).estimated u) v)
    exact le_trans h1 hce
  linarith
