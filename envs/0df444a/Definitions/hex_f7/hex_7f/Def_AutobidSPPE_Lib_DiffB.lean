-- Prove2me | Definitions.hex_f7.hex_7f.Def_AutobidSPPE_Lib_DiffB
-- name    : AutobidSPPE_Lib_DiffB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T06:49:04.650576+00:00
-- url     : https://prove2.me/theorems/f77f7175-f42e-5e74-b023-082f1fe6c8bb
-- title:
--   Autobidding SPPE library: structure of the spending Jacobian
-- statement:
--   Supporting library (Chen–Morgenstern–Yang, Lemmas 2.9, 2.12, 2.13): structure of the spending Jacobian.
--
--   At every positive endpoint profile $y$ (with $n\ge2$) the spending map has a Fréchet derivative with matrix $J$ such that
--
--   1. $\sum_j J_{ij}y_j=s_i(y)$ (Euler identity, from homogeneity of degree one);
--   2. $J_{ij}y_j=-s_i(y)$ whenever $j\ne i$ and $y_j\ge y_i$ (spending is inversely proportional to a higher rival endpoint);
--   3. $\sum_{j\ne i}(J_{ij}y_j)_+\le s_i(y)-s_i(y)^2/y_i$;
--   4. $\sum_{j\ne i}|J_{ij}|\le1$ and $0\le J_{ii}\le1$.
-- source:
--   Chen–Morgenstern–Yang, Convergent Dynamics in Second Price Autobidding Games, STOC 2027 submission #758, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/758.pdf, §2 (pp. 7–24)

import Mathlib
import Definitions.hex_04.hex_25.Def_AutobidSPPE_Lib_ConstES
import Definitions.hex_3e.hex_bf.Def_AutobidSPPE_Lib_DiffA
section
namespace AutobidSPPE.FDB
open MeasureTheory
noncomputable abbrev μ1 (n : ℕ) : Measure (Fin n → ℝ) := valueLaw (fun _ : Fin n => (1:ℝ))
lemma prob1 : IsProbabilityMeasure (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0:ℝ) 1)) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by simp) (by simp)
instance isProb (n : ℕ) : IsProbabilityMeasure (μ1 n) := by
  have := prob1
  unfold μ1 valueLaw
  infer_instance
lemma ae_nonneg (n : ℕ) : ∀ᵐ u ∂(μ1 n), ∀ l, 0 ≤ u l := by
  rw [ae_all_iff]; intro l
  rw [ae_iff]
  have h : (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0:ℝ) 1)) (Set.Iio 0) = 0 := by
    rw [ProbabilityTheory.cond_apply measurableSet_Icc]
    have : Set.Icc (0:ℝ) 1 ∩ Set.Iio 0 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
      intro ⟨⟨h1, _⟩, h2⟩; linarith
    simp [this]
  have := Measure.pi_eval_preimage_null (μ := fun _ : Fin n => ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0:ℝ) 1)) (i := l) h
  simpa [μ1, valueLaw, Set.preimage, not_le] using this
lemma hO_cont {n : ℕ} (y : Fin n → ℝ) (i : Fin n) : Continuous (fun u => highestOther y u i) := by
  unfold highestOther
  split_ifs with h
  · exact Continuous.finset_sup'_apply h (fun j _ => continuous_const.mul (continuous_apply j))
  · exact continuous_const
lemma hO_nonneg {n : ℕ} (y u : Fin n → ℝ) (i : Fin n) (hy : ∀ l, 0 ≤ y l) (hu : ∀ l, 0 ≤ u l) :
    0 ≤ highestOther y u i := by
  unfold highestOther
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact le_trans (mul_nonneg (hy j) (hu j)) (Finset.le_sup' (fun j => y j * u j) hj)
  · exact le_rfl
lemma hO_mono {n : ℕ} (y y' u : Fin n → ℝ) (i : Fin n) (h : ∀ l, y l * u l ≤ y' l * u l) :
    highestOther y u i ≤ highestOther y' u i := by
  unfold highestOther
  split_ifs with hne
  · exact Finset.sup'_le _ _ (fun j hj => le_trans (h j) (Finset.le_sup' (fun j => y' j * u j) hj))
  · exact le_rfl
lemma hO_smul {n : ℕ} (y u : Fin n → ℝ) (i : Fin n) (c : ℝ) (hc : 0 ≤ c) :
    highestOther (fun l => c * y l) u i = c * highestOther y u i := by
  unfold highestOther
  split_ifs with hne
  · apply le_antisymm
    · exact Finset.sup'_le _ _ (fun j hj => by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => y j * u j) hj) hc)
    · rcases Finset.exists_mem_eq_sup' hne (fun j => y j * u j) with ⟨j, hj, hjeq⟩
      rw [hjeq, ← mul_assoc]
      exact Finset.le_sup' (fun j => c * y j * u j) hj
  · simp
noncomputable def gp (a t : ℝ) : ℝ := max t 0 * max (1 - max t 0 / a) 0
noncomputable def hp (a t : ℝ) : ℝ := max t 0 * max (1 - 2 * max t 0 / a) 0
lemma gp_cont (a : ℝ) : Continuous (gp a) := by unfold gp; fun_prop
lemma hp_cont (a : ℝ) : Continuous (hp a) := by unfold hp; fun_prop
lemma gp_bounds (a t : ℝ) (ha : 0 < a) : 0 ≤ gp a t ∧ gp a t ≤ a / 4 := by
  unfold gp
  set s := max t 0
  have hs : 0 ≤ s := le_max_right _ _
  refine ⟨mul_nonneg hs (le_max_right _ _), ?_⟩
  rcases le_or_gt (1 - s / a) 0 with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h.le]
    have : s * (1 - s / a) = a / 4 - (s - a/2)^2 / a := by field_simp; ring
    rw [this]; have : 0 ≤ (s - a/2)^2 / a := by positivity
    linarith
lemma hp_bounds (a t : ℝ) (ha : 0 < a) : 0 ≤ hp a t ∧ hp a t ≤ a := by
  unfold hp
  set s := max t 0
  have hs : 0 ≤ s := le_max_right _ _
  refine ⟨mul_nonneg hs (le_max_right _ _), ?_⟩
  rcases le_or_gt (1 - 2 * s / a) 0 with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h.le]
    have h2 : 2 * s / a < 1 := by linarith
    have h3 : 1 - 2 * s / a ≤ 1 := by
      have : 0 ≤ 2 * s / a := by positivity
      linarith
    have : s < a := by rw [div_lt_one ha] at h2; linarith
    calc s * (1 - 2 * s / a) ≤ s * 1 := mul_le_mul_of_nonneg_left h3 hs
      _ ≤ a := by linarith
lemma integ_comp {n : ℕ} (y : Fin n → ℝ) (i : Fin n) (φ : ℝ → ℝ) (hφ : Continuous φ) (C : ℝ)
    (hC : ∀ t, |φ t| ≤ C) : Integrable (fun u => φ (highestOther y u i)) (μ1 n) :=
  Integrable.of_bound ((hφ.comp (hO_cont y i)).aestronglyMeasurable) C
    (ae_of_all _ (fun u => by simpa [Real.norm_eq_abs] using hC (highestOther y u i)))
lemma ES_eq {n : ℕ} (y : Fin n → ℝ) (i : Fin n) (hy : ∀ l, 0 ≤ y l) (hyi : 0 < y i) :
    endpointSpend y i = ∫ u, gp (y i) (highestOther y u i) ∂(μ1 n) := by
  rw [endpointSpend, if_pos hyi]
  apply integral_congr_ae
  filter_upwards [ae_nonneg n] with u hu
  have h0 := hO_nonneg y u i hy hu
  simp only [gp, max_eq_left h0]
lemma hO_congr {n : ℕ} (α v α' v' : Fin n → ℝ) (i : Fin n) (h : ∀ l, α l * v l = α' l * v' l) :
    highestOther α v i = highestOther α' v' i := by
  unfold highestOther
  split_ifs with hne
  · exact Finset.sup'_congr hne rfl (fun j _ => h j)
  · rfl
lemma ES_smul {n : ℕ} (y : Fin n → ℝ) (i : Fin n) (hyi : 0 < y i) (c : ℝ) (hc : 0 < c) :
    endpointSpend (fun l => c * y l) i = c * endpointSpend y i := by
  have hcy : 0 < c * y i := mul_pos hc hyi
  rw [endpointSpend, if_pos hcy, endpointSpend, if_pos hyi, ← integral_const_mul]
  congr 1; funext u
  rw [hO_smul y u i c hc.le, mul_div_mul_left _ _ hc.ne']
  ring
lemma cond_integral (f : ℝ → ℝ) :
    ∫ x, f x ∂(ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0:ℝ) 1)) = ∫ x in (0:ℝ)..1, f x := by
  rw [ProbabilityTheory.cond, integral_smul_measure]
  simp only [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, inv_one, ENNReal.toReal_one, one_smul]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
lemma scale1d (ψ : ℝ → ℝ) (hψ : Continuous ψ) (h0 : ∀ x, 1 ≤ x → ψ x = 0) (c : ℝ) (hc : 1 ≤ c) :
    ∫ x, ψ (c * x) ∂(ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0:ℝ) 1)) =
      c⁻¹ * ∫ x, ψ x ∂(ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0:ℝ) 1)) := by
  rw [cond_integral, cond_integral, intervalIntegral.integral_comp_mul_left (fun x => ψ x)
    (by positivity : c ≠ 0), mul_zero, mul_one, smul_eq_mul]
  congr 1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (hψ.intervalIntegrable _ _) (hψ.intervalIntegrable _ _)]
  have : ∫ x in (1:ℝ)..c, ψ x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro x hx
      rw [Set.uIcc_of_le hc] at hx
      exact h0 x hx.1
  rw [this, add_zero]
lemma fubini_j {m : ℕ} (j : Fin (m + 1)) (Ψ : (Fin (m + 1) → ℝ) → ℝ) (hΨ : Continuous Ψ) (C : ℝ)
    (hC : ∀ u, |Ψ u| ≤ C) :
    ∫ u, Ψ u ∂(μ1 (m + 1)) = ∫ w, ∫ x, Ψ (j.insertNth x w)
      ∂(ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0:ℝ) 1))
      ∂(Measure.pi fun _ : Fin m => ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0:ℝ) 1)) := by
  have := prob1
  set ν := ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0:ℝ) 1)
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) j
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
  have h1 : ∫ u, Ψ u ∂(μ1 (m + 1)) = ∫ p, Ψ (e.symm p) ∂(ν.prod (Measure.pi fun _ : Fin m => ν)) := by
    rw [← hmp.integral_comp' (fun p => Ψ (e.symm p))]
    simp only [MeasurableEquiv.symm_apply_apply]
    rfl
  rw [h1]
  have hint : Integrable (fun p => Ψ (e.symm p)) (ν.prod (Measure.pi fun _ : Fin m => ν)) :=
    Integrable.of_bound ((hΨ.measurable.comp e.symm.measurable).aestronglyMeasurable) C
      (ae_of_all _ (fun p => by simpa [Real.norm_eq_abs] using hC (e.symm p)))
  rw [integral_prod_symm _ hint]
  rfl
lemma fub_scale {n : ℕ} (j : Fin n) (Φ : (Fin n → ℝ) → ℝ) (hΦ : Continuous Φ) (C : ℝ)
    (hC : ∀ u, |Φ u| ≤ C) (h0 : ∀ u x, 1 ≤ x → Φ (Function.update u j x) = 0)
    (c : ℝ) (hc : 1 ≤ c) :
    ∫ u, Φ (Function.update u j (c * u j)) ∂(μ1 n) = c⁻¹ * ∫ u, Φ u ∂(μ1 n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := j.pos; omega⟩
  have hcont : Continuous (fun u : Fin (m+1) → ℝ => Φ (Function.update u j (c * u j))) := by
    exact hΦ.comp (continuous_id.update j (continuous_const.mul (continuous_apply j)))
  rw [fubini_j j _ hcont C (fun u => hC _), fubini_j j Φ hΦ C hC, ← integral_const_mul]
  congr 1; funext w
  simp only [Fin.insertNth_apply_same, Fin.update_insertNth]
  apply scale1d (fun x => Φ (j.insertNth x w))
  · exact hΦ.comp (Continuous.finInsertNth (X := ℝ) (A := fun _ => ℝ) j continuous_id continuous_const)
  · intro x hx
    have := h0 (j.insertNth x w) x hx
    simpa using this
  · exact hc
lemma gp_eq_zero (a t : ℝ) (ha : 0 < a) (ht : a ≤ t) : gp a t = 0 := by
  unfold gp
  have h0 : max t 0 = t := max_eq_left (by linarith)
  rw [h0]
  have : 1 - t / a ≤ 0 := by rw [sub_nonpos, le_div_iff₀ ha]; linarith
  rw [max_eq_right this, mul_zero]
lemma ES_scale {n : ℕ} (y : Fin n → ℝ) (hy : ∀ l, 0 ≤ y l) (i j : Fin n) (hij : j ≠ i)
    (hyi : 0 < y i) (hle : y i ≤ y j) (c : ℝ) (hc : 1 ≤ c) :
    endpointSpend (Function.update y j (c * y j)) i = c⁻¹ * endpointSpend y i := by
  have hy' : ∀ l, 0 ≤ Function.update y j (c * y j) l := by
    intro l; by_cases h : l = j
    · subst h; simp only [Function.update_self]; exact mul_nonneg (by linarith) (hy l)
    · rw [Function.update_of_ne h]; exact hy l
  have hi' : Function.update y j (c * y j) i = y i := Function.update_of_ne (Ne.symm hij) _ _
  rw [ES_eq _ i hy' (by rw [hi']; exact hyi), ES_eq y i hy hyi, hi']
  have hcongr : ∀ u : Fin n → ℝ, highestOther (Function.update y j (c * y j)) u i =
      highestOther y (Function.update u j (c * u j)) i := by
    intro u; apply hO_congr; intro l
    by_cases h : l = j
    · subst h; simp only [Function.update_self]; ring
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  simp only [hcongr]
  apply fub_scale j (fun u => gp (y i) (highestOther y u i)) ((gp_cont _).comp (hO_cont y i))
    (y i / 4)
  · intro u
    have := gp_bounds (y i) (highestOther y u i) hyi
    rw [abs_of_nonneg this.1]; exact this.2
  · intro u x hx
    apply gp_eq_zero _ _ hyi
    have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩
    have hne : (Finset.univ.erase i).Nonempty := ⟨j, hmem⟩
    unfold highestOther
    rw [dif_pos hne]
    refine le_trans ?_ (Finset.le_sup' (fun l => y l * Function.update u j x l) hmem)
    simp only [Function.update_self]
    nlinarith [hy j]
  · exact hc
lemma gp_incr (a Z w c : ℝ) (ha : 0 < a) (hZ : 0 ≤ Z) (hZw : Z ≤ w) (hwc : w ≤ c * Z) :
    gp a w - gp a Z ≤ (c - 1) * hp a Z := by
  have hw : 0 ≤ w := le_trans hZ hZw
  have hhp : 0 ≤ hp a Z := (hp_bounds a Z ha).1
  have hgZ : 0 ≤ gp a Z := (gp_bounds a Z ha).1
  have hc1 : 0 ≤ (c - 1) * Z := by linarith
  rcases le_or_gt a w with haw | haw
  · rw [gp_eq_zero a w ha haw]
    have : 0 ≤ (c - 1) * hp a Z := by
      rcases le_or_gt 0 (c - 1) with h | h
      · exact mul_nonneg h hhp
      · 
        have hZ0 : Z = 0 := by nlinarith
        simp [hp, hZ0]
    linarith
  · unfold gp hp
    rw [max_eq_left hw, max_eq_left hZ]
    have h1 : 0 ≤ 1 - w / a := by rw [sub_nonneg, div_le_one ha]; linarith
    have h1' : 0 ≤ 1 - Z / a := by rw [sub_nonneg, div_le_one ha]; linarith
    rw [max_eq_left h1, max_eq_left h1']
    have key : w * (1 - w / a) - Z * (1 - Z / a) = (w - Z) * (1 - (w + Z) / a) := by
      field_simp; ring
    rw [key]
    have h2 : (w - Z) * (1 - (w + Z) / a) ≤ (w - Z) * max (1 - 2 * Z / a) 0 := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      refine le_trans ?_ (le_max_left _ _)
      have : 2 * Z / a ≤ (w + Z) / a := div_le_div_of_nonneg_right (by linarith) ha.le
      linarith
    have h3 : (w - Z) * max (1 - 2 * Z / a) 0 ≤ ((c - 1) * Z) * max (1 - 2 * Z / a) 0 :=
      mul_le_mul_of_nonneg_right (by linarith) (le_max_right _ _)
    linarith
lemma gp_sub_hp (a t : ℝ) (ha : 0 < a) : gp a t ^ 2 / a ≤ gp a t - hp a t := by
  unfold gp hp
  set s := max t 0
  have hs : 0 ≤ s := le_max_right _ _
  rcases le_or_gt a s with h | h
  · have e1 : 1 - s / a ≤ 0 := by rw [sub_nonpos, le_div_iff₀ ha]; linarith
    have e2 : 1 - 2 * s / a ≤ 0 := by
      have : 1 ≤ 2 * s / a := by rw [le_div_iff₀ ha]; linarith
      linarith
    rw [max_eq_right e1, max_eq_right e2]; simp
  · have e1 : 0 ≤ 1 - s / a := by rw [sub_nonneg, div_le_one ha]; linarith
    rw [max_eq_left e1]
    rcases le_or_gt (1 - 2 * s / a) 0 with e2 | e2
    · rw [max_eq_right e2, mul_zero, sub_zero]
      have hg : s * (1 - s / a) ≤ a := by
        have : s * (1 - s / a) ≤ s * 1 := mul_le_mul_of_nonneg_left (by
          have : 0 ≤ s / a := by positivity
          linarith) hs
        linarith
      have hg0 : 0 ≤ s * (1 - s / a) := mul_nonneg hs e1
      rw [div_le_iff₀ ha]; nlinarith
    · rw [max_eq_left e2.le]
      have : s * (1 - s / a) - s * (1 - 2 * s / a) = s ^ 2 / a := by field_simp; ring
      rw [this]
      apply div_le_div_of_nonneg_right _ ha.le
      have hle : s * (1 - s / a) ≤ s := by
        have : 0 ≤ s / a := by positivity
        nlinarith
      have hg0 : 0 ≤ s * (1 - s / a) := mul_nonneg hs e1
      nlinarith
lemma sq_integral_le {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : Integrable f (μ1 n))
    (hf2 : Integrable (fun u => f u ^ 2) (μ1 n)) :
    (∫ u, f u ∂(μ1 n)) ^ 2 ≤ ∫ u, f u ^ 2 ∂(μ1 n) := by
  set m := ∫ u, f u ∂(μ1 n)
  have h0 : 0 ≤ ∫ u, (f u - m) ^ 2 ∂(μ1 n) := integral_nonneg (fun u => sq_nonneg _)
  have hexp : ∀ u, (f u - m) ^ 2 = f u ^ 2 + ((-2 * m) * f u + m ^ 2) := fun u => by ring
  simp only [hexp] at h0
  have hi1 : Integrable (fun u => (-2 * m) * f u) (μ1 n) := hf.const_mul _
  have hi2 : Integrable (fun u => (-2 * m) * f u + m ^ 2) (μ1 n) := hi1.add (integrable_const _)
  rw [integral_add hf2 hi2, integral_add hi1 (integrable_const _), integral_const_mul,
    integral_const] at h0
  simp only [probReal_univ, smul_eq_mul, one_mul] at h0
  nlinarith
lemma ES_scaleT_le {n : ℕ} (y : Fin n → ℝ) (hy : ∀ l, 0 ≤ y l) (i : Fin n) (hyi : 0 < y i)
    (T : Finset (Fin n)) (hiT : i ∉ T) (c : ℝ) (hc : 1 ≤ c) :
    endpointSpend (fun l => if l ∈ T then c * y l else y l) i - endpointSpend y i ≤
      (c - 1) * ∫ u, hp (y i) (highestOther y u i) ∂(μ1 n) := by
  set y' : Fin n → ℝ := fun l => if l ∈ T then c * y l else y l
  have hy'i : y' i = y i := by simp [y', hiT]
  have hy' : ∀ l, 0 ≤ y' l := by
    intro l; simp only [y']; split_ifs
    · exact mul_nonneg (by linarith) (hy l)
    · exact hy l
  rw [ES_eq y' i hy' (by rw [hy'i]; exact hyi), ES_eq y i hy hyi, hy'i, ← integral_sub, ← integral_const_mul]
  · apply integral_mono_ae
    · exact (integ_comp y' i _ (gp_cont _) (y i / 4) (fun t => by
        have := gp_bounds (y i) t hyi; rw [abs_of_nonneg this.1]; exact this.2)).sub
        (integ_comp y i _ (gp_cont _) (y i / 4) (fun t => by
        have := gp_bounds (y i) t hyi; rw [abs_of_nonneg this.1]; exact this.2))
    · exact (integ_comp y i _ (hp_cont _) (y i) (fun t => by
        have := hp_bounds (y i) t hyi; rw [abs_of_nonneg this.1]; exact this.2)).const_mul _
    · filter_upwards [ae_nonneg n] with u hu
      apply gp_incr (y i) _ _ c hyi (hO_nonneg y u i hy hu)
      · apply hO_mono; intro l; simp only [y']; split_ifs
        · nlinarith [mul_nonneg (sub_nonneg.2 hc) (mul_nonneg (hy l) (hu l))]
        · exact le_rfl
      · rw [← hO_smul y u i c (by linarith)]
        apply hO_mono; intro l; simp only [y']; split_ifs
        · exact le_rfl
        · nlinarith [mul_nonneg (sub_nonneg.2 hc) (mul_nonneg (hy l) (hu l))]
  · exact integ_comp y' i _ (gp_cont _) (y i / 4) (fun t => by
      have := gp_bounds (y i) t hyi; rw [abs_of_nonneg this.1]; exact this.2)
  · exact integ_comp y i _ (gp_cont _) (y i / 4) (fun t => by
      have := gp_bounds (y i) t hyi; rw [abs_of_nonneg this.1]; exact this.2)
lemma hp_int_le {n : ℕ} (y : Fin n → ℝ) (hy : ∀ l, 0 ≤ y l) (i : Fin n) (hyi : 0 < y i) :
    ∫ u, hp (y i) (highestOther y u i) ∂(μ1 n) ≤
      endpointSpend y i - endpointSpend y i ^ 2 / y i := by
  rw [ES_eq y i hy hyi]
  have hb : ∀ t, |gp (y i) t| ≤ y i / 4 := fun t => by
    have := gp_bounds (y i) t hyi; rw [abs_of_nonneg this.1]; exact this.2
  have ig := integ_comp y i _ (gp_cont (y i)) _ hb
  have ih := integ_comp y i _ (hp_cont (y i)) (y i) (fun t => by
    have := hp_bounds (y i) t hyi; rw [abs_of_nonneg this.1]; exact this.2)
  have ig2 := integ_comp y i (fun t => gp (y i) t ^ 2) ((gp_cont _).pow 2) ((y i / 4) ^ 2)
    (fun t => by
      have := gp_bounds (y i) t hyi
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ this.1 this.2 2)
  have hJ := sq_integral_le _ ig ig2
  have hmono : ∫ u, gp (y i) (highestOther y u i) ^ 2 / y i ∂(μ1 n) ≤
      ∫ u, (gp (y i) (highestOther y u i) - hp (y i) (highestOther y u i)) ∂(μ1 n) :=
    integral_mono (ig2.div_const _) (ig.sub ih) (fun u => gp_sub_hp _ _ hyi)
  rw [integral_sub ig ih, integral_div] at hmono
  have : (∫ u, gp (y i) (highestOther y u i) ∂(μ1 n)) ^ 2 / y i ≤
      (∫ u, gp (y i) (highestOther y u i) ^ 2 ∂(μ1 n)) / y i :=
    div_le_div_of_nonneg_right hJ hyi.le
  linarith
lemma curve_deriv {n : ℕ} (y v : Fin n → ℝ) (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hL : HasFDerivAt (fun z : Fin n → ℝ => fun i => endpointSpend z i) L y) (i : Fin n) :
    HasDerivAt (fun c : ℝ => endpointSpend (y + (c - 1) • v) i) (L v i) 1 := by
  have hγ : HasDerivAt (fun c : ℝ => y + (c - 1) • v) v 1 := by
    have := (((hasDerivAt_id (1:ℝ)).sub_const 1).smul_const v).const_add y
    simpa using this
  have hL' : HasFDerivAt (fun z : Fin n → ℝ => fun i => endpointSpend z i) L
      (y + ((1:ℝ) - 1) • v) := by simpa using hL
  have hc := hL'.comp_hasDerivAt (1:ℝ) hγ
  exact (hasDerivAt_pi.1 hc) i
lemma deriv_le_of_right (φ : ℝ → ℝ) (D K δ : ℝ) (hδ : 0 < δ) (h : HasDerivAt φ D 1)
    (hb : ∀ t, 0 < t → t < δ → φ (1 + t) - φ 1 ≤ K * t) : D ≤ K := by
  have ht := h.tendsto_slope_zero_right
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht'
  rw [smul_eq_mul, inv_mul_le_iff₀ ht'.1]
  linarith [hb t ht'.1 ht'.2]
lemma deriv_eq_of_right (φ : ℝ → ℝ) (D δ : ℝ) (hδ : 0 < δ) (h : HasDerivAt φ D 1) (g : ℝ → ℝ)
    (D' : ℝ) (hg : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds D'))
    (heq : ∀ t, 0 < t → t < δ → t⁻¹ * (φ (1 + t) - φ 1) = g t) : D = D' := by
  have ht := h.tendsto_slope_zero_right
  apply tendsto_nhds_unique ht
  apply hg.congr'
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht'
  rw [smul_eq_mul]; exact (heq t ht'.1 ht'.2).symm
end AutobidSPPE.FDB
namespace AutobidSPPE
open AutobidSPPE.FDB MeasureTheory
theorem ES_jac {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℝ) (hy : ∀ j, 0 < y j) :
    ∃ J : Matrix (Fin n) (Fin n) ℝ,
      HasFDerivAt (fun z : Fin n → ℝ => fun i => endpointSpend z i)
        (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) y ∧
      (∀ i, ∑ j, J i j * y j = endpointSpend y i) ∧
      (∀ i j, j ≠ i → y i ≤ y j → J i j * y j = - endpointSpend y i) ∧
      (∀ i, ∑ j ∈ Finset.univ.erase i, max (J i j * y j) 0 ≤
        endpointSpend y i - endpointSpend y i ^ 2 / y i) ∧
      (∀ i, ∑ j ∈ Finset.univ.erase i, |J i j| ≤ 1) ∧
      (∀ i, 0 ≤ J i i ∧ J i i ≤ 1) := by
  classical
  have hd := ES_differentiableAt y hy
  set L := fderiv ℝ (fun z : Fin n → ℝ => fun i => endpointSpend z i) y
  have hL : HasFDerivAt (fun z : Fin n → ℝ => fun i => endpointSpend z i) L y := hd.hasFDerivAt
  set J := LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) with hJdef
  have hLv : ∀ v i, L v i = ∑ j, J i j * v j := by
    intro v i
    have h1 : (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) v = J.mulVec v :=
      (LinearMap.toMatrix'_mulVec _ _).symm
    have h2 : L v = (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) v := rfl
    rw [h2, h1]; simp [Matrix.mulVec, dotProduct]
  have hy0 : ∀ l, 0 ≤ y l := fun l => (hy l).le
  refine ⟨J, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : LinearMap.toContinuousLinearMap (Matrix.toLin' J) = L := by
      rw [hJdef, Matrix.toLin'_toMatrix']; rfl
    rw [this]; exact hL
  · 
    intro i
    have hD := curve_deriv y y L hL i
    have e : ∀ c : ℝ, y + (c - 1) • y = fun l => c * y l := fun c => by
      funext l; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [← hLv]
    apply deriv_eq_of_right _ _ 1 one_pos hD (fun _ => endpointSpend y i) _ tendsto_const_nhds
    intro t ht _
    simp only [e]
    rw [ES_smul y i (hy i) (1 + t) (by linarith), ES_smul y i (hy i) 1 one_pos]
    field_simp; ring
  · 
    intro i j hji hle
    set E := endpointSpend y i
    have hD := curve_deriv y (Pi.single j (y j)) L hL i
    have hval : L (Pi.single j (y j)) i = J i j * y j := by
      rw [hLv]; simp [Pi.single_apply]
    rw [← hval]
    have e : ∀ c : ℝ, y + (c - 1) • Pi.single j (y j) = Function.update y j (c * y j) := fun c => by
      funext l
      by_cases h : l = j
      · subst h; simp; ring
      · simp [h]
    have hg : Filter.Tendsto (fun t : ℝ => -E * (1 + t)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-E)) := by
      have hc : ContinuousAt (fun t : ℝ => -E * (1 + t)⁻¹) 0 :=
        continuousAt_const.mul ((continuousAt_const.add continuousAt_id).inv₀ (by norm_num))
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    apply deriv_eq_of_right _ _ 1 one_pos hD _ _ hg
    intro t ht _
    simp only [e]
    rw [ES_scale y hy0 i j hji (hy i) hle (1 + t) (by linarith),
      ES_scale y hy0 i j hji (hy i) hle 1 le_rfl]
    field_simp; ring
  · 
    intro i
    set T := (Finset.univ.erase i).filter (fun l => 0 < J i l * y l)
    have hiT : i ∉ T := by simp [T]
    have hsum : ∑ j ∈ Finset.univ.erase i, max (J i j * y j) 0 = ∑ l ∈ T, J i l * y l := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro l _
      split_ifs with h
      · exact max_eq_left h.le
      · exact max_eq_right (not_lt.1 h)
    rw [hsum]
    set v : Fin n → ℝ := fun l => if l ∈ T then y l else 0
    have hD := curve_deriv y v L hL i
    have hval : L v i = ∑ l ∈ T, J i l * y l := by
      rw [hLv]
      simp only [v, mul_ite, mul_zero]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [← hval]
    refine le_trans (deriv_le_of_right _ _ _ 1 one_pos hD ?_) (hp_int_le y hy0 i (hy i))
    intro t ht _
    have e : y + ((1 + t) - 1) • v = fun l => if l ∈ T then (1 + t) * y l else y l := by
      funext l; simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
    have e1 : y + ((1:ℝ) - 1) • v = y := by simp
    simp only [e, e1]
    have := ES_scaleT_le y hy0 i (hy i) T hiT (1 + t) (by linarith)
    have h' : (1 + t - 1) = t := by ring
    rw [h'] at this; linarith
  · 
    intro i
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨l0, hl0⟩ := Finite.exists_min y
    set δ := y l0
    have hδ : 0 < δ := hy l0
    set v : Fin n → ℝ := fun l => if l = i then 0 else (if 0 ≤ J i l then 1 else -1)
    have hD := curve_deriv y v L hL i
    have hval : L v i = ∑ j ∈ Finset.univ.erase i, |J i j| := by
      rw [hLv, ← Finset.sum_erase _ (a := i) (by simp [v])]
      apply Finset.sum_congr rfl
      intro l hl
      have hli : l ≠ i := (Finset.mem_erase.1 hl).1
      simp only [v, if_neg hli]
      split_ifs with h
      · rw [abs_of_nonneg h, mul_one]
      · rw [abs_of_neg (not_le.1 h)]; ring
    rw [← hval]
    apply deriv_le_of_right _ _ _ δ hδ hD
    intro t ht htδ
    have hv1 : ∀ l, |v l| ≤ 1 := by
      intro l; simp only [v]; split_ifs <;> simp
    have hz : ∀ l, 0 ≤ (y + ((1 + t) - 1) • v) l := by
      intro l
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := hl0 l
      have h2 : |((1 + t) - 1) * v l| ≤ t := by
        rw [abs_mul, show (1 + t - 1) = t by ring, abs_of_pos ht]
        nlinarith [hv1 l, abs_nonneg (v l)]
      have := neg_abs_le (((1 + t) - 1) * v l)
      linarith
    have hzi : (y + ((1 + t) - 1) • v) i = y i := by simp [v]
    have hlip := ES_rival_lip (y + ((1 + t) - 1) • v) y hz hy0 i hzi
    have hnorm : ‖y + ((1 + t) - 1) • v - y‖ ≤ t := by
      rw [add_sub_cancel_left, norm_smul, show (1 + t - 1) = t by ring, Real.norm_eq_abs,
        abs_of_pos ht]
      have : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun l => by
        rw [Real.norm_eq_abs]; exact hv1 l)
      nlinarith [norm_nonneg v]
    have e1 : y + ((1:ℝ) - 1) • v = y := by simp
    simp only [e1]
    have := (abs_le.1 hlip).2
    linarith
  · 
    intro i
    have hD := curve_deriv y (Pi.single i 1) L hL i
    have hval : L (Pi.single i 1) i = J i i := by
      rw [hLv]; simp [Pi.single_apply]
    rw [← hval]
    have e : ∀ t : ℝ, y + ((1 + t) - 1) • Pi.single i 1 = Function.update y i (y i + t) := by
      intro t; funext l
      by_cases h : l = i
      · subst h; simp
      · simp [h]
    have e1 : y + ((1:ℝ) - 1) • (Pi.single i 1 : Fin n → ℝ) = Function.update y i (y i) := by simp
    have hb : ∀ t, 0 < t → 0 ≤ endpointSpend (Function.update y i (y i + t)) i -
        endpointSpend (Function.update y i (y i)) i ∧
        endpointSpend (Function.update y i (y i + t)) i -
          endpointSpend (Function.update y i (y i)) i ≤ (y i + t) - y i :=
      fun t ht => ES_own_upper y hy0 i (y i) (y i + t) (hy i).le (by linarith)
    constructor
    · have := deriv_le_of_right _ _ 0 1 one_pos hD.neg (fun t ht _ => by
        simp only [Pi.neg_apply]; rw [e, e1]; have := (hb t ht).1; linarith)
      linarith
    · apply deriv_le_of_right _ _ _ 1 one_pos hD
      intro t ht _
      simp only [e, e1]; have := (hb t ht).2; linarith
end AutobidSPPE
end


