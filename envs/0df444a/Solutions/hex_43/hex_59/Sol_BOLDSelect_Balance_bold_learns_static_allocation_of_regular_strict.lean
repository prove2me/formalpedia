-- Prove2me | solution 1 for BOLDSelect.Balance.bold_learns_static_allocation_of_regular_strict
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:42:06.899835+00:00
-- url     : https://prove2.me/submissions/43d8d538-2f15-45d5-8725-48193fbbe5ae

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_f7.hex_0a.Thm_BOLDSelect_Balance_balanceTerm_representation
import Theorems.hex_3f.hex_69.Thm_BOLDSelect_Balance_bold_learns_optimality_conditions_of_regular_strict
import Theorems.hex_8b.hex_02.Thm_BOLDSelect_Balance_bold_sample_sizes_same_order_of_regular
import Theorems.hex_75.hex_76.Thm_BOLDSelect_Balance_bold_consistency_of_regular
import Theorems.hex_f0.hex_c6.Thm_BOLDSelect_Balance_sampleMean_tendsto
import Theorems.hex_ce.hex_6a.Thm_BOLDSelect_Balance_sampleCount_sum

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

/-- The box on which the balance-term representation of the pair `(xstar, x)` is valid. -/
def gbox {M : ℕ} (μ : Fin M → ℝ) (xstar : Fin M) (l0 l1 : ℝ) (r : Fin M → ℝ) (x : Fin M) :
    Set (ℝ × ℝ × ℝ) :=
  Icc l0 l1 ×ˢ (Icc (μ xstar - r x) (μ xstar + r x) ×ˢ Icc (μ x - r x) (μ x + r x))

/-- Its interior part. -/
def gboxo {M : ℕ} (μ : Fin M → ℝ) (xstar : Fin M) (l0 l1 : ℝ) (r : Fin M → ℝ) (x : Fin M) :
    Set (ℝ × ℝ × ℝ) :=
  Ioo l0 l1 ×ˢ (Ioo (μ xstar - r x) (μ xstar + r x) ×ˢ Ioo (μ x - r x) (μ x + r x))

lemma gboxo_sub {M : ℕ} (μ : Fin M → ℝ) (xstar : Fin M) (l0 l1 : ℝ) (r : Fin M → ℝ) (x : Fin M) :
    gboxo μ xstar l0 l1 r x ⊆ gbox μ xstar l0 l1 r x :=
  prod_mono Ioo_subset_Icc_self (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

lemma gboxo_open {M : ℕ} (μ : Fin M → ℝ) (xstar : Fin M) (l0 l1 : ℝ) (r : Fin M → ℝ) (x : Fin M) :
    IsOpen (gboxo μ xstar l0 l1 r x) :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

/-- Representation data of all balance terms `(xstar, x)`, `x ≠ xstar`, on a common `λ`-box. -/
def BoxRep {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ) (xstar : Fin M) (l0 l1 : ℝ)
    (r : Fin M → ℝ) (T G : Fin M → ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∀ x, x ≠ xstar → 0 < r x ∧
    ContinuousOn (T x) (gbox μ xstar l0 l1 r x) ∧ ContinuousOn (G x) (gbox μ xstar l0 l1 r x) ∧
    (∀ p ∈ gbox μ xstar l0 l1 r x, ∀ l' ∈ Icc l0 l1, p.1 < l' →
      T x p < T x (l', p.2.1, p.2.2) ∧ G x p < G x (l', p.2.1, p.2.2)) ∧
    (∀ p ∈ gbox μ xstar l0 l1 r x, 0 ≤ T x p ∧ 0 ≤ G x p) ∧
    ∀ (N : Fin M → ℕ) (θ : Fin M → ℝ), θ xstar ∈ Icc (μ xstar - r x) (μ xstar + r x) →
      θ x ∈ Icc (μ x - r x) (μ x + r x) → (N x : ℝ) / (N xstar + N x) ∈ Icc l0 l1 →
      rateE Fam xstar (root Fam N θ xstar x) (θ xstar) / rateE Fam x (root Fam N θ xstar x) (θ x) =
        ENNReal.ofReal (T x ((N x : ℝ) / (N xstar + N x), θ xstar, θ x)) ∧
      gammaRate Fam N θ xstar x =
        ENNReal.ofReal ((N xstar : ℝ) * G x ((N x : ℝ) / (N xstar + N x), θ xstar, θ x))

lemma boxRep_exists {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA2 : Assumption2 Fam a b)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (l0 l1 : ℝ) (hl0 : 0 < l0) (hl1 : l1 < 1) :
    ∃ (r : Fin M → ℝ) (T G : Fin M → ℝ × ℝ × ℝ → ℝ), BoxRep Fam μ xstar l0 l1 r T G := by
  have h : ∀ x, ∃ r : ℝ, ∃ T G : ℝ × ℝ × ℝ → ℝ, x ≠ xstar → 0 < r ∧
      ContinuousOn T (Icc l0 l1 ×ˢ (Icc (μ xstar - r) (μ xstar + r) ×ˢ Icc (μ x - r) (μ x + r))) ∧
      ContinuousOn G (Icc l0 l1 ×ˢ (Icc (μ xstar - r) (μ xstar + r) ×ˢ Icc (μ x - r) (μ x + r))) ∧
      (∀ p ∈ Icc l0 l1 ×ˢ (Icc (μ xstar - r) (μ xstar + r) ×ˢ Icc (μ x - r) (μ x + r)),
        ∀ l' ∈ Icc l0 l1, p.1 < l' → T p < T (l', p.2.1, p.2.2) ∧ G p < G (l', p.2.1, p.2.2)) ∧
      (∀ p ∈ Icc l0 l1 ×ˢ (Icc (μ xstar - r) (μ xstar + r) ×ˢ Icc (μ x - r) (μ x + r)),
        0 ≤ T p ∧ 0 ≤ G p) ∧
      ∀ (N : Fin M → ℕ) (θ : Fin M → ℝ), θ xstar ∈ Icc (μ xstar - r) (μ xstar + r) →
        θ x ∈ Icc (μ x - r) (μ x + r) → (N x : ℝ) / (N xstar + N x) ∈ Icc l0 l1 →
        rateE Fam xstar (root Fam N θ xstar x) (θ xstar) /
            rateE Fam x (root Fam N θ xstar x) (θ x) =
          ENNReal.ofReal (T ((N x : ℝ) / (N xstar + N x), θ xstar, θ x)) ∧
        gammaRate Fam N θ xstar x =
          ENNReal.ofReal ((N xstar : ℝ) * G ((N x : ℝ) / (N xstar + N x), θ xstar, θ x)) := by
    intro x
    by_cases hx : x = xstar
    · exact ⟨1, 0, 0, fun h => absurd hx h⟩
    obtain ⟨r, hr, T, G, h1, h2, h3, h4, h5⟩ := balanceTerm_representation Fam hFam μ Θ a b hΘ hA2
      hS xstar x (hxstar x hx) (hH xstar).2 (hH x).2 l0 l1 hl0 hl1
    exact ⟨r, T, G, fun _ => ⟨hr, h1, h2, h3, h4, h5⟩⟩
  choose r T G hrep using h
  exact ⟨r, T, G, hrep⟩

/-- The `λ`-coordinate of an allocation for the pair `(xstar, x)`. -/
noncomputable def glam {M : ℕ} (xstar x : Fin M) (p : Fin M → ℝ) : ℝ := p x / (p xstar + p x)

/-- The point of the box corresponding to an allocation `q` at the true means. -/
noncomputable def gpt {M : ℕ} (μ : Fin M → ℝ) (xstar x : Fin M) (q : Fin M → ℝ) : ℝ × ℝ × ℝ :=
  (glam xstar x q, μ xstar, μ x)

lemma gpt_mem {M : ℕ} (μ : Fin M → ℝ) (xstar : Fin M) (l0 l1 : ℝ) (r : Fin M → ℝ) (x : Fin M)
    (hr : 0 < r x) (q : Fin M → ℝ) (hq : glam xstar x q ∈ Ioo l0 l1) :
    gpt μ xstar x q ∈ gboxo μ xstar l0 l1 r x :=
  ⟨hq, ⟨by simp only [gpt]; linarith, by simp only [gpt]; linarith⟩,
    ⟨by simp only [gpt]; linarith, by simp only [gpt]; linarith⟩⟩

/-- Convergence of the BOLD statistics along a sequence whose proportions converge to `q`. -/
lemma gconv {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ) (xstar : Fin M)
    (l0 l1 : ℝ) (r : Fin M → ℝ) (T G : Fin M → ℝ × ℝ × ℝ → ℝ)
    (hB : BoxRep Fam μ xstar l0 l1 r T G)
    (q : Fin M → ℝ) (hq : ∀ x, 0 < q x) (hin : ∀ x, x ≠ xstar → glam xstar x q ∈ Ioo l0 l1)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (s : ℕ → ℝ) (hs : ∀ᶠ m in atTop, 0 < s m)
    (hN : ∀ x, Tendsto (fun m => (N m x : ℝ) / s m) atTop (𝓝 (q x)))
    (hθ : ∀ x, Tendsto (fun m => θ m x) atTop (𝓝 (μ x))) :
    Tendsto (fun m => balanceSum Fam (N m) (θ m) xstar) atTop
        (𝓝 (ENNReal.ofReal (∑ x ∈ Finset.univ.erase xstar, T x (gpt μ xstar x q)))) ∧
      ∀ y z, y ≠ xstar → z ≠ xstar →
        Tendsto (fun m => gammaRate Fam (N m) (θ m) xstar y / gammaRate Fam (N m) (θ m) xstar z)
          atTop (𝓝 (ENNReal.ofReal (G y (gpt μ xstar y q) / G z (gpt μ xstar z q)))) := by
  -- the λ-coordinates converge
  have hlam : ∀ x, Tendsto (fun m => (N m x : ℝ) / (N m xstar + N m x)) atTop
      (𝓝 (glam xstar x q)) := by
    intro x
    have h := (hN x).div ((hN xstar).add (hN x)) (by linarith [hq x, hq xstar])
    refine h.congr' ?_
    filter_upwards [hs] with m hm
    simp only [Pi.div_apply, Pi.add_apply]
    rw [← add_div, div_div_div_cancel_right₀ hm.ne']
  set tr : Fin M → ℕ → ℝ × ℝ × ℝ := fun x m =>
    ((N m x : ℝ) / (N m xstar + N m x), θ m xstar, θ m x) with htr
  have htrt : ∀ x, Tendsto (tr x) atTop (𝓝 (gpt μ xstar x q)) := fun x =>
    (hlam x).prodMk_nhds ((hθ xstar).prodMk_nhds (hθ x))
  have hev : ∀ x, x ≠ xstar → ∀ᶠ m in atTop, tr x m ∈ gboxo μ xstar l0 l1 r x := fun x hx =>
    htrt x ((gboxo_open μ xstar l0 l1 r x).mem_nhds
      (gpt_mem μ xstar l0 l1 r x (hB x hx).1 q (hin x hx)))
  have hcT : ∀ x, x ≠ xstar → ContinuousAt (T x) (gpt μ xstar x q) := fun x hx =>
    (hB x hx).2.1.continuousAt (mem_of_superset ((gboxo_open μ xstar l0 l1 r x).mem_nhds
      (gpt_mem μ xstar l0 l1 r x (hB x hx).1 q (hin x hx))) (gboxo_sub μ xstar l0 l1 r x))
  have hcG : ∀ x, x ≠ xstar → ContinuousAt (G x) (gpt μ xstar x q) := fun x hx =>
    (hB x hx).2.2.1.continuousAt (mem_of_superset ((gboxo_open μ xstar l0 l1 r x).mem_nhds
      (gpt_mem μ xstar l0 l1 r x (hB x hx).1 q (hin x hx))) (gboxo_sub μ xstar l0 l1 r x))
  have hall : ∀ᶠ m in atTop, ∀ x, x ≠ xstar → tr x m ∈ gboxo μ xstar l0 l1 r x := by
    rw [eventually_all]; intro x
    by_cases hx : x = xstar
    · exact Eventually.of_forall fun _ h => absurd hx h
    · exact (hev x hx).mono fun m hm _ => hm
  -- the representation applies eventually
  have hrep : ∀ᶠ m in atTop, ∀ x, x ≠ xstar →
      rateE Fam xstar (root Fam (N m) (θ m) xstar x) (θ m xstar) /
          rateE Fam x (root Fam (N m) (θ m) xstar x) (θ m x) = ENNReal.ofReal (T x (tr x m)) ∧
        gammaRate Fam (N m) (θ m) xstar x = ENNReal.ofReal ((N m xstar : ℝ) * G x (tr x m)) := by
    filter_upwards [hall] with m hm x hx
    obtain ⟨h1, h2, h3⟩ := gboxo_sub μ xstar l0 l1 r x (hm x hx)
    exact (hB x hx).2.2.2.2.2 (N m) (θ m) h2 h3 h1
  constructor
  · have hlim : Tendsto (fun m => ENNReal.ofReal (∑ x ∈ Finset.univ.erase xstar, T x (tr x m)))
        atTop (𝓝 (ENNReal.ofReal (∑ x ∈ Finset.univ.erase xstar, T x (gpt μ xstar x q)))) :=
      ENNReal.tendsto_ofReal (tendsto_finsetSum _ fun x hx =>
        (hcT x (Finset.ne_of_mem_erase hx)).tendsto.comp (htrt x))
    refine hlim.congr' ?_
    filter_upwards [hrep, hall] with m hm hm2
    unfold balanceSum
    rw [ENNReal.ofReal_sum_of_nonneg (fun x hx => ((hB x (Finset.ne_of_mem_erase hx)).2.2.2.2.1
      _ (gboxo_sub μ xstar l0 l1 r x (hm2 x (Finset.ne_of_mem_erase hx)))).1)]
    exact Finset.sum_congr rfl fun x hx => (hm x (Finset.ne_of_mem_erase hx)).1.symm
  · intro y z hy hz
    have hGpos : ∀ x, x ≠ xstar → ∀ p ∈ gboxo μ xstar l0 l1 r x, 0 < G x p := by
      intro x hx p hp
      have hpo := hp
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
      have hmem : ((l0, p.2.1, p.2.2) : ℝ × ℝ × ℝ) ∈ gbox μ xstar l0 l1 r x :=
        ⟨⟨le_rfl, by linarith⟩, Ioo_subset_Icc_self h3, Ioo_subset_Icc_self h4⟩
      have := ((hB x hx).2.2.2.1 _ hmem p.1 ⟨h1.le, h2.le⟩ h1).2
      have h0 := ((hB x hx).2.2.2.2.1 _ hmem).2
      simp only at this
      linarith
    have hNpos : ∀ᶠ m in atTop, (0 : ℝ) < N m xstar := by
      filter_upwards [(hN xstar).eventually (eventually_gt_nhds (hq xstar)), hs] with m hm hsm
      exact (div_pos_iff_of_pos_right hsm).1 hm
    have hlim : Tendsto (fun m => ENNReal.ofReal (G y (tr y m) / G z (tr z m))) atTop
        (𝓝 (ENNReal.ofReal (G y (gpt μ xstar y q) / G z (gpt μ xstar z q)))) :=
      ENNReal.tendsto_ofReal (((hcG y hy).tendsto.comp (htrt y)).div
        ((hcG z hz).tendsto.comp (htrt z))
        (hGpos z hz _ (gpt_mem μ xstar l0 l1 r z (hB z hz).1 q (hin z hz))).ne')
    refine hlim.congr' ?_
    filter_upwards [hrep, hall, hNpos] with m hm hm2 hm3
    rw [(hm y hy).2, (hm z hz).2, ENNReal.ofReal_mul hm3.le, ENNReal.ofReal_mul hm3.le,
      ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.2 hm3).ne' ENNReal.ofReal_ne_top,
      ENNReal.ofReal_div_of_pos (hGpos z hz _ (hm2 z hz))]

/-- An allocation of total mass `1` is determined by its `λ`-coordinates. -/
lemma glam_inj {M : ℕ} (xstar : Fin M) (q q' : Fin M → ℝ) (hq : ∀ x, 0 < q x)
    (hq' : ∀ x, 0 < q' x) (hs : ∑ x, q x = 1) (hs' : ∑ x, q' x = 1)
    (h : ∀ x, x ≠ xstar → glam xstar x q = glam xstar x q') : q = q' := by
  have hcross : ∀ x, q x * q' xstar = q' x * q xstar := by
    intro x
    by_cases hx : x = xstar
    · subst hx; ring
    have := h x hx
    unfold glam at this
    rw [div_eq_div_iff (by linarith [hq x, hq xstar]) (by linarith [hq' x, hq' xstar])] at this
    linarith
  have hstar : q' xstar = q xstar := by
    have e1 : q' xstar = ∑ x, q x * q' xstar := by rw [← Finset.sum_mul, hs, one_mul]
    have e2 : ∑ x, q x * q' xstar = ∑ x, q xstar * q' x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hcross x]; ring
    rw [e1, e2, ← Finset.mul_sum, hs', mul_one]
  funext x
  have := hcross x
  rw [hstar] at this
  exact mul_right_cancel₀ (hq xstar).ne' this

/-- Uniqueness of the solution of the limit system on a box. -/
lemma gbox_unique {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ) (xstar : Fin M)
    (l0 l1 : ℝ) (r : Fin M → ℝ) (T G : Fin M → ℝ × ℝ × ℝ → ℝ)
    (hB : BoxRep Fam μ xstar l0 l1 r T G) (hne : ∃ x, x ≠ xstar)
    (q q' : Fin M → ℝ) (hq : ∀ x, 0 < q x) (hq' : ∀ x, 0 < q' x)
    (hs : ∑ x, q x = 1) (hs' : ∑ x, q' x = 1)
    (hin : ∀ x, x ≠ xstar → glam xstar x q ∈ Ioo l0 l1)
    (hin' : ∀ x, x ≠ xstar → glam xstar x q' ∈ Ioo l0 l1)
    (hT : ∑ x ∈ Finset.univ.erase xstar, T x (gpt μ xstar x q) = 1)
    (hT' : ∑ x ∈ Finset.univ.erase xstar, T x (gpt μ xstar x q') = 1)
    (hG : ∀ y z, y ≠ xstar → z ≠ xstar → G y (gpt μ xstar y q) = G z (gpt μ xstar z q))
    (hG' : ∀ y z, y ≠ xstar → z ≠ xstar → G y (gpt μ xstar y q') = G z (gpt μ xstar z q')) :
    q = q' := by
  obtain ⟨y0, hy0⟩ := hne
  -- strict monotonicity in λ at the true means
  have hmono : ∀ x, x ≠ xstar → ∀ (p p' : Fin M → ℝ), glam xstar x p ∈ Ioo l0 l1 →
      glam xstar x p' ∈ Ioo l0 l1 → glam xstar x p < glam xstar x p' →
      T x (gpt μ xstar x p) < T x (gpt μ xstar x p') ∧
        G x (gpt μ xstar x p) < G x (gpt μ xstar x p') := by
    intro x hx p p' hp hp' hlt
    exact (hB x hx).2.2.2.1 _ (gboxo_sub μ xstar l0 l1 r x
      (gpt_mem μ xstar l0 l1 r x (hB x hx).1 p hp)) _ (Ioo_subset_Icc_self hp') hlt
  have key : ∀ (p p' : Fin M → ℝ),
      (∀ x, x ≠ xstar → glam xstar x p ∈ Ioo l0 l1) →
      (∀ x, x ≠ xstar → glam xstar x p' ∈ Ioo l0 l1) →
      ∑ x ∈ Finset.univ.erase xstar, T x (gpt μ xstar x p) = 1 →
      ∑ x ∈ Finset.univ.erase xstar, T x (gpt μ xstar x p') = 1 →
      (∀ y z, y ≠ xstar → z ≠ xstar → G y (gpt μ xstar y p) = G z (gpt μ xstar z p)) →
      (∀ y z, y ≠ xstar → z ≠ xstar → G y (gpt μ xstar y p') = G z (gpt μ xstar z p')) →
      G y0 (gpt μ xstar y0 p) ≤ G y0 (gpt μ xstar y0 p') →
      ∀ x, x ≠ xstar → glam xstar x p = glam xstar x p' := by
    intro p p' hp hp' hTp hTp' hGp hGp' hle
    have hle' : ∀ x, x ≠ xstar → glam xstar x p ≤ glam xstar x p' := by
      intro x hx
      by_contra hc
      push Not at hc
      have h1 := (hmono x hx p' p (hp' x hx) (hp x hx) hc).2
      rw [hGp x y0 hx hy0, hGp' x y0 hx hy0] at h1
      linarith
    by_contra hc
    push Not at hc
    obtain ⟨x0, hx0, hne0⟩ := hc
    have hlt : ∑ x ∈ Finset.univ.erase xstar, T x (gpt μ xstar x p) <
        ∑ x ∈ Finset.univ.erase xstar, T x (gpt μ xstar x p') := by
      refine Finset.sum_lt_sum (fun x hx => ?_) ⟨x0, Finset.mem_erase.2 ⟨hx0, mem_univ _⟩,
        (hmono x0 hx0 p p' (hp x0 hx0) (hp' x0 hx0) (lt_of_le_of_ne (hle' x0 hx0) hne0)).1⟩
      have hxs := Finset.ne_of_mem_erase hx
      rcases (hle' x hxs).lt_or_eq with h | h
      · exact (hmono x hxs p p' (hp x hxs) (hp' x hxs) h).1.le
      · have : gpt μ xstar x p = gpt μ xstar x p' := by simp only [gpt, h]
        rw [this]
    rw [hTp, hTp'] at hlt
    exact lt_irrefl _ hlt
  apply glam_inj xstar q q' hq hq' hs hs'
  rcases le_total (G y0 (gpt μ xstar y0 q)) (G y0 (gpt μ xstar y0 q')) with h | h
  · exact key q q' hin hin' hT hT' hG hG' h
  · exact fun x hx => (key q' q hin' hin hT' hT hG' hG h x hx).symm

lemma gG_pos {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ) (xstar : Fin M)
    (l0 l1 : ℝ) (r : Fin M → ℝ) (T G : Fin M → ℝ × ℝ × ℝ → ℝ)
    (hB : BoxRep Fam μ xstar l0 l1 r T G) (x : Fin M) (hx : x ≠ xstar) (q : Fin M → ℝ)
    (hq : glam xstar x q ∈ Ioo l0 l1) : 0 < G x (gpt μ xstar x q) := by
  have hp := gpt_mem μ xstar l0 l1 r x (hB x hx).1 q hq
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  have hmem : ((l0, (gpt μ xstar x q).2.1, (gpt μ xstar x q).2.2) : ℝ × ℝ × ℝ) ∈
      gbox μ xstar l0 l1 r x :=
    ⟨⟨le_rfl, by linarith⟩, Ioo_subset_Icc_self h3, Ioo_subset_Icc_self h4⟩
  have := ((hB x hx).2.2.2.1 _ hmem (gpt μ xstar x q).1 ⟨h1.le, h2.le⟩ h1).2
  have h0 := ((hB x hx).2.2.2.2.1 _ hmem).2
  simp only at this
  linarith

lemma glam_mem {M : ℕ} (xstar x : Fin M) (q : Fin M → ℝ) (hq : ∀ x, 0 < q x) :
    0 < glam xstar x q ∧ glam xstar x q < 1 := by
  unfold glam
  have h1 := hq x; have h2 := hq xstar
  refine ⟨div_pos h1 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- Two sequences along which the BOLD statistics tend to `1` have the same limiting
proportions. -/
lemma gkey {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA2 : Assumption2 Fam a b)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x)) (hne : ∃ x, x ≠ xstar)
    (N1 N2 : ℕ → Fin M → ℕ) (θ1 θ2 : ℕ → Fin M → ℝ) (s1 s2 : ℕ → ℝ)
    (hs1 : ∀ᶠ m in atTop, 0 < s1 m) (hs2 : ∀ᶠ m in atTop, 0 < s2 m)
    (q1 q2 : Fin M → ℝ) (hq1 : ∀ x, 0 < q1 x) (hq2 : ∀ x, 0 < q2 x)
    (hsum1 : ∑ x, q1 x = 1) (hsum2 : ∑ x, q2 x = 1)
    (hN1 : ∀ x, Tendsto (fun m => (N1 m x : ℝ) / s1 m) atTop (𝓝 (q1 x)))
    (hN2 : ∀ x, Tendsto (fun m => (N2 m x : ℝ) / s2 m) atTop (𝓝 (q2 x)))
    (hθ1 : ∀ x, Tendsto (fun m => θ1 m x) atTop (𝓝 (μ x)))
    (hθ2 : ∀ x, Tendsto (fun m => θ2 m x) atTop (𝓝 (μ x)))
    (hb1 : Tendsto (fun m => balanceSum Fam (N1 m) (θ1 m) xstar) atTop (𝓝 1))
    (hb2 : Tendsto (fun m => balanceSum Fam (N2 m) (θ2 m) xstar) atTop (𝓝 1))
    (hr1 : ∀ y z, y ≠ xstar → z ≠ xstar → Tendsto (fun m =>
      gammaRate Fam (N1 m) (θ1 m) xstar y / gammaRate Fam (N1 m) (θ1 m) xstar z) atTop (𝓝 1))
    (hr2 : ∀ y z, y ≠ xstar → z ≠ xstar → Tendsto (fun m =>
      gammaRate Fam (N2 m) (θ2 m) xstar y / gammaRate Fam (N2 m) (θ2 m) xstar z) atTop (𝓝 1)) :
    q1 = q2 := by
  -- a common box containing both λ-vectors in its interior
  set f : Fin M → ℝ := fun x => min (glam xstar x q1) (glam xstar x q2) with hf
  set g : Fin M → ℝ := fun x => max (glam xstar x q1) (glam xstar x q2) with hg
  have hne' : (Finset.univ : Finset (Fin M)).Nonempty := ⟨xstar, mem_univ _⟩
  set m0 := Finset.univ.inf' hne' f with hm0
  set m1 := Finset.univ.sup' hne' g with hm1
  have hm0pos : 0 < m0 := (Finset.lt_inf'_iff hne').2 fun x _ =>
    lt_min (glam_mem xstar x q1 hq1).1 (glam_mem xstar x q2 hq2).1
  have hm1lt : m1 < 1 := (Finset.sup'_lt_iff hne').2 fun x _ =>
    max_lt (glam_mem xstar x q1 hq1).2 (glam_mem xstar x q2 hq2).2
  have hin : ∀ (q : Fin M → ℝ), (q = q1 ∨ q = q2) → ∀ x, x ≠ xstar →
      glam xstar x q ∈ Ioo (m0 / 2) ((m1 + 1) / 2) := by
    intro q hq x _
    have h0 : m0 ≤ f x := Finset.inf'_le _ (mem_univ x)
    have h1 : g x ≤ m1 := Finset.le_sup' _ (mem_univ x)
    have a1 : f x ≤ glam xstar x q := by
      rcases hq with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
    have a2 : glam xstar x q ≤ g x := by
      rcases hq with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact ⟨by linarith, by linarith⟩
  obtain ⟨r, T, G, hB⟩ := boxRep_exists Fam hFam μ Θ a b hΘ hA2 hS xstar hxstar hH
    (m0 / 2) ((m1 + 1) / 2) (by linarith) (by linarith)
  have hsys : ∀ (q : Fin M → ℝ), (q = q1 ∨ q = q2) → ∀ (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ)
      (s : ℕ → ℝ), (∀ᶠ m in atTop, 0 < s m) → (∀ x, 0 < q x) →
      (∀ x, Tendsto (fun m => (N m x : ℝ) / s m) atTop (𝓝 (q x))) →
      (∀ x, Tendsto (fun m => θ m x) atTop (𝓝 (μ x))) →
      Tendsto (fun m => balanceSum Fam (N m) (θ m) xstar) atTop (𝓝 1) →
      (∀ y z, y ≠ xstar → z ≠ xstar → Tendsto (fun m =>
        gammaRate Fam (N m) (θ m) xstar y / gammaRate Fam (N m) (θ m) xstar z) atTop (𝓝 1)) →
      ∑ x ∈ Finset.univ.erase xstar, T x (gpt μ xstar x q) = 1 ∧
        ∀ y z, y ≠ xstar → z ≠ xstar → G y (gpt μ xstar y q) = G z (gpt μ xstar z q) := by
    intro q hqq N θ s hs hq hN hθ hb hr
    obtain ⟨c1, c2⟩ := gconv Fam μ xstar _ _ r T G hB q hq (hin q hqq) N θ s hs hN hθ
    have hsum_nonneg : 0 ≤ ∑ x ∈ Finset.univ.erase xstar, T x (gpt μ xstar x q) :=
      Finset.sum_nonneg fun x hx => ((hB x (Finset.ne_of_mem_erase hx)).2.2.2.2.1 _
        (gboxo_sub μ xstar _ _ r x (gpt_mem μ xstar _ _ r x (hB x (Finset.ne_of_mem_erase hx)).1 q
          (hin q hqq x (Finset.ne_of_mem_erase hx))))).1
    refine ⟨?_, fun y z hy hz => ?_⟩
    · have := tendsto_nhds_unique c1 hb
      exact (ENNReal.ofReal_eq_one.1 this)
    · have := tendsto_nhds_unique (c2 y z hy hz) (hr y z hy hz)
      have hz0 := gG_pos Fam μ xstar _ _ r T G hB z hz q (hin q hqq z hz)
      exact (div_eq_one_iff_eq hz0.ne').1 (ENNReal.ofReal_eq_one.1 this)
  obtain ⟨hT1, hG1⟩ := hsys q1 (Or.inl rfl) N1 θ1 s1 hs1 hq1 hN1 hθ1 hb1 hr1
  obtain ⟨hT2, hG2⟩ := hsys q2 (Or.inr rfl) N2 θ2 s2 hs2 hq2 hN2 hθ2 hb2 hr2
  exact gbox_unique Fam μ xstar _ _ r T G hB hne q1 q2 hq1 hq2 hsum1 hsum2
    (hin q1 (Or.inl rfl)) (hin q2 (Or.inr rfl)) hT1 hT2 hG1 hG2

/-- Pathwise: the proportions converge when the statistics converge to `1`. -/
lemma gpath {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA2 : Assumption2 Fam a b)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x)) (hne : ∃ x, x ≠ xstar)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (hsum : ∀ n, ∑ x, N n x = n)
    (c : Fin M → ℝ) (hc : ∀ x, 0 < c x) (hlow : ∀ᶠ n in atTop, ∀ x, c x * n ≤ N n x)
    (hθ : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (μ x)))
    (hb : Tendsto (fun n => balanceSum Fam (N n) (θ n) xstar) atTop (𝓝 1))
    (hr : ∀ y z, y ≠ xstar → z ≠ xstar → Tendsto (fun n =>
      gammaRate Fam (N n) (θ n) xstar y / gammaRate Fam (N n) (θ n) xstar z) atTop (𝓝 1)) :
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      Tendsto (fun n => fun x => (N n x : ℝ) / n) atTop (𝓝 α) := by
  set p : ℕ → Fin M → ℝ := fun n => fun x => (N n x : ℝ) / n with hp
  set K : Set (Fin M → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ n, p n ∈ K := fun n => by
    intro x _
    have hle : N n x ≤ n := by
      have := single_le_sum (f := fun y => N n y) (fun _ _ => Nat.zero_le _) (mem_univ x)
      rwa [hsum n] at this
    refine ⟨by simp only [hp]; positivity, ?_⟩
    simp only [hp]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast hle
  have hsub : ∀ q, MapClusterPt q atTop p →
      ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧ Tendsto (fun k => p (ψ k)) atTop (𝓝 q) := by
    intro q hq
    obtain ⟨ψ, hψ, h⟩ := hq.tendsto_subseq
    exact ⟨ψ, hψ.tendsto_atTop, h⟩
  have hprop : ∀ q, MapClusterPt q atTop p → (∀ x, 0 < q x) ∧ ∑ x, q x = 1 := by
    intro q hq
    obtain ⟨ψ, hψt, hψq⟩ := hsub q hq
    have hcoord : ∀ x, Tendsto (fun k => p (ψ k) x) atTop (𝓝 (q x)) := fun x =>
      (continuous_apply x).continuousAt.tendsto.comp hψq
    have hlowk : ∀ x, ∀ᶠ k in atTop, c x ≤ p (ψ k) x := by
      intro x
      have h1 := hψt.eventually hlow
      have h2 := hψt.eventually (eventually_gt_atTop 0)
      filter_upwards [h1, h2] with k hk hk0
      simp only [hp]
      rw [le_div_iff₀ (by exact_mod_cast hk0)]
      exact hk x
    have hqpos : ∀ x, 0 < q x := fun x =>
      lt_of_lt_of_le (hc x) (ge_of_tendsto (hcoord x) (hlowk x))
    have hsum1 : ∀ᶠ k in atTop, ∑ x, p (ψ k) x = 1 := by
      filter_upwards [hψt.eventually (eventually_gt_atTop 0)] with k hk0
      simp only [hp]
      rw [← sum_div, div_eq_one_iff_eq (by exact_mod_cast hk0.ne')]
      exact_mod_cast hsum (ψ k)
    have hsumt : Tendsto (fun k => ∑ x, p (ψ k) x) atTop (𝓝 (∑ x, q x)) :=
      tendsto_finsetSum _ fun x _ => hcoord x
    exact ⟨hqpos, tendsto_nhds_unique hsumt
      (tendsto_const_nhds.congr' (hsum1.mono fun k hk => hk.symm))⟩
  have huniq : ∀ q q', MapClusterPt q atTop p → MapClusterPt q' atTop p → q = q' := by
    intro q q' hq hq'
    obtain ⟨ψ, hψt, hψq⟩ := hsub q hq
    obtain ⟨ψ', hψt', hψq'⟩ := hsub q' hq'
    exact gkey Fam hFam μ Θ a b hΘ hA2 hS xstar hxstar hH hne
      (fun k => N (ψ k)) (fun k => N (ψ' k)) (fun k => θ (ψ k)) (fun k => θ (ψ' k))
      (fun k => (ψ k : ℝ)) (fun k => (ψ' k : ℝ))
      ((hψt.eventually (eventually_gt_atTop 0)).mono fun k hk => by exact_mod_cast hk)
      ((hψt'.eventually (eventually_gt_atTop 0)).mono fun k hk => by exact_mod_cast hk)
      q q' (hprop q hq).1 (hprop q' hq').1 (hprop q hq).2 (hprop q' hq').2
      (fun x => (continuous_apply x).continuousAt.tendsto.comp hψq)
      (fun x => (continuous_apply x).continuousAt.tendsto.comp hψq')
      (fun x => (hθ x).comp hψt) (fun x => (hθ x).comp hψt')
      (hb.comp hψt) (hb.comp hψt')
      (fun y z hy hz => (hr y z hy hz).comp hψt) (fun y z hy hz => (hr y z hy hz).comp hψt')
  obtain ⟨q0, -, hq0⟩ := hKc.exists_mapClusterPt (f := atTop) (u := p) (by
      rw [map_le_iff_le_comap, ← tendsto_iff_comap]
      exact tendsto_principal.2 (Eventually.of_forall hmem))
  refine ⟨q0, (hprop q0 hq0).1, (hprop q0 hq0).2,
    hKc.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem) ?_⟩
  intro q _ hq
  exact huniq q q0 hq hq0

lemma alloc_lower6 {M : ℕ} (N : ℕ → Fin M → ℕ) (hsum : ∀ n, ∑ x, N n x = n)
    (hpos : ∀ᶠ n in atTop, ∀ x, 1 ≤ N n x)
    (hord : ∀ x y, limsup (fun n => (N n x : ℝ≥0∞) / (N n y : ℝ≥0∞)) atTop < ⊤) :
    ∃ c : Fin M → ℝ, (∀ x, 0 < c x) ∧ ∀ᶠ n in atTop, ∀ x, c x * n ≤ N n x := by
  have hC : ∀ y x, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, (N n y : ℝ) ≤ C * N n x := by
    intro y x
    obtain ⟨b, hb1, hb2⟩ := exists_between (hord y x)
    have hev : ∀ᶠ n in atTop, (N n y : ℝ≥0∞) / (N n x : ℝ≥0∞) < b :=
      eventually_lt_of_limsup_lt hb1
    refine ⟨b.toReal, ENNReal.toReal_nonneg, ?_⟩
    filter_upwards [hev, hpos] with n hn hn1
    have hx0 : (N n x : ℝ≥0∞) ≠ 0 := by
      have := hn1 x; exact_mod_cast (by omega : N n x ≠ 0)
    have h1 : (N n y : ℝ≥0∞) < b * N n x :=
      (ENNReal.div_lt_iff (Or.inl hx0) (Or.inl (ENNReal.natCast_ne_top _))).1 hn
    have h2 : (N n y : ℝ≥0∞) ≤ ENNReal.ofReal (b.toReal * N n x) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb2.ne,
        ENNReal.ofReal_natCast]
      exact h1.le
    have h3 := (ENNReal.le_ofReal_iff_toReal_le (ENNReal.natCast_ne_top _)
      (by positivity)).1 h2
    simpa using h3
  choose C hC0 hCev using hC
  refine ⟨fun x => 1 / (∑ y, C y x + 1), fun x => by
    have : 0 ≤ ∑ y, C y x := sum_nonneg fun y _ => hC0 y x
    positivity, ?_⟩
  have hall : ∀ᶠ n in atTop, ∀ y x, (N n y : ℝ) ≤ C y x * N n x := by
    rw [eventually_all]; intro y; rw [eventually_all]; intro x; exact hCev y x
  filter_upwards [hall] with n hn x
  have hK : 0 < ∑ y, C y x + 1 := by
    have : 0 ≤ ∑ y, C y x := sum_nonneg fun y _ => hC0 y x
    linarith
  have hn' : (n : ℝ) ≤ (∑ y, C y x + 1) * N n x := by
    have e : (n : ℝ) = ∑ y, (N n y : ℝ) := by exact_mod_cast (hsum n).symm
    rw [e, add_mul, one_mul, sum_mul]
    have := sum_le_sum fun y (_ : y ∈ Finset.univ) => hn y x
    have h0 : (0 : ℝ) ≤ N n x := Nat.cast_nonneg _
    linarith
  rw [one_div, inv_mul_le_iff₀ hK]
  linarith

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hReg : ∀ x, ∀ q ∈ Θ x, ∃ ρ > 0, ∃ κ > 0, ∃ L : ℝ, ∀ θ v : ℝ, |θ - q| < ρ → |v - q| < ρ →
      κ * |v - θ| ≤ |rateD Fam x v θ| ∧ |rateD Fam x v θ| ≤ L * |v - θ|)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      ∀ᵐ ω ∂P, ∀ x : Fin M,
        Tendsto (fun n => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 (α x)) := by
  have hne : ∃ x, x ≠ xstar := by
    by_contra h
    push Not at h
    have : (⟨0, by omega⟩ : Fin M) = ⟨1, by omega⟩ := (h _).trans (h _).symm
    simp at this
  have hmain := bold_learns_optimality_conditions_of_regular_strict hM P Fam hFam μ hμ xstar hxstar
    a b hH Θ hΘ hA1 hA2 hA3 hReg hS W hW θ0 hθ0 X hX
  have hord := bold_sample_sizes_same_order_of_regular hM P Fam hFam μ hμ a b hH Θ hΘ hA1 hA2 hA3
    hReg W hW θ0 hθ0 X hX
  have hcons := bold_consistency_of_regular hM P Fam hFam μ hμ a b hH Θ hΘ hA1 hA2 hA3
    hReg W hW θ0 hθ0 X hX
  have hμΘ : ∀ x, μ x ∈ Θ x := fun x =>
    (hΘ.1 x).2.2.1 ⟨(hH x).2.1.le, (hH x).2.2.le⟩
  have hslln : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, W x j ω) / (k : ℝ))
      atTop (𝓝 (μ x)) := by
    rw [ae_all_iff]; intro x
    have hint : Integrable (W x 0) P := by
      have h1 : Integrable id (P.map (W x 0)) := by
        rw [hW.law x 0]
        exact (hΘ.2.1 x (μ x) (hμΘ x)).1
      exact (integrable_map_measure aestronglyMeasurable_id
        (hW.meas x 0).aemeasurable).1 h1
    have hindep : Pairwise (Function.onFun (fun f g => IndepFun f g P) (fun k => W x k)) := by
      intro i j hij
      have := hW.indep.indepFun (i := (x, i)) (j := (x, j)) (by simpa using hij)
      exact this
    have hident : ∀ i, IdentDistrib (W x i) (W x 0) P P := fun i =>
      { aemeasurable_fst := (hW.meas x i).aemeasurable
        aemeasurable_snd := (hW.meas x 0).aemeasurable
        map_eq := by rw [hW.law x i, hW.law x 0] }
    have hmean : P[W x 0] = μ x := by
      have : ∫ ω, W x 0 ω ∂P = ∫ t, t ∂(P.map (W x 0)) := by
        exact (integral_map (f := fun t : ℝ => t) (hW.meas x 0).aemeasurable
          aestronglyMeasurable_id).symm
      rw [this, hW.law x 0]
      exact (hΘ.2.1 x (μ x) (hμΘ x)).2
    filter_upwards [strong_law_ae (fun k => W x k) hint hindep hident] with ω hω
    rw [hmean] at hω
    refine hω.congr (fun k => ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  -- the good event
  have hgood : ∀ᵐ ω ∂P,
      (∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
        Tendsto (fun n => fun x => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 α)) ∧
      (∀ x, Tendsto (fun n => sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n x)
        atTop (𝓝 (μ x))) := by
    filter_upwards [hmain, hord, hcons, hslln] with ω h1 h2 h3 h4
    have hsum : ∀ n, ∑ x, sampleCount (fun m => X m ω) n x = n := fun n => sampleCount_sum _ n
    have hpos : ∀ᶠ n in atTop, ∀ x, 1 ≤ sampleCount (fun m => X m ω) n x := by
      rw [eventually_all]; intro x; exact (h3 x).eventually_ge_atTop 1
    obtain ⟨c, hc, hlow⟩ := alloc_lower6 _ hsum hpos h2
    have hθ : ∀ x, Tendsto (fun n => sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n x)
        atTop (𝓝 (μ x)) := fun x =>
      sampleMean_tendsto θ0 (fun x k => W x k ω) (fun m => X m ω) x (μ x) (h4 x) (h3 x)
    exact ⟨gpath Fam hFam μ Θ a b hΘ hA2 hS xstar hxstar hH hne
      (fun n => sampleCount (fun m => X m ω) n)
      (fun n => sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) hsum c hc hlow hθ
      h1.1 h1.2, hθ⟩
  have hall : ∀ᵐ ω ∂P, ((∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
        Tendsto (fun n => fun x => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 α)) ∧
      (∀ x, Tendsto (fun n => sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n x)
        atTop (𝓝 (μ x)))) ∧
      Tendsto (fun n => balanceSum Fam (sampleCount (fun m => X m ω) n)
        (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar) atTop (𝓝 1) ∧
      ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
        Tendsto (fun n =>
        gammaRate Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar y /
        gammaRate Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar z) atTop (𝓝 1) := by
    filter_upwards [hgood, hmain] with ω h1 h2
    exact ⟨h1, h2⟩
  have : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω0, ⟨⟨α, hα, hα1, hαt⟩, hθ0'⟩, hb0, hr0⟩ := hall.exists
  refine ⟨α, hα, hα1, ?_⟩
  filter_upwards [hall] with ω ⟨⟨⟨β, hβ, hβ1, hβt⟩, hθω⟩, hbω, hrω⟩
  have hβα : β = α := gkey Fam hFam μ Θ a b hΘ hA2 hS xstar hxstar hH hne
    (fun n => sampleCount (fun m => X m ω) n) (fun n => sampleCount (fun m => X m ω0) n)
    (fun n => sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)
    (fun n => sampleMean θ0 (fun x k => W x k ω0) (fun m => X m ω0) n)
    (fun n => (n : ℝ)) (fun n => (n : ℝ))
    ((eventually_gt_atTop 0).mono fun n hn => by exact_mod_cast hn)
    ((eventually_gt_atTop 0).mono fun n hn => by exact_mod_cast hn)
    β α hβ hα hβ1 hα1 (fun x => tendsto_pi_nhds.1 hβt x) (fun x => tendsto_pi_nhds.1 hαt x)
    hθω hθ0' hbω hb0 hrω hr0
  subst hβα
  exact fun x => tendsto_pi_nhds.1 hβt x


