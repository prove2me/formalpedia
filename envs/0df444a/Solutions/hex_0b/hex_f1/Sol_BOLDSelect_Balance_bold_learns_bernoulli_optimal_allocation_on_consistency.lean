-- Prove2me | solution 1 for BOLDSelect.Balance.bold_learns_bernoulli_optimal_allocation_on_consistency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T20:07:15.485143+00:00
-- url     : https://prove2.me/submissions/288c6fe9-b7c3-4a11-be12-bea658e8c45d

import Theorems.hex_cb.hex_40.Thm_BOLDSelect_Balance_bold_learns_optimality_conditions_bernoulli_ae
import Theorems.hex_9c.hex_3f.Thm_BOLDSelect_Balance_bold_same_order_bernoulli_ae
import Theorems.hex_bb.hex_ff.Thm_BOLDSelect_Balance_balanceSum_bernoulli
import Theorems.hex_6a.hex_67.Thm_BOLDSelect_Balance_gammaRate_bernoulli
import Theorems.hex_bf.hex_df.Thm_BOLDSelect_Balance_proportions_converge_of_limit_conditions
import Theorems.hex_ff.hex_73.Thm_BOLDSelect_Balance_balance_conditions_optimal
import Theorems.hex_3b.hex_c2.Thm_BOLDSelect_Balance_bernoulli_optimal_allocation_unique
import Theorems.hex_f0.hex_c6.Thm_BOLDSelect_Balance_sampleMean_tendsto
import Theorems.hex_ce.hex_6a.Thm_BOLDSelect_Balance_sampleCount_sum
import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma ba_mean (p : ℝ) (hp : 0 < p ∧ p < 1) :
    Integrable id (ENNReal.ofReal (1 - max 0 (min 1 p)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 p)) • Measure.dirac (1 : ℝ)) ∧
      ∫ t, t ∂(ENNReal.ofReal (1 - max 0 (min 1 p)) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (max 0 (min 1 p)) • Measure.dirac (1 : ℝ)) = p := by
  have hc : max 0 (min 1 p) = p := by rw [min_eq_right hp.2.le]; exact max_eq_right hp.1.le
  rw [hc]
  have i0 : Integrable id (ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have i1 : Integrable id (ENNReal.ofReal p • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨i0.add_measure i1, ?_⟩
  change ∫ t, id t ∂_ = p
  rw [integral_add_measure i0 i1, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal (by linarith [hp.2]), ENNReal.toReal_ofReal hp.1.le]
  simp



open BOLDSelect.Balance

lemma bq_part (v t : ℝ) (hv : 0 < v) (ht : 0 < t) : v * Real.log (t / v) ≤ t - v := by
  have h := Real.log_le_sub_one_of_pos (div_pos ht hv)
  have h2 : v * Real.log (t / v) ≤ v * (t / v - 1) := mul_le_mul_of_nonneg_left h hv.le
  have e2 : v * (t / v - 1) = t - v := by field_simp
  linarith

lemma bq_part_lt (v t : ℝ) (hv : 0 < v) (ht : 0 < t) (hne : v ≠ t) :
    v * Real.log (t / v) < t - v := by
  have hne1 : t / v ≠ 1 := by rw [Ne, div_eq_one_iff_eq hv.ne']; exact fun h => hne h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos ht hv) hne1
  have h2 : v * Real.log (t / v) < v * (t / v - 1) := mul_lt_mul_of_pos_left h hv
  have e2 : v * (t / v - 1) = t - v := by field_simp
  linarith

lemma bq_flip (a b : ℝ) (_ha : 0 < a) (_hb : 0 < b) : Real.log (a / b) = - Real.log (b / a) := by
  rw [← Real.log_inv, inv_div]

lemma bq_K_nonneg (v t : ℝ) (hv : 0 < v ∧ v < 1) (ht : 0 < t ∧ t < 1) :
    0 ≤ v * Real.log (v / t) + (1 - v) * Real.log ((1 - v) / (1 - t)) := by
  have h1 := bq_part v t hv.1 ht.1
  have h2 := bq_part (1 - v) (1 - t) (by linarith [hv.2]) (by linarith [ht.2])
  rw [bq_flip _ _ ht.1 hv.1] at h1
  rw [bq_flip _ _ (by linarith [ht.2]) (by linarith [hv.2])] at h2
  linarith

lemma bq_K_pos (v t : ℝ) (hv : 0 < v ∧ v < 1) (ht : 0 < t ∧ t < 1) (hne : v ≠ t) :
    0 < v * Real.log (v / t) + (1 - v) * Real.log ((1 - v) / (1 - t)) := by
  have h1 := bq_part_lt v t hv.1 ht.1 hne
  have h2 := bq_part (1 - v) (1 - t) (by linarith [hv.2]) (by linarith [ht.2])
  rw [bq_flip _ _ ht.1 hv.1] at h1
  rw [bq_flip _ _ (by linarith [ht.2]) (by linarith [hv.2])] at h2
  linarith

lemma bq_logit (L U : ℝ) (hU : U = (1 + Real.exp (-L))⁻¹) :
    (0 < U ∧ U < 1) ∧ Real.log (U / (1 - U)) = L := by
  have he : 0 < Real.exp (-L) := Real.exp_pos _
  have hd : 0 < 1 + Real.exp (-L) := by linarith
  have hU0 : 0 < U := by rw [hU]; exact inv_pos.2 hd
  have hU1 : U < 1 := by rw [hU]; exact inv_lt_one_of_one_lt₀ (by linarith)
  refine ⟨⟨hU0, hU1⟩, ?_⟩
  have h1 : U / (1 - U) = Real.exp L := by
    have hm : Real.exp (-L) * Real.exp L = 1 := by rw [← Real.exp_add]; simp
    rw [hU, div_eq_iff (by rw [← hU]; linarith)]
    field_simp
    linear_combination -hm
  rw [h1, Real.log_exp]

lemma bq_mono (a b : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (h : Real.log (a / (1 - a)) < Real.log (b / (1 - b))) : a < b := by
  by_contra hc
  push_neg at hc
  have : b / (1 - b) ≤ a / (1 - a) := by
    rw [div_le_div_iff₀ (by linarith [hb.2]) (by linarith [ha.2])]; nlinarith
  have := Real.log_le_log (div_pos hb.1 (by linarith [hb.2])) this
  linarith

lemma bq_min (A B p1 p2 v U : ℝ) (hA : 0 < A) (hB : 0 < B) (h1 : 0 < p1 ∧ p1 < 1)
    (h2 : 0 < p2 ∧ p2 < 1) (hv : 0 < v ∧ v < 1) (hU : 0 < U ∧ U < 1)
    (hroot : (A + B) * Real.log (U / (1 - U)) =
      A * Real.log (p1 / (1 - p1)) + B * Real.log (p2 / (1 - p2))) :
    A * (U * Real.log (U / p1) + (1 - U) * Real.log ((1 - U) / (1 - p1))) +
        B * (U * Real.log (U / p2) + (1 - U) * Real.log ((1 - U) / (1 - p2))) ≤
      A * (v * Real.log (v / p1) + (1 - v) * Real.log ((1 - v) / (1 - p1))) +
        B * (v * Real.log (v / p2) + (1 - v) * Real.log ((1 - v) / (1 - p2))) := by
  have hK := bq_K_nonneg v U hv hU
  have q1 : 0 < 1 - p1 := by linarith [h1.2]
  have q2 : 0 < 1 - p2 := by linarith [h2.2]
  have qv : 0 < 1 - v := by linarith [hv.2]
  have qU : 0 < 1 - U := by linarith [hU.2]
  rw [Real.log_div hU.1.ne' qU.ne', Real.log_div h1.1.ne' q1.ne',
    Real.log_div h2.1.ne' q2.ne'] at hroot
  rw [Real.log_div hv.1.ne' hU.1.ne', Real.log_div qv.ne' qU.ne'] at hK
  rw [Real.log_div hU.1.ne' h1.1.ne', Real.log_div hU.1.ne' h2.1.ne',
    Real.log_div qU.ne' q1.ne', Real.log_div qU.ne' q2.ne',
    Real.log_div hv.1.ne' h1.1.ne', Real.log_div hv.1.ne' h2.1.ne',
    Real.log_div qv.ne' q1.ne', Real.log_div qv.ne' q2.ne']
  have e : (A * (v * (Real.log v - Real.log p1) + (1 - v) * (Real.log (1 - v) - Real.log (1 - p1))) +
        B * (v * (Real.log v - Real.log p2) + (1 - v) * (Real.log (1 - v) - Real.log (1 - p2)))) -
      (A * (U * (Real.log U - Real.log p1) + (1 - U) * (Real.log (1 - U) - Real.log (1 - p1))) +
        B * (U * (Real.log U - Real.log p2) + (1 - U) * (Real.log (1 - U) - Real.log (1 - p2)))) =
      (A + B) * (v * (Real.log v - Real.log U) + (1 - v) * (Real.log (1 - v) - Real.log (1 - U))) := by
    linear_combination (v - U) * hroot
  nlinarith [mul_nonneg (add_pos hA hB).le hK]

lemma bq_rate {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (x : Fin M) (v θ : ℝ) (hv : 0 < v ∧ v < 1) (hθ : 0 < θ ∧ θ < 1) :
    rateE Fam x v θ =
      ENNReal.ofReal (v * Real.log (v / θ) + (1 - v) * Real.log ((1 - v) / (1 - θ))) := by
  unfold rateE
  rw [rateI_bernoulli Fam hFam x v θ hv hθ]
  exact EReal.real_coe_toENNReal _

lemma bq_val {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (p : Fin M → ℝ) (hp : ∀ x, 0 < p x ∧ p x < 1) (xstar w : Fin M) (γ : Fin M → ℝ)
    (hγ : ∀ x, 0 < γ x) (v : ℝ) (hv : 0 < v ∧ v < 1) :
    ENNReal.ofReal (γ xstar) * rateE Fam xstar v (p xstar) +
        ENNReal.ofReal (γ w) * rateE Fam w v (p w) =
      ENNReal.ofReal (γ xstar * (v * Real.log (v / p xstar) + (1 - v) * Real.log ((1 - v) / (1 - p xstar))) +
        γ w * (v * Real.log (v / p w) + (1 - v) * Real.log ((1 - v) / (1 - p w)))) := by
  have h1 := bq_K_nonneg v _ hv (hp xstar)
  have h2 := bq_K_nonneg v _ hv (hp w)
  have := hγ xstar; have := hγ w
  rw [bq_rate Fam hFam xstar v _ hv (hp _), bq_rate Fam hFam w v _ hv (hp _),
    ← ENNReal.ofReal_mul (hγ _).le, ← ENNReal.ofReal_mul (hγ _).le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

lemma bq_between (A B p1 p2 U : ℝ) (hA : 0 < A) (hB : 0 < B) (h1 : 0 < p1 ∧ p1 < 1)
    (h2 : 0 < p2 ∧ p2 < 1) (hlt : p2 < p1)
    (hU : U = (1 + Real.exp (-((A * Real.log (p1 / (1 - p1)) + B * Real.log (p2 / (1 - p2))) /
      (A + B))))⁻¹) :
    (0 < U ∧ U < 1) ∧ p2 < U ∧ U < p1 := by
  obtain ⟨hU01, hlog⟩ := bq_logit _ U hU
  refine ⟨hU01, ?_, ?_⟩
  · have hl : Real.log (p2 / (1 - p2)) < Real.log (p1 / (1 - p1)) := by
      apply Real.log_lt_log (div_pos h2.1 (by linarith [h2.2]))
      rw [div_lt_div_iff₀ (by linarith [h2.2]) (by linarith [h1.2])]; nlinarith
    apply bq_mono _ _ h2 hU01
    rw [hlog, lt_div_iff₀ (by linarith)]; nlinarith
  · have hl : Real.log (p2 / (1 - p2)) < Real.log (p1 / (1 - p1)) := by
      apply Real.log_lt_log (div_pos h2.1 (by linarith [h2.2]))
      rw [div_lt_div_iff₀ (by linarith [h2.2]) (by linarith [h1.2])]; nlinarith
    apply bq_mono _ _ hU01 h1
    rw [hlog, div_lt_iff₀ (by linarith)]; nlinarith

lemma bq_inf {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (p : Fin M → ℝ) (hp : ∀ x, 0 < p x ∧ p x < 1) (xstar w : Fin M) (hw : p w < p xstar)
    (γ : Fin M → ℝ) (hγ : ∀ x, 0 < γ x) (U : ℝ)
    (hU : U = (1 + Real.exp (-((γ xstar * Real.log (p xstar / (1 - p xstar)) +
      γ w * Real.log (p w / (1 - p w))) / (γ xstar + γ w))))⁻¹) :
    (⨅ v ∈ Icc (p w) (p xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (p xstar) +
        ENNReal.ofReal (γ w) * rateE Fam w v (p w)) =
      ENNReal.ofReal (γ xstar * (U * Real.log (U / p xstar) + (1 - U) * Real.log ((1 - U) / (1 - p xstar))) +
        γ w * (U * Real.log (U / p w) + (1 - U) * Real.log ((1 - U) / (1 - p w)))) := by
  obtain ⟨hU01, b1, b2⟩ :=
    bq_between _ _ _ _ U (hγ xstar) (hγ w) (hp xstar) (hp w) hw hU
  have hroot : (γ xstar + γ w) * Real.log (U / (1 - U)) =
      γ xstar * Real.log (p xstar / (1 - p xstar)) + γ w * Real.log (p w / (1 - p w)) := by
    rw [(bq_logit _ U hU).2]
    have : γ xstar + γ w ≠ 0 := by have := hγ xstar; have := hγ w; linarith
    field_simp
  apply le_antisymm
  · refine le_trans (iInf₂_le U ⟨b1.le, b2.le⟩) ?_
    rw [bq_val Fam hFam p hp xstar w γ hγ U hU01]
  · refine le_iInf₂ fun v hv => ?_
    have hv01 : 0 < v ∧ v < 1 :=
      ⟨lt_of_lt_of_le (hp w).1 hv.1, lt_of_le_of_lt hv.2 (hp xstar).2⟩
    rw [bq_val Fam hFam p hp xstar w γ hγ v hv01]
    exact ENNReal.ofReal_le_ofReal
      (bq_min _ _ _ _ v U (hγ xstar) (hγ w) (hp xstar) (hp w) hv01 hU01 hroot)


noncomputable def boL (t : ℝ) : ℝ := Real.log (t / (1 - t))

noncomputable def boU {M : ℕ} (xstar : Fin M) (p θ : Fin M → ℝ) (x : Fin M) : ℝ :=
  (1 + Real.exp (-((p xstar * boL (θ xstar) + p x * boL (θ x)) / (p xstar + p x))))⁻¹

noncomputable def boK (v θ : ℝ) : ℝ := v * Real.log (v / θ) + (1 - v) * Real.log ((1 - v) / (1 - θ))

noncomputable def boC0 {M : ℕ} (xstar : Fin M) (p θ : Fin M → ℝ) : ℝ :=
  ∑ x ∈ univ.erase xstar, boK (boU xstar p θ x) (θ xstar) / boK (boU xstar p θ x) (θ x)

noncomputable def boGam {M : ℕ} (xstar : Fin M) (p θ : Fin M → ℝ) (x : Fin M) : ℝ :=
  p xstar * boK (boU xstar p θ x) (θ xstar) + p x * boK (boU xstar p θ x) (θ x)

lemma boU_between {M : ℕ} (xstar x : Fin M) (p θ : Fin M → ℝ)
    (hp1 : 0 < p xstar) (hp2 : 0 < p x) (hθ1 : 0 < θ xstar ∧ θ xstar < 1)
    (hθ2 : 0 < θ x ∧ θ x < 1) (hlt : θ x < θ xstar) :
    (0 < boU xstar p θ x ∧ boU xstar p θ x < 1) ∧ θ x < boU xstar p θ x ∧
      boU xstar p θ x < θ xstar :=
  bq_between _ _ _ _ _ hp1 hp2 hθ1 hθ2 hlt rfl

lemma boU_mem {M : ℕ} (xstar x : Fin M) (p θ : Fin M → ℝ) :
    0 < boU xstar p θ x ∧ boU xstar p θ x < 1 := (bq_logit _ _ rfl).1

lemma boGam_pos {M : ℕ} (xstar x : Fin M) (p θ : Fin M → ℝ)
    (hp1 : 0 < p xstar) (hp2 : 0 < p x) (hθ1 : 0 < θ xstar ∧ θ xstar < 1)
    (hθ2 : 0 < θ x ∧ θ x < 1) (hlt : θ x < θ xstar) :
    0 < boGam xstar p θ x := by
  obtain ⟨hU, b1, _⟩ := boU_between xstar x p θ hp1 hp2 hθ1 hθ2 hlt
  have h1 := bq_K_nonneg _ _ hU hθ1
  have h2 := bq_K_pos _ _ hU hθ2 b1.ne'
  unfold boGam boK
  nlinarith [mul_pos hp2 h2, mul_nonneg hp1.le h1]

lemma boU_hom {M : ℕ} (xstar : Fin M) (N θ : Fin M → ℝ) (n : ℝ) (hn : 0 < n)
    (x : Fin M) : boU xstar (fun y => N y / n) θ x = boU xstar N θ x := by
  unfold boU
  have e1 : N xstar / n * boL (θ xstar) + N x / n * boL (θ x) =
      (N xstar * boL (θ xstar) + N x * boL (θ x)) / n := by ring
  have e2 : N xstar / n + N x / n = (N xstar + N x) / n := by ring
  rw [e1, e2, div_div_div_cancel_right₀ hn.ne']

lemma boGam_hom {M : ℕ} (xstar : Fin M) (N θ : Fin M → ℝ) (n : ℝ) (hn : 0 < n)
    (x : Fin M) : boGam xstar N θ x = n * boGam xstar (fun y => N y / n) θ x := by
  unfold boGam
  rw [boU_hom xstar N θ n hn x]
  field_simp

lemma boC0_hom {M : ℕ} (xstar : Fin M) (N θ : Fin M → ℝ) (n : ℝ) (hn : 0 < n) :
    boC0 xstar (fun y => N y / n) θ = boC0 xstar N θ := by
  unfold boC0
  refine sum_congr rfl fun x _ => ?_
  rw [boU_hom xstar N θ n hn x]

lemma boL_contAt {M : ℕ} (y : Fin M) (μ : Fin M → ℝ) (q : Fin M → ℝ) (hμ : 0 < μ y ∧ μ y < 1) :
    ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => boL (pθ.2 y)) (q, μ) := by
  unfold boL
  have c2 : Continuous (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => pθ.2 y) :=
    (continuous_apply y).comp continuous_snd
  have h1 : (1 : ℝ) - μ y ≠ 0 := by linarith [hμ.2]
  exact (c2.continuousAt.div (continuousAt_const.sub c2.continuousAt) h1).log
    (div_pos hμ.1 (sub_pos.2 hμ.2)).ne'

lemma boU_contAt {M : ℕ} (xstar x : Fin M) (q μ : Fin M → ℝ)
    (hq : ∀ x, 0 < q x) (hμ : ∀ x, 0 < μ x ∧ μ x < 1) :
    ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => boU xstar pθ.1 pθ.2 x) (q, μ) := by
  unfold boU
  have c1 : ∀ y, Continuous (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => pθ.1 y) := fun y =>
    (continuous_apply y).comp continuous_fst
  have hD : q xstar + q x ≠ 0 := by have := hq xstar; have := hq x; positivity
  have hin : ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) =>
      (pθ.1 xstar * boL (pθ.2 xstar) + pθ.1 x * boL (pθ.2 x)) / (pθ.1 xstar + pθ.1 x)) (q, μ) :=
    (((c1 xstar).continuousAt.mul (boL_contAt xstar μ q (hμ xstar))).add
      ((c1 x).continuousAt.mul (boL_contAt x μ q (hμ x)))).div
      ((c1 xstar).add (c1 x)).continuousAt hD
  exact (continuousAt_const.add hin.neg.rexp).inv₀ (add_pos one_pos (Real.exp_pos _)).ne'

lemma boK_contAt {M : ℕ} (xstar x y : Fin M) (q μ : Fin M → ℝ)
    (hq : ∀ x, 0 < q x) (hμ : ∀ x, 0 < μ x ∧ μ x < 1) :
    ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) =>
      boK (boU xstar pθ.1 pθ.2 x) (pθ.2 y)) (q, μ) := by
  unfold boK
  have c2 : Continuous (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => pθ.2 y) :=
    (continuous_apply y).comp continuous_snd
  have hUc := boU_contAt xstar x q μ hq hμ
  obtain ⟨hU0, hU1⟩ := boU_mem xstar x q μ
  have hy0 := (hμ y).1
  have hy1 : 0 < 1 - μ y := by linarith [(hμ y).2]
  have hU1' : 0 < 1 - boU xstar q μ x := by linarith
  have r1 : ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) =>
      Real.log (boU xstar pθ.1 pθ.2 x / pθ.2 y)) (q, μ) :=
    (hUc.div c2.continuousAt hy0.ne').log (div_pos hU0 hy0).ne'
  have r2 : ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) =>
      Real.log ((1 - boU xstar pθ.1 pθ.2 x) / (1 - pθ.2 y))) (q, μ) :=
    ((continuousAt_const.sub hUc).div (continuousAt_const.sub c2.continuousAt) hy1.ne').log
      (div_pos hU1' hy1).ne'
  exact (hUc.mul r1).add ((continuousAt_const.sub hUc).mul r2)

lemma boC0_contAt {M : ℕ} (xstar : Fin M) (q μ : Fin M → ℝ)
    (hq : ∀ x, 0 < q x) (hμ : ∀ x, 0 < μ x ∧ μ x < 1) (hlt : ∀ x, x ≠ xstar → μ x < μ xstar) :
    ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => boC0 xstar pθ.1 pθ.2) (q, μ) := by
  unfold boC0
  refine tendsto_finsetSum _ fun x hx => ?_
  have hx' := ne_of_mem_erase hx
  obtain ⟨hU, b1, _⟩ := boU_between xstar x q μ (hq _) (hq _) (hμ _) (hμ _) (hlt x hx')
  have hden : boK (boU xstar q μ x) (μ x) ≠ 0 := (bq_K_pos _ _ hU (hμ x) b1.ne').ne'
  exact ((boK_contAt xstar x xstar q μ hq hμ).div (boK_contAt xstar x x q μ hq hμ) hden).tendsto

lemma boGam_contAt {M : ℕ} (xstar x : Fin M) (q μ : Fin M → ℝ)
    (hq : ∀ x, 0 < q x) (hμ : ∀ x, 0 < μ x ∧ μ x < 1) :
    ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => boGam xstar pθ.1 pθ.2 x) (q, μ) := by
  unfold boGam
  have c1 : ∀ y, Continuous (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => pθ.1 y) := fun y =>
    (continuous_apply y).comp continuous_fst
  exact ((c1 xstar).continuousAt.mul (boK_contAt xstar x xstar q μ hq hμ)).add
    ((c1 x).continuousAt.mul (boK_contAt xstar x x q μ hq hμ))

/-- same-order sample sizes give a uniform lower bound on the sampling proportions -/
lemma alloc_lower {M : ℕ} (N : ℕ → Fin M → ℕ) (hsum : ∀ n, ∑ x, N n x = n)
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


lemma boU_eq {M : ℕ} (xstar x : Fin M) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (hθ : ∀ x, 0 < θ x ∧ θ x < 1) :
    1 / (1 + Real.exp (-(((N xstar : ℝ) *
      (Real.log (θ xstar) - Real.log (1 - θ xstar)) + (N x : ℝ) *
        (Real.log (θ x) - Real.log (1 - θ x))) / ((N xstar : ℝ) + (N x : ℝ))))) =
      boU xstar (fun y => (N y : ℝ)) θ x := by
  unfold boU boL
  rw [one_div, Real.log_div (hθ xstar).1.ne' (by linarith [(hθ xstar).2]),
    Real.log_div (hθ x).1.ne' (by linarith [(hθ x).2])]

lemma bo_balanceSum_eq {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (hθ : ∀ x, 0 < θ x ∧ θ x < 1) (xstar : Fin M)
    (hN : ∀ x, 0 < N x) (hlt : ∀ x, x ≠ xstar → θ x < θ xstar) :
    balanceSum Fam N θ xstar = ENNReal.ofReal (boC0 xstar (fun x => (N x : ℝ)) θ) := by
  have hNr : ∀ x, 0 < (N x : ℝ) := fun x => by exact_mod_cast hN x
  rw [balanceSum_bernoulli Fam hFam N hN θ hθ xstar
    (fun x => boU xstar (fun y => (N y : ℝ)) θ x) (fun x => (boU_eq xstar x N θ hθ).symm)]
  unfold boC0
  have hterm : ∀ x ∈ univ.erase xstar,
      ENNReal.ofReal (boU xstar (fun y => (N y : ℝ)) θ x *
          Real.log (boU xstar (fun y => (N y : ℝ)) θ x / θ xstar) +
        (1 - boU xstar (fun y => (N y : ℝ)) θ x) *
          Real.log ((1 - boU xstar (fun y => (N y : ℝ)) θ x) / (1 - θ xstar))) /
      ENNReal.ofReal (boU xstar (fun y => (N y : ℝ)) θ x *
          Real.log (boU xstar (fun y => (N y : ℝ)) θ x / θ x) +
        (1 - boU xstar (fun y => (N y : ℝ)) θ x) *
          Real.log ((1 - boU xstar (fun y => (N y : ℝ)) θ x) / (1 - θ x))) =
      ENNReal.ofReal (boK (boU xstar (fun y => (N y : ℝ)) θ x) (θ xstar) /
        boK (boU xstar (fun y => (N y : ℝ)) θ x) (θ x)) := by
    intro x hx
    have hx' := ne_of_mem_erase hx
    obtain ⟨hU, b1, _⟩ := boU_between xstar x (fun y => (N y : ℝ)) θ (hNr _) (hNr _) (hθ _)
      (hθ _) (hlt x hx')
    simp only [boK]
    rw [ENNReal.ofReal_div_of_pos (bq_K_pos _ _ hU (hθ x) b1.ne')]
  rw [sum_congr rfl hterm, ENNReal.ofReal_sum_of_nonneg]
  intro x hx
  have hx' := ne_of_mem_erase hx
  obtain ⟨hU, b1, _⟩ := boU_between xstar x (fun y => (N y : ℝ)) θ (hNr _) (hNr _) (hθ _)
    (hθ _) (hlt x hx')
  exact div_nonneg (bq_K_nonneg _ _ hU (hθ xstar)) (bq_K_nonneg _ _ hU (hθ x))

lemma bo_gammaRate_eq {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (hθ : ∀ x, 0 < θ x ∧ θ x < 1) (xstar y : Fin M)
    (hN : ∀ x, 0 < N x) :
    gammaRate Fam N θ xstar y = ENNReal.ofReal (boGam xstar (fun x => (N x : ℝ)) θ y) := by
  have h := gammaRate_bernoulli Fam hFam N θ xstar y (hN xstar) (hN y) (hθ xstar) (hθ y)
  dsimp only at h
  rw [boU_eq xstar y N θ hθ] at h
  rw [h]
  rfl

/-- the conditions used along a path -/
noncomputable def boC {M : ℕ} (xstar : Fin M) :
    Option (Fin M × Fin M) → (Fin M → ℝ) → (Fin M → ℝ) → ℝ
  | none => fun p θ => boC0 xstar p θ
  | some yz => fun p θ => if yz.1 ≠ xstar ∧ yz.2 ≠ xstar then
      boGam xstar p θ yz.1 / boGam xstar p θ yz.2 else 1

lemma boC0_nonneg {M : ℕ} (xstar : Fin M) (p θ : Fin M → ℝ)
    (hp : ∀ x, 0 < p x) (hθ : ∀ x, 0 < θ x ∧ θ x < 1) (hlt : ∀ x, x ≠ xstar → θ x < θ xstar) :
    0 ≤ boC0 xstar p θ := by
  unfold boC0
  refine sum_nonneg fun x hx => ?_
  have hx' := ne_of_mem_erase hx
  obtain ⟨hU, b1, _⟩ := boU_between xstar x p θ (hp _) (hp _) (hθ _) (hθ _) (hlt x hx')
  exact div_nonneg (bq_K_nonneg _ _ hU (hθ xstar)) (bq_K_nonneg _ _ hU (hθ x))

/-- along a path: BOLD's limits force the proportions to converge -/
lemma bo_path {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (μ : Fin M → ℝ) (hμpos : ∀ x, 0 < μ x ∧ μ x < 1) (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (hsum : ∀ n, ∑ x, N n x = n)
    (c : Fin M → ℝ) (hc : ∀ x, 0 < c x) (hlow : ∀ᶠ n in atTop, ∀ x, c x * n ≤ N n x)
    (hθ : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (μ x)))
    (h1 : Tendsto (fun n => balanceSum Fam (N n) (θ n) xstar) atTop (𝓝 1))
    (h2 : ∀ y z : Fin M, y ≠ xstar → z ≠ xstar → Tendsto (fun n =>
      gammaRate Fam (N n) (θ n) xstar y / gammaRate Fam (N n) (θ n) xstar z) atTop (𝓝 1))
    (huniq : ∀ α β : Fin M → ℝ, ((∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧ ∀ j, boC xstar j α μ = 1) →
      ((∀ x, 0 < β x) ∧ ∑ x, β x = 1 ∧ ∀ j, boC xstar j β μ = 1) → α = β) :
    ∃ α : Fin M → ℝ, ((∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧ ∀ j, boC xstar j α μ = 1) ∧
      Tendsto (fun n => fun x => (N n x : ℝ) / n) atTop (𝓝 α) := by
  have hev : ∀ᶠ n in atTop, 0 < n ∧ (∀ x, 0 < N n x) ∧ (∀ x, 0 < θ n x ∧ θ n x < 1) ∧
      (∀ x, x ≠ xstar → θ n x < θ n xstar) := by
    have e1 : ∀ᶠ n in atTop, 0 < n := eventually_gt_atTop 0
    have e3 : ∀ᶠ n in atTop, ∀ x, 0 < θ n x ∧ θ n x < 1 := by
      rw [eventually_all]; intro x
      exact ((hθ x).eventually (lt_mem_nhds (hμpos x).1)).and
        ((hθ x).eventually (gt_mem_nhds (hμpos x).2))
    have e4 : ∀ᶠ n in atTop, ∀ x, x ≠ xstar → θ n x < θ n xstar := by
      rw [eventually_all]; intro x
      by_cases hx : x = xstar
      · exact Eventually.of_forall fun n h => absurd hx h
      · have := ((hθ xstar).sub (hθ x)).eventually (lt_mem_nhds (sub_pos.2 (hxstar x hx)))
        filter_upwards [this] with n hn _
        linarith
    filter_upwards [e1, hlow, e3, e4] with n hn hl h3 h4
    refine ⟨hn, fun x => ?_, h3, h4⟩
    have : (0 : ℝ) < N n x := lt_of_lt_of_le (mul_pos (hc x) (by exact_mod_cast hn)) (hl x)
    exact_mod_cast this
  refine proportions_converge_of_limit_conditions N θ μ hsum c hc hlow hθ (boC xstar) ?_ ?_ huniq
  · intro j
    cases j with
    | none =>
      have ht : Tendsto (fun n => (balanceSum Fam (N n) (θ n) xstar).toReal) atTop (𝓝 1) := by
        have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
        rw [ENNReal.toReal_one] at this; exact this
      refine ht.congr' (hev.mono fun n hn => ?_)
      obtain ⟨hn0, hN, hθn, hlt⟩ := hn
      have hNr : ∀ x, 0 < (N n x : ℝ) := fun x => by exact_mod_cast hN x
      show (balanceSum Fam (N n) (θ n) xstar).toReal = boC0 xstar (fun x => (N n x : ℝ) / n) (θ n)
      rw [bo_balanceSum_eq Fam hFam (N n) (θ n) hθn xstar hN hlt,
        ENNReal.toReal_ofReal (boC0_nonneg xstar _ _ hNr hθn hlt),
        boC0_hom xstar (fun x => (N n x : ℝ)) (θ n) n (by exact_mod_cast hn0)]
    | some yz =>
      obtain ⟨y, z⟩ := yz
      by_cases h : y ≠ xstar ∧ z ≠ xstar
      · have ht : Tendsto (fun n => (gammaRate Fam (N n) (θ n) xstar y /
            gammaRate Fam (N n) (θ n) xstar z).toReal) atTop (𝓝 1) := by
          have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp (h2 y z h.1 h.2)
          rw [ENNReal.toReal_one] at this; exact this
        refine ht.congr' (hev.mono fun n hn => ?_)
        obtain ⟨hn0, hN, hθn, hlt⟩ := hn
        have hNr : ∀ x, 0 < (N n x : ℝ) := fun x => by exact_mod_cast hN x
        have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
        have hpos : ∀ w, w ≠ xstar → 0 < boGam xstar (fun x => (N n x : ℝ)) (θ n) w :=
          fun w hw => boGam_pos xstar w _ _ (hNr _) (hNr _) (hθn _) (hθn _) (hlt w hw)
        show _ = (if y ≠ xstar ∧ z ≠ xstar then
          boGam xstar (fun x => (N n x : ℝ) / n) (θ n) y /
            boGam xstar (fun x => (N n x : ℝ) / n) (θ n) z else 1)
        rw [if_pos h, bo_gammaRate_eq Fam hFam (N n) (θ n) hθn xstar y hN,
          bo_gammaRate_eq Fam hFam (N n) (θ n) hθn xstar z hN,
          ← ENNReal.ofReal_div_of_pos (hpos z h.2),
          ENNReal.toReal_ofReal (div_nonneg (hpos y h.1).le (hpos z h.2).le),
          boGam_hom xstar (fun x => (N n x : ℝ)) (θ n) n hn0' y,
          boGam_hom xstar (fun x => (N n x : ℝ)) (θ n) n hn0' z,
          mul_div_mul_left _ _ hn0'.ne']
      · show Tendsto (fun n => (if y ≠ xstar ∧ z ≠ xstar then
          boGam xstar (fun x => (N n x : ℝ) / n) (θ n) y /
            boGam xstar (fun x => (N n x : ℝ) / n) (θ n) z else 1)) atTop (𝓝 1)
        simp only [if_neg h]
        exact tendsto_const_nhds
  · intro j q hq
    cases j with
    | none => exact boC0_contAt xstar q μ hq hμpos hxstar
    | some yz =>
      obtain ⟨y, z⟩ := yz
      by_cases h : y ≠ xstar ∧ z ≠ xstar
      · show ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => (if y ≠ xstar ∧ z ≠ xstar then
          boGam xstar pθ.1 pθ.2 y / boGam xstar pθ.1 pθ.2 z else 1)) (q, μ)
        simp only [if_pos h]
        exact (boGam_contAt xstar y q μ hq hμpos).div
          (boGam_contAt xstar z q μ hq hμpos)
          (boGam_pos xstar z q μ (hq _) (hq _) (hμpos _) (hμpos _) (hxstar z h.2)).ne'
      · show ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => (if y ≠ xstar ∧ z ≠ xstar then
          boGam xstar pθ.1 pθ.2 y / boGam xstar pθ.1 pθ.2 z else 1)) (q, μ)
        simp only [if_neg h]
        exact continuousAt_const



/-- closed-form balance conditions at the true means imply optimality (Bernoulli) -/
lemma bo_opt {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (p : Fin M → ℝ) (hp : ∀ x, 0 < p x ∧ p x < 1) (xstar : Fin M)
    (hxstar : ∀ x, x ≠ xstar → p x < p xstar)
    (q : Fin M → ℝ) (hq : ∀ x, 0 < q x) (hq1 : ∑ x, q x = 1) (hC : ∀ j, boC xstar j q p = 1)
    (β : Fin M → ℝ) (hβ : ∀ x, 0 ≤ β x) (hβ1 : ∑ x, β x = 1) (x : Fin M) (hx : x ≠ xstar) :
    ∃ y, y ≠ xstar ∧
      (⨅ v ∈ Icc (p y) (p xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (p xstar) +
        ENNReal.ofReal (β y) * rateE Fam y v (p y)) ≤
      (⨅ v ∈ Icc (p x) (p xstar), ENNReal.ofReal (q xstar) * rateE Fam xstar v (p xstar) +
        ENNReal.ofReal (q x) * rateE Fam x v (p x)) := by
  have hbt : ∀ w, w ≠ xstar → (0 < boU xstar q p w ∧ boU xstar q p w < 1) ∧
      p w < boU xstar q p w ∧ boU xstar q p w < p xstar :=
    fun w hw => boU_between xstar w q p (hq _) (hq _) (hp _) (hp _) (hxstar w hw)
  have hrootq : ∀ w, (q xstar + q w) * Real.log (boU xstar q p w / (1 - boU xstar q p w)) =
      q xstar * Real.log (p xstar / (1 - p xstar)) + q w * Real.log (p w / (1 - p w)) := by
    intro w
    rw [(bq_logit _ (boU xstar q p w) rfl).2]
    have : q xstar + q w ≠ 0 := by have := hq xstar; have := hq w; linarith
    unfold boL
    field_simp
  have hmin : ∀ w, w ≠ xstar → ∀ v ∈ Icc (p w) (p xstar),
      ENNReal.ofReal (q xstar) * rateE Fam xstar (boU xstar q p w) (p xstar) +
        ENNReal.ofReal (q w) * rateE Fam w (boU xstar q p w) (p w) ≤
      ENNReal.ofReal (q xstar) * rateE Fam xstar v (p xstar) +
        ENNReal.ofReal (q w) * rateE Fam w v (p w) := by
    intro w hw v hv
    have hv01 : 0 < v ∧ v < 1 :=
      ⟨lt_of_lt_of_le (hp w).1 hv.1, lt_of_le_of_lt hv.2 (hp xstar).2⟩
    rw [bq_val Fam hFam p hp xstar w q hq _ (hbt w hw).1, bq_val Fam hFam p hp xstar w q hq v hv01]
    exact ENNReal.ofReal_le_ofReal
      (bq_min _ _ _ _ v _ (hq xstar) (hq w) (hp xstar) (hp w) hv01 (hbt w hw).1 (hrootq w))
  have hpos : ∀ w, w ≠ xstar → 0 < rateE Fam w (boU xstar q p w) (p w) := by
    intro w hw
    rw [bq_rate Fam hFam w _ _ (hbt w hw).1 (hp w), ENNReal.ofReal_pos]
    exact bq_K_pos _ _ (hbt w hw).1 (hp w) (hbt w hw).2.1.ne'
  have hfin : ∀ w, w ≠ xstar → rateE Fam w (boU xstar q p w) (p w) ≠ ⊤ ∧
      rateE Fam xstar (boU xstar q p w) (p xstar) ≠ ⊤ := by
    intro w hw
    rw [bq_rate Fam hFam w _ _ (hbt w hw).1 (hp w), bq_rate Fam hFam xstar _ _ (hbt w hw).1 (hp _)]
    exact ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have h5 : boC0 xstar q p = 1 := hC none
  have h5' : ∑ w ∈ Finset.univ.erase xstar, rateE Fam xstar (boU xstar q p w) (p xstar) /
      rateE Fam w (boU xstar q p w) (p w) = 1 := by
    have hterm : ∀ w ∈ Finset.univ.erase xstar,
        rateE Fam xstar (boU xstar q p w) (p xstar) / rateE Fam w (boU xstar q p w) (p w) =
        ENNReal.ofReal (boK (boU xstar q p w) (p xstar) / boK (boU xstar q p w) (p w)) := by
      intro w hw
      have hw' := Finset.ne_of_mem_erase hw
      rw [bq_rate Fam hFam xstar _ _ (hbt w hw').1 (hp _),
        bq_rate Fam hFam w _ _ (hbt w hw').1 (hp w)]
      simp only [boK]
      rw [ENNReal.ofReal_div_of_pos (bq_K_pos _ _ (hbt w hw').1 (hp w) (hbt w hw').2.1.ne')]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg]
    · unfold boC0 at h5; rw [h5, ENNReal.ofReal_one]
    intro w hw
    have hw' := Finset.ne_of_mem_erase hw
    exact div_nonneg (bq_K_nonneg _ _ (hbt w hw').1 (hp xstar))
      (bq_K_nonneg _ _ (hbt w hw').1 (hp w))
  have hG : ∀ y z, y ≠ xstar → z ≠ xstar → boGam xstar q p y = boGam xstar q p z := by
    intro y z hy hz
    have := hC (some (y, z))
    simp only [boC, if_pos (And.intro hy hz)] at this
    exact (div_eq_one_iff_eq
      (boGam_pos xstar z q p (hq _) (hq _) (hp _) (hp _) (hxstar z hz)).ne').1 this
  have h6' : ∀ y z, y ≠ xstar → z ≠ xstar →
      (⨅ v ∈ Icc (p y) (p xstar), ENNReal.ofReal (q xstar) * rateE Fam xstar v (p xstar) +
        ENNReal.ofReal (q y) * rateE Fam y v (p y)) =
      (⨅ v ∈ Icc (p z) (p xstar), ENNReal.ofReal (q xstar) * rateE Fam xstar v (p xstar) +
        ENNReal.ofReal (q z) * rateE Fam z v (p z)) := by
    intro y z hy hz
    rw [bq_inf Fam hFam p hp xstar y (hxstar y hy) q hq (boU xstar q p y) rfl,
      bq_inf Fam hFam p hp xstar z (hxstar z hz) q hq (boU xstar q p z) rfl]
    have := hG y z hy hz
    unfold boGam boK at this
    rw [this]
  exact balance_conditions_optimal Fam p xstar q (fun z => (hq z).le) hq1
    (boU xstar q p) (fun w hw => ⟨(hbt w hw).2.1.le, (hbt w hw).2.2.le⟩) hmin hpos hfin h5' h6'
    β hβ hβ1 x hx

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x ∧ μ x < 1)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, (∀ x : Fin M, Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop) →
      ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
        (∀ β : Fin M → ℝ, (∀ x, 0 ≤ β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
          (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
          (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (α x) * rateE Fam x v (μ x))) ∧
        ∀ x : Fin M,
          Tendsto (fun n => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 (α x)) := by
  have hne : ∃ x, x ≠ xstar := by
    by_contra h
    push_neg at h
    have : (⟨0, by omega⟩ : Fin M) = ⟨1, by omega⟩ := (h _).trans (h _).symm
    simp at this
  have huniq : ∀ α β : Fin M → ℝ, ((∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧ ∀ j, boC xstar j α μ = 1) →
      ((∀ x, 0 < β x) ∧ ∑ x, β x = 1 ∧ ∀ j, boC xstar j β μ = 1) → α = β := by
    intro α β hα hβ
    exact bernoulli_optimal_allocation_unique Fam hFam μ hμpos xstar hxstar α β hα.1 hα.2.1
      hβ.1 hβ.2.1 hne
      (fun δ hδ hδ1 x hx => bo_opt Fam hFam μ hμpos xstar hxstar α hα.1 hα.2.1 hα.2.2 δ
        (fun z => (hδ z).le) hδ1 x hx)
      (fun δ hδ hδ1 x hx => bo_opt Fam hFam μ hμpos xstar hxstar β hβ.1 hβ.2.1 hβ.2.2 δ
        (fun z => (hδ z).le) hδ1 x hx)
  have hmain := bold_learns_optimality_conditions_bernoulli_ae hM P Fam hFam μ hμ hμpos xstar hxstar
    W hW θ0 X hX
  have hord := bold_same_order_bernoulli_ae hM P Fam hFam μ hμ hμpos W hW θ0 X hX
  have hlaw : ∀ x, Integrable id (Fam x (μ x)) ∧ ∫ t, t ∂(Fam x (μ x)) = μ x := by
    intro x
    rw [hFam]
    exact ba_mean (μ x) (hμpos x)
  have hslln : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, W x j ω) / (k : ℝ))
      atTop (𝓝 (μ x)) := by
    rw [ae_all_iff]; intro x
    have hint : Integrable (W x 0) P := by
      have h1 : Integrable id (P.map (W x 0)) := by
        rw [hW.law x 0]; exact (hlaw x).1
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
      exact (hlaw x).2
    filter_upwards [strong_law_ae (fun k => W x k) hint hindep hident] with ω hω
    rw [hmean] at hω
    refine hω.congr (fun k => ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  filter_upwards [hmain, hord, hslln] with ω h1 h2 h4 h3
  have h1 := h1 h3
  have h2 := h2 h3
  set N := fun n => sampleCount (fun m => X m ω) n with hN
  have hsum : ∀ n, ∑ x, N n x = n := fun n => sampleCount_sum _ n
  have hpos : ∀ᶠ n in atTop, ∀ x, 1 ≤ N n x := by
    rw [eventually_all]; intro x; exact (h3 x).eventually_ge_atTop 1
  obtain ⟨c, hc, hlow⟩ := alloc_lower N hsum hpos h2
  obtain ⟨α, hα, hαt⟩ := bo_path Fam hFam μ hμpos xstar hxstar N
    (fun n => sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) hsum c hc hlow
    (fun x => sampleMean_tendsto θ0 _ _ x (μ x) (h4 x) (h3 x)) h1.1 h1.2 huniq
  exact ⟨α, hα.1, hα.2.1, bo_opt Fam hFam μ hμpos xstar hxstar α hα.1 hα.2.1 hα.2.2,
    fun x => tendsto_pi_nhds.1 hαt x⟩
