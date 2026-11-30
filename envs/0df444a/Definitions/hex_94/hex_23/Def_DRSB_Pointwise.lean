-- Prove2me | Definitions.hex_94.hex_23.Def_DRSB_Pointwise
-- name    : DRSB_Pointwise
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:33:54.699712+00:00
-- url     : https://prove2.me/theorems/942360f1-3277-5293-a95a-2a2835af57e4
-- title:
--   Pointwise inequality and step approximation
-- statement:
--   The pointwise inequality $\Psi(s,a,b)\ge-\rho\,m_{SB}(s)$, bounds on $w$ and $k$, continuity of $m_{SB}$, and (under $\delta^-T\le A_{\max}$) the approximation of $-\int_0^Tm_{SB}$ by the producer's objective under dyadic step contracts.
--
--   Part of the Lean library proving the second-best value formula of Proposition 3.2.
-- source:
--   Aïd, Possamaï, Touzi, Optimal electricity demand response contracting with responsiveness incentives, arXiv:1810.09063v3, Proposition 3.2 (p. 11) and Appendix A.3 (pp. 28-31)

import Definitions.hex_a5.hex_ae.Def_DRSB_Defs
import Theorems.hex_64.hex_23.Thm_DemandResponse_SecondBest_prop2_1_best_response
import Theorems.hex_0e.hex_95.Thm_DemandResponse_SecondBest_lemmaA1_F0
import Theorems.hex_5d.hex_b3.Thm_DemandResponse_SecondBest_propA4_ii_minimiser
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DemandResponse.SecondBest
namespace DRX
variable {N d : ℕ}
theorem pw_muBar_nonneg (P : Params N d) : 0 ≤ muBar P :=
  Finset.sum_nonneg fun i _ => (P.hμ i).le
theorem pw_wfun_neg_le (P : Params N d) (s e : ℝ) (hs : s ≤ P.T) (he0 : 0 ≤ e) :
    -wfun P s e ≤ (P.r + P.p) * e / muBar P := by
  have hS : 0 < P.r + P.p := add_pos P.hr P.hp
  have hq : 0 ≤ (P.r + P.p) * e / muBar P :=
    div_nonneg (mul_nonneg hS.le he0) (pw_muBar_nonneg P)
  unfold wfun
  split_ifs with h
  · rw [neg_neg]
    apply max_le hq
    have h2 : P.p * delta P * (P.T - s) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos P.hp.le h.1.le) (by linarith)
    linarith
  · simpa using hq
theorem pw_c2_nonneg (P : Params N d) (b : Fin d → ℝ) (hb : b ∈ EffB P) : 0 ≤ c2 P b := by
  unfold c2
  refine Finset.sum_nonneg fun j _ => ?_
  have hbj := hb j
  have hb0 : 0 < b j := lt_of_lt_of_le P.hε hbj.1
  have : 1 ≤ (b j)⁻¹ := by rw [le_inv_comm₀ one_pos hb0, inv_one]; exact hbj.2
  exact mul_nonneg (div_nonneg (sq_nonneg _) (P.hlam j).le) (by linarith)
theorem pw_sig_nonneg (P : Params N d) (b : Fin d → ℝ) (hb : b ∈ EffB P) :
    0 ≤ sigmaSq P b :=
  Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (P.hε.le.trans (hb j).1)
theorem pw_sig_le (P : Params N d) (b : Fin d → ℝ) (hb : b ∈ EffB P) :
    sigmaSq P b ≤ ∑ j, P.σ j ^ 2 := by
  unfold sigmaSq
  refine Finset.sum_le_sum fun j _ => ?_
  calc P.σ j ^ 2 * b j ≤ P.σ j ^ 2 * 1 := mul_le_mul_of_nonneg_left (hb j).2 (sq_nonneg _)
    _ = P.σ j ^ 2 := mul_one _
theorem pw_one_mem (P : Params N d) : (fun _ => (1 : ℝ)) ∈ EffB P := fun _ => ⟨P.hε1, le_rfl⟩
theorem pw_hv_eq (P : Params N d) (q : ℝ) :
    -2 * Hv P (-q) = sInf ((fun b => c2 P b + q * sigmaSq P b) '' EffB P) := by
  unfold Hv
  have : (fun b : Fin d → ℝ => c2 P b - -q * sigmaSq P b) = fun b => c2 P b + q * sigmaSq P b := by
    funext b; ring
  rw [this]; ring
theorem pw_bdd (P : Params N d) (q : ℝ) (hq : 0 ≤ q) :
    BddBelow ((fun b => c2 P b + q * sigmaSq P b) '' EffB P) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  exact add_nonneg (pw_c2_nonneg P b hb) (mul_nonneg hq (pw_sig_nonneg P b hb))
theorem pw_hv_le (P : Params N d) (q : ℝ) (hq : 0 ≤ q) (b : Fin d → ℝ) (hb : b ∈ EffB P) :
    -2 * Hv P (-q) ≤ c2 P b + q * sigmaSq P b := by
  rw [pw_hv_eq]
  exact csInf_le (pw_bdd P q hq) ⟨b, hb, rfl⟩
theorem pw_hv_nonneg (P : Params N d) (q : ℝ) (hq : 0 ≤ q) : 0 ≤ -2 * Hv P (-q) := by
  rw [pw_hv_eq]
  refine le_csInf ⟨_, ⟨_, pw_one_mem P, rfl⟩⟩ ?_
  rintro _ ⟨b, hb, rfl⟩
  exact add_nonneg (pw_c2_nonneg P b hb) (mul_nonneg hq (pw_sig_nonneg P b hb))
theorem pw_hv_mono (P : Params N d) (q q' : ℝ) (hq : 0 ≤ q) (hqq : q ≤ q') :
    -2 * Hv P (-q) ≤ -2 * Hv P (-q') := by
  rw [pw_hv_eq, pw_hv_eq]
  refine le_csInf ⟨_, ⟨_, pw_one_mem P, rfl⟩⟩ ?_
  rintro _ ⟨b, hb, rfl⟩
  calc sInf ((fun b => c2 P b + q * sigmaSq P b) '' EffB P) ≤ c2 P b + q * sigmaSq P b :=
        csInf_le (pw_bdd P q hq) ⟨b, hb, rfl⟩
    _ ≤ c2 P b + q' * sigmaSq P b := by
        have := pw_sig_nonneg P b hb; nlinarith
theorem pw_hv_lip (P : Params N d) (q q' : ℝ) (hq : 0 ≤ q) (hqq : q ≤ q') :
    -2 * Hv P (-q') ≤ -2 * Hv P (-q) + (∑ j, P.σ j ^ 2) * (q' - q) := by
  have key : -2 * Hv P (-q') - (∑ j, P.σ j ^ 2) * (q' - q) ≤ -2 * Hv P (-q) := by
    rw [pw_hv_eq P q]
    refine le_csInf ⟨_, ⟨_, pw_one_mem P, rfl⟩⟩ ?_
    rintro _ ⟨b, hb, rfl⟩
    have h1 := pw_hv_le P q' (hq.trans hqq) b hb
    have h2 := pw_sig_le P b hb
    have h3 : sigmaSq P b * (q' - q) ≤ (∑ j, P.σ j ^ 2) * (q' - q) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    simp only
    nlinarith
  linarith
theorem pw_hv_abs (P : Params N d) (q q' : ℝ) (hq : 0 ≤ q) (hq' : 0 ≤ q') :
    |-2 * Hv P (-q') - -2 * Hv P (-q)| ≤ (∑ j, P.σ j ^ 2) * |q' - q| := by
  rcases le_total q q' with h | h
  · have := pw_hv_mono P q q' hq h
    have := pw_hv_lip P q q' hq h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have := pw_hv_mono P q' q hq' h
    have := pw_hv_lip P q' q hq' h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
theorem pw_c1_ge (P : Params N d) (a : Fin N → ℝ) :
    (∑ i, a i) ^ 2 ≤ 2 * c1 P a * muBar P := by
  by_cases hN : (Finset.univ : Finset (Fin N)).Nonempty
  · have hμ : 0 < muBar P := Finset.sum_pos (fun i _ => P.hμ i) hN
    have h := Finset.sq_sum_div_le_sum_sq_div Finset.univ a (g := P.μ) (fun i _ => P.hμ i)
    unfold c1
    have h' : (∑ i, a i) ^ 2 / muBar P ≤ ∑ i, a i ^ 2 / P.μ i := h
    rw [div_le_iff₀ hμ] at h'
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hN
    simp only [hN, Finset.sum_empty]
    have : muBar P = 0 := by unfold muBar; rw [hN, Finset.sum_empty]
    simp [this]
theorem pw_e_mem (P : Params N d) (a : Fin N → ℝ) (ha : a ∈ EffA P) :
    0 ≤ ∑ i, a i ∧ ∑ i, a i ≤ muBar P * P.Amax := by
  refine ⟨Finset.sum_nonneg fun i _ => (ha i).1, ?_⟩
  unfold muBar; rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (ha i).2
theorem pw_c1_nonneg (P : Params N d) (a : Fin N → ℝ) : 0 ≤ c1 P a := by
  unfold c1
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (P.hμ i).le)
theorem pw_q_ge (P : Params N d) (s z : ℝ) : P.h ≤ qSB P s z := by
  unfold qSB
  have := P.hr; have := P.hp
  nlinarith [sq_nonneg z, sq_nonneg (z - delta P * (P.T - s))]
theorem pw_G_nonneg (P : Params N d) (s z : ℝ) :
    0 ≤ muBar P * (negp z + delta P * (P.T - s)) ^ 2 - 2 * Hv P (-(qSB P s z)) := by
  have h1 := pw_hv_nonneg P (qSB P s z) (P.hh.le.trans (pw_q_ge P s z))
  have h2 := mul_nonneg (pw_muBar_nonneg P) (sq_nonneg (negp z + delta P * (P.T - s)))
  linarith
theorem pw_iInf_le (P : Params N d) (s z : ℝ) :
    (⨅ z' : ℝ, (muBar P * (negp z' + delta P * (P.T - s)) ^ 2 - 2 * Hv P (-(qSB P s z'))))
      ≤ muBar P * (negp z + delta P * (P.T - s)) ^ 2 - 2 * Hv P (-(qSB P s z)) :=
  ciInf_le ⟨0, by rintro _ ⟨z', rfl⟩; exact pw_G_nonneg P s z'⟩ z
theorem pw_negp_of_nonneg (x : ℝ) (hx : 0 ≤ x) : negp x = 0 := by
  unfold negp; exact max_eq_left (by linarith)
theorem pw_negp_of_nonpos (x : ℝ) (hx : x ≤ 0) : negp x = -x := by
  unfold negp; exact max_eq_right (by linarith)
theorem pw_caseB_pos (δ τ y : ℝ) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) (hy : 0 ≤ y) :
    (0 : ℝ) ^ 2 + 2 * δ * τ * 0 ≤ y ^ 2 + 2 * δ * τ * y := by
  have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hδ) hτ) hy
  nlinarith [sq_nonneg y]
theorem pw_caseB_neg (b δ τ y : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hy0 : 0 ≤ y) (hδ : δ ≤ 0)
    (hτ : 0 ≤ τ) (hyz : y ≤ -(b * δ * τ)) :
    (-(b * δ * τ)) ^ 2 + 2 * δ * τ * (-(b * δ * τ)) ≤ y ^ 2 + 2 * δ * τ * y := by
  have hdt : δ * τ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hδ hτ
  have h1 : 0 ≤ -(b * δ * τ) - y := by linarith
  have h2 : y + -(b * δ * τ) + 2 * (δ * τ) ≤ 0 := by
    have : -(b * δ * τ) + δ * τ ≤ 0 := by
      have := mul_nonneg (sub_nonneg.mpr hb1) (neg_nonneg.mpr hdt)
      nlinarith
    linarith
  have := mul_nonpos_of_nonneg_of_nonpos h1 h2
  nlinarith
theorem pw_caseB_y (p r δ τ y : ℝ) (hp : 0 < p) (hr : 0 < r) (hX : (r + p) * y + p * δ * τ < 0) :
    y ≤ -(p / (r + p) * δ * τ) := by
  have hS : 0 < r + p := by linarith
  rw [show -(p / (r + p) * δ * τ) = -(p * δ * τ) / (r + p) by ring, le_div_iff₀ hS]
  linarith
theorem psi_ge (P : Params N d) (s : ℝ) (hs : s ≤ P.T) (a : Fin N → ℝ) (ha : a ∈ EffA P)
    (b : Fin d → ℝ) (hb : b ∈ EffB P) :
    -(rho P * mSB P s) ≤ Psi P s a b := by
  have hS : 0 < P.r + P.p := add_pos P.hr P.hp
  have hρ : 0 < rho P := by unfold rho; exact div_pos (mul_pos P.hr P.hp) hS
  set e := ∑ i, a i with he_def
  set u := sigmaSq P b with hu_def
  set τ := P.T - s with hτ_def
  have hτ : 0 ≤ τ := by rw [hτ_def]; linarith
  have hu0 : 0 ≤ u := pw_sig_nonneg P b hb
  obtain ⟨he0, heA⟩ := pw_e_mem P a ha
  have hc1 := pw_c1_ge P a
  have hc1n := pw_c1_nonneg P a
  have hμ0 := pw_muBar_nonneg P
  suffices h : ∃ z : ℝ, rho P * (muBar P * (negp z + delta P * τ) ^ 2 + c2 P b
      + qSB P s z * u - muBar P * delta P ^ 2 * τ ^ 2) ≤ 2 * Psi P s a b by
    obtain ⟨z, hz⟩ := h
    have hI := pw_iInf_le P s z
    have hG := pw_hv_le P (qSB P s z) (P.hh.le.trans (pw_q_ge P s z)) b hb
    unfold mSB
    rw [← hτ_def] at hI ⊢
    have := mul_le_mul_of_nonneg_left hI hρ.le
    have := mul_le_mul_of_nonneg_left hG hρ.le
    nlinarith
  by_cases hA : delta P < 0 ∧ 0 < e ∧ 0 ≤ (P.r + P.p) * e / muBar P + P.p * delta P * τ
  · obtain ⟨hδ, hepos, hX⟩ := hA
    have hμ : 0 < muBar P := by
      rcases hμ0.lt_or_eq with h | h
      · exact h
      · rw [← h] at heA; simp at heA; linarith
    set X := (P.r + P.p) * e / muBar P + P.p * delta P * τ with hX_def
    have hw : wfun P s e = -X := by
      unfold wfun; rw [if_pos ⟨hδ, hepos⟩, max_eq_right hX]
    have hk : kfun P s e u = -X * u / e := by
      unfold kfun; rw [if_pos hepos, hw]
    refine ⟨-(e / muBar P), ?_⟩
    have hneg : negp (-(e / muBar P)) = e / muBar P := by
      rw [pw_negp_of_nonpos _ (by have := div_nonneg he0 hμ.le; linarith), neg_neg]
    have hc1' : e ^ 2 / muBar P ≤ 2 * c1 P a := by
      rw [div_le_iff₀ hμ]; linarith
    have hfac : 0 ≤ 1 + 2 * X * u / e := by
      have : 0 ≤ 2 * X * u / e := div_nonneg (by positivity) hepos.le
      linarith
    have key : 2 * Psi P s a b - rho P * (muBar P * (negp (-(e / muBar P)) + delta P * τ) ^ 2
        + c2 P b + qSB P s (-(e / muBar P)) * u - muBar P * delta P ^ 2 * τ ^ 2)
        = rho P * (2 * c1 P a - e ^ 2 / muBar P) * (1 + 2 * X * u / e) := by
      rw [hneg]
      simp only [Psi, ← he_def, ← hu_def, ← hτ_def, hw, hk, qSB, rho, bco, hX_def]
      field_simp
      ring
    have : 0 ≤ rho P * (2 * c1 P a - e ^ 2 / muBar P) * (1 + 2 * X * u / e) :=
      mul_nonneg (mul_nonneg hρ.le (by linarith)) hfac
    linarith
  · have hw : wfun P s e = 0 := by
      unfold wfun
      split_ifs with h
      · have hX : (P.r + P.p) * e / muBar P + P.p * delta P * (P.T - s) < 0 := by
          by_contra hc; exact hA ⟨h.1, h.2, by rw [hτ_def]; linarith⟩
        rw [max_eq_left hX.le, neg_zero]
      · rfl
    have hk : kfun P s e u = 0 := by
      unfold kfun; split_ifs <;> simp [hw]
    refine ⟨bco P * delta P * τ, ?_⟩
    have hq : qSB P s (bco P * delta P * τ) = P.h + rho P * delta P ^ 2 * τ ^ 2 := by
      simp only [qSB, rho, bco, ← hτ_def]; field_simp; ring
    have key : 2 * Psi P s a b - rho P * (muBar P * (negp (bco P * delta P * τ) + delta P * τ) ^ 2
        + c2 P b + qSB P s (bco P * delta P * τ) * u - muBar P * delta P ^ 2 * τ ^ 2)
        = rho P * (2 * c1 P a + 2 * delta P * τ * e
            - (muBar P * negp (bco P * delta P * τ) ^ 2
              + 2 * muBar P * delta P * τ * negp (bco P * delta P * τ))) := by
      rw [hq]
      simp only [Psi, ← he_def, ← hu_def, ← hτ_def, hw, hk]
      ring
    have hb0 : 0 < bco P := by unfold bco; exact div_pos P.hp hS
    have hb1 : bco P ≤ 1 := by unfold bco; rw [div_le_one hS]; linarith [P.hr]
    suffices hm : muBar P * negp (bco P * delta P * τ) ^ 2
        + 2 * muBar P * delta P * τ * negp (bco P * delta P * τ) ≤ 2 * c1 P a + 2 * delta P * τ * e by
      have := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hm) hρ.le
      linarith
    rcases hμ0.lt_or_eq with hμ | hμ
    · have hc1' : e ^ 2 / muBar P ≤ 2 * c1 P a := by
        rw [div_le_iff₀ hμ]; linarith
      set y := e / muBar P with hy
      have hey : e = muBar P * y := by rw [hy]; field_simp
      have hy0 : 0 ≤ y := div_nonneg he0 hμ.le
      have he2 : e ^ 2 / muBar P = muBar P * y ^ 2 := by rw [hey]; field_simp
      rw [he2] at hc1'
      suffices hm : negp (bco P * delta P * τ) ^ 2 + 2 * delta P * τ * negp (bco P * delta P * τ)
          ≤ y ^ 2 + 2 * delta P * τ * y by
        have h1 := mul_le_mul_of_nonneg_left hm hμ.le
        have h2 : muBar P * (y ^ 2 + 2 * delta P * τ * y) = muBar P * y ^ 2 + 2 * delta P * τ * e := by
          rw [hey]; ring
        have h3 : muBar P * (negp (bco P * delta P * τ) ^ 2 + 2 * delta P * τ * negp (bco P * delta P * τ))
            = muBar P * negp (bco P * delta P * τ) ^ 2
              + 2 * muBar P * delta P * τ * negp (bco P * delta P * τ) := by ring
        linarith
      rcases le_or_gt 0 (delta P) with hδ | hδ
      · rw [pw_negp_of_nonneg _ (by positivity)]
        exact pw_caseB_pos (delta P) τ y hδ hτ hy0
      · rw [pw_negp_of_nonpos _ (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hb0.le hδ.le) hτ)]
        have hyz : y ≤ -(bco P * delta P * τ) := by
          by_cases he : 0 < e
          · have hX : (P.r + P.p) * e / muBar P + P.p * delta P * τ < 0 := by
              by_contra hc; exact hA ⟨hδ, he, not_lt.mp hc⟩
            have : (P.r + P.p) * e / muBar P = (P.r + P.p) * y := by rw [hy]; ring
            rw [this] at hX
            exact pw_caseB_y P.p P.r (delta P) τ y P.hp P.hr hX
          · have : y = 0 := by rw [hy, le_antisymm (not_lt.mp he) he0, zero_div]
            rw [this]
            have := mul_nonpos_of_nonneg_of_nonpos hb0.le (mul_nonpos_of_nonpos_of_nonneg hδ.le hτ)
            linarith [mul_assoc (bco P) (delta P) τ]
        exact pw_caseB_neg (bco P) (delta P) τ y hb0.le hb1 hy0 hδ.le hτ hyz
    · rw [← hμ]
      have : e = 0 := le_antisymm (by rw [← hμ] at heA; simpa using heA) he0
      rw [this]; nlinarith
theorem wfun_abs_le (P : Params N d) (s e : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ P.T) (he0 : 0 ≤ e)
    (he : e ≤ muBar P * P.Amax) :
    |wfun P s e| ≤ (P.r + P.p) * P.Amax + P.p * |delta P| * P.T := by
  have hS : 0 < P.r + P.p := add_pos P.hr P.hp
  unfold wfun
  split_ifs with h
  · obtain ⟨hδ, he0'⟩ := h
    have hμ : 0 < muBar P := by
      by_contra hc
      have hc := not_lt.mp hc
      have : muBar P * P.Amax ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc P.hAmax.le
      linarith
    have h1 : e / muBar P ≤ P.Amax := by rw [div_le_iff₀ hμ]; linarith
    have h2 : P.p * delta P * (P.T - s) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos P.hp.le hδ.le) (by linarith)
    have h3 : (P.r + P.p) * e / muBar P ≤ (P.r + P.p) * P.Amax := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1 hS.le
    have h4 : 0 ≤ P.p * |delta P| * P.T :=
      mul_nonneg (mul_nonneg P.hp.le (abs_nonneg _)) P.hT.le
    rw [abs_neg, abs_of_nonneg (le_max_left _ _)]
    apply max_le
    · have : 0 ≤ (P.r + P.p) * P.Amax := mul_nonneg hS.le P.hAmax.le
      linarith
    · linarith
  · simp only [abs_zero]
    have : 0 ≤ (P.r + P.p) * P.Amax := mul_nonneg hS.le P.hAmax.le
    have h4 : 0 ≤ P.p * |delta P| * P.T :=
      mul_nonneg (mul_nonneg P.hp.le (abs_nonneg _)) P.hT.le
    linarith
theorem kfun_abs_le (P : Params N d) (s e u : ℝ) (hs : s ≤ P.T) (he0 : 0 ≤ e) (hu : 0 ≤ u) :
    |kfun P s e u| ≤ (P.r + P.p) / muBar P * u := by
  unfold kfun
  split_ifs with he
  · have hw : wfun P s e ≤ 0 := by
      unfold wfun; split_ifs
      · exact neg_nonpos.mpr (le_max_left _ _)
      · exact le_rfl
    have h1 := pw_wfun_neg_le P s e hs he0
    rw [abs_div, abs_mul, abs_of_nonpos hw, abs_of_nonneg hu, abs_of_pos he, div_le_iff₀ he]
    calc -wfun P s e * u ≤ (P.r + P.p) * e / muBar P * u := mul_le_mul_of_nonneg_right h1 hu
      _ = (P.r + P.p) / muBar P * u * e := by ring
  · simp only [abs_zero]
    exact mul_nonneg (div_nonneg (add_pos P.hr P.hp).le (pw_muBar_nonneg P)) hu
theorem kfun_mul (P : Params N d) (s e u : ℝ) : kfun P s e u * e = wfun P s e * u := by
  unfold kfun
  split_ifs with he
  · field_simp
  · have : wfun P s e = 0 := by unfold wfun; rw [if_neg (fun h => he h.2)]
    simp [this]
theorem wfun_nonpos (P : Params N d) (s e : ℝ) : wfun P s e ≤ 0 := by
  unfold wfun; split_ifs
  · exact neg_nonpos.mpr (le_max_left _ _)
  · exact le_rfl
theorem kfun_nonpos (P : Params N d) (s e u : ℝ) (hu : 0 ≤ u) : kfun P s e u ≤ 0 := by
  unfold kfun; split_ifs with he
  · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (wfun_nonpos P s e) hu) he.le
  · exact le_rfl
theorem measurable_wfun (P : Params N d) : Measurable (fun x : ℝ × ℝ => wfun P x.1 x.2) := by
  unfold wfun
  by_cases hδ : delta P < 0
  · simp only [hδ, true_and]
    refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
    fun_prop
  · simp only [hδ, false_and, if_false]
    exact measurable_const
theorem measurable_kfun (P : Params N d) :
    Measurable (fun x : ℝ × ℝ × ℝ => kfun P x.1 x.2.1 x.2.2) := by
  unfold kfun
  refine Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)) ?_
    measurable_const
  have hw : Measurable (fun x : ℝ × ℝ × ℝ => wfun P x.1 x.2.1) :=
    (measurable_wfun P).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact (hw.mul (measurable_snd.comp measurable_snd)).div (measurable_fst.comp measurable_snd)
noncomputable def pw_G (P : Params N d) (s z : ℝ) : ℝ :=
  muBar P * (negp z + delta P * (P.T - s)) ^ 2 - 2 * Hv P (-(qSB P s z))
theorem pw_mSB_eq (P : Params N d) (s : ℝ) :
    mSB P s = (1 / 2) * muBar P * delta P ^ 2 * (P.T - s) ^ 2 - (1 / 2) * ⨅ z : ℝ, pw_G P s z :=
  rfl
theorem pw_min (P : Params N d) (s : ℝ) :
    ∃ z : ℝ, (∀ z', pw_G P s z ≤ pw_G P s z') ∧ |z| ≤ |delta P * (P.T - s)| ∧
      negp z ≤ negp (delta P * (P.T - s)) := by
  have hS : 0 < P.r + P.p := add_pos P.hr P.hp
  have hb0 : 0 < P.p / (P.r + P.p) := div_pos P.hp hS
  have hb1 : P.p / (P.r + P.p) ≤ 1 := by rw [div_le_one hS]; linarith [P.hr]
  set y := delta P * (P.T - s) with hy
  have hG : ∀ z, pw_G P s z =
      F0 P (P.h - 0 + P.r * z ^ 2 + P.p * (z - y) ^ 2) + muBar P * (negp z + y) ^ 2 := by
    intro z
    have h1 := ((lemmaA1_F0 P).1 (P.h - 0 + P.r * z ^ 2 + P.p * (z - y) ^ 2))
    rw [h1.1, h1.2]
    unfold pw_G qSB
    rw [sub_zero, ← hy]
    ring
  have hA := propA4_ii_minimiser P y 0
  simp only at hA
  rcases le_total 0 y with h0 | h0
  · refine ⟨P.p / (P.r + P.p) * y, ?_, ?_, ?_⟩
    · intro z'
      rw [hG, hG]
      exact (isMinOn_iff.mp (hA.1 h0)) z' (Set.mem_univ _)
    · rw [abs_mul, abs_of_pos hb0]
      calc P.p / (P.r + P.p) * |y| ≤ 1 * |y| := mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
        _ = |y| := one_mul _
    · rw [pw_negp_of_nonneg _ (mul_nonneg hb0.le h0)]
      unfold negp; exact le_max_left _ _
  · obtain ⟨z, ⟨hz1, hz2⟩, hz⟩ := hA.2 h0
    refine ⟨z, ?_, ?_, ?_⟩
    · intro z'
      rw [hG, hG]
      exact (isMinOn_iff.mp hz) z' (Set.mem_univ _)
    · have : P.p / (P.r + P.p) * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb0.le h0
      rw [abs_of_nonpos (by linarith), abs_of_nonpos h0]; linarith
    · have : P.p / (P.r + P.p) * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb0.le h0
      rw [pw_negp_of_nonpos _ (by linarith), pw_negp_of_nonpos _ h0]; linarith
theorem pw_G_bdd (P : Params N d) (s : ℝ) : BddBelow (Set.range (pw_G P s)) :=
  ⟨0, by rintro _ ⟨z', rfl⟩; exact pw_G_nonneg P s z'⟩
theorem pw_iInf_eq (P : Params N d) (s z : ℝ) (hz : ∀ z', pw_G P s z ≤ pw_G P s z') :
    (⨅ z' : ℝ, pw_G P s z') = pw_G P s z :=
  le_antisymm (ciInf_le (pw_G_bdd P s) z) (le_ciInf hz)
theorem pw_F_contOn (P : Params N d) :
    ContinuousOn (fun q : ℝ => -2 * Hv P (-q)) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro q hq ε hε
  set S := ∑ j, P.σ j ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  refine ⟨ε / (S + 1), div_pos hε (by linarith), fun q' hq' hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  have h := pw_hv_abs P q q' hq hq'
  rw [abs_sub_comm q' q] at hd
  have h2 : S * |q' - q| ≤ S * (ε / (S + 1)) :=
    mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hd.le) hS
  have h3 : S * (ε / (S + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  linarith
theorem pw_G_cont (P : Params N d) : Continuous (fun x : ℝ × ℝ => pw_G P x.1 x.2) := by
  unfold pw_G
  have hq : Continuous (fun x : ℝ × ℝ => qSB P x.1 x.2) := by unfold qSB; fun_prop
  have hF : Continuous (fun x : ℝ × ℝ => -2 * Hv P (-(qSB P x.1 x.2))) :=
    (pw_F_contOn P).comp_continuous hq fun x => Set.mem_Ici.mpr (P.hh.le.trans (pw_q_ge P x.1 x.2))
  have hn : Continuous negp := by unfold negp; fun_prop
  have h1 : Continuous (fun x : ℝ × ℝ => muBar P * (negp x.2 + delta P * (P.T - x.1)) ^ 2) := by
    fun_prop
  have : (fun x : ℝ × ℝ => muBar P * (negp x.2 + delta P * (P.T - x.1)) ^ 2 - 2 * Hv P (-qSB P x.1 x.2))
      = fun x => muBar P * (negp x.2 + delta P * (P.T - x.1)) ^ 2 + -2 * Hv P (-(qSB P x.1 x.2)) := by
    funext x; ring
  rw [this]
  exact h1.add hF
theorem mSB_continuous (P : Params N d) : Continuous (mSB P) := by
  rw [continuous_iff_continuousAt]
  intro s0
  set R0 := |s0| + 1
  set R := |delta P| * (|P.T| + R0)
  set K := Set.Icc (-R) R
  have hK : IsCompact K := isCompact_Icc
  have hc : Continuous fun s => (1 / 2) * muBar P * delta P ^ 2 * (P.T - s) ^ 2
      - (1 / 2) * sInf ((fun z => pw_G P s z) '' K) := by
    have := hK.continuous_sInf (f := fun s z => pw_G P s z) (pw_G_cont P)
    fun_prop
  refine (hc.continuousAt (x := s0)).congr ?_
  have hU : Set.Ioo (-R0) R0 ∈ 𝓝 s0 := by
    apply Ioo_mem_nhds
    · have := neg_abs_le s0; linarith
    · have := le_abs_self s0; linarith
  filter_upwards [hU] with s hs
  rw [pw_mSB_eq]
  obtain ⟨z, hz, hzb, -⟩ := pw_min P s
  rw [pw_iInf_eq P s z hz]
  have hzK : z ∈ K := by
    have h1 : |delta P * (P.T - s)| ≤ R := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have : |s| ≤ R0 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
      calc |P.T - s| ≤ |P.T| + |s| := abs_sub _ _
        _ ≤ |P.T| + R0 := by linarith
    exact abs_le.mp (hzb.trans h1)
  have : sInf ((fun z => pw_G P s z) '' K) = pw_G P s z := by
    apply IsLeast.csInf_eq
    refine ⟨⟨z, hzK, rfl⟩, ?_⟩
    rintro _ ⟨z', -, rfl⟩
    exact hz z'
  rw [this]
theorem pw_ahat (P : Params N d) (z : ℝ) :
    (∑ i, ahat P z i) = muBar P * min (negp z) P.Amax ∧
      c1 P (ahat P z) = (1 / 2) * muBar P * min (negp z) P.Amax ^ 2 := by
  constructor
  · unfold ahat muBar; rw [Finset.sum_mul]
  · unfold c1 ahat muBar
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (P.hμ i).ne'
    field_simp
theorem pw_bhat_F (P : Params N d) (q : ℝ) :
    c2 P (bhat P (-q)) + q * sigmaSq P (bhat P (-q)) = -2 * Hv P (-q) := by
  have h := ((lemmaA1_F0 P).1 q).2
  unfold f0 sigmaHatSq c2hat at h
  linarith
theorem pw_obj_le (P : Params N d) (s0 s z : ℝ) (hs0 : s0 ∈ Set.Icc 0 P.T)
    (hs : s ∈ Set.Icc 0 P.T) (hz : ∀ z', pw_G P s0 z ≤ pw_G P s0 z') (hzA : negp z ≤ P.Amax)
    (hzb : |z| ≤ |delta P| * P.T) :
    obj P s z (-(qSB P s0 z)) ≤ -mSB P s0 +
      (muBar P * P.Amax * |delta P| + 2 * P.p * (∑ j, P.σ j ^ 2) * delta P ^ 2 * P.T) * |s - s0| := by
  set S := ∑ j, P.σ j ^ 2 with hS_def
  set m := negp z with hm_def
  have hm0 : 0 ≤ m := le_max_left _ _
  have hmin : min (negp z) P.Amax = m := min_eq_left hzA
  obtain ⟨hsum, hc1⟩ := pw_ahat P z
  rw [hmin] at hsum hc1
  set q0 := qSB P s0 z with hq0
  set qs := qSB P s z with hqs
  set β := bhat P (-q0) with hβ
  have hβm : β ∈ EffB P := ((prop2_1_best_response P).2.1 (-q0)).1
  have hσ0 := pw_sig_nonneg P β hβm
  have hσ1 := pw_sig_le P β hβm
  have hF := pw_bhat_F P q0
  rw [← hβ] at hF
  have hmSB : mSB P s0 = (1 / 2) * muBar P * delta P ^ 2 * (P.T - s0) ^ 2
      - (1 / 2) * (muBar P * (m + delta P * (P.T - s0)) ^ 2 - 2 * Hv P (-q0)) := by
    rw [pw_mSB_eq, pw_iInf_eq P s0 z hz]; rfl
  have key : obj P s z (-q0) = -mSB P s0 + muBar P * m * delta P * (s0 - s)
      + (1 / 2) * ((qs - q0) * sigmaSq P β) := by
    rw [hmSB]
    unfold obj
    rw [hsum, hc1, ← hβ, ← hqs]
    linear_combination (1 / 2) * hF
  rw [key]
  have hd : qs - q0 = P.p * (delta P * (s - s0)) *
      (2 * z - delta P * (P.T - s) - delta P * (P.T - s0)) := by
    rw [hqs, hq0]; unfold qSB; ring
  have hw : |2 * z - delta P * (P.T - s) - delta P * (P.T - s0)| ≤ 4 * (|delta P| * P.T) := by
    have h1 : |delta P * (P.T - s)| ≤ |delta P| * P.T := by
      rw [abs_mul]; apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1]
    have h2 : |delta P * (P.T - s0)| ≤ |delta P| * P.T := by
      rw [abs_mul]; apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_of_nonneg (by linarith [hs0.2])]; linarith [hs0.1]
    calc |2 * z - delta P * (P.T - s) - delta P * (P.T - s0)|
        ≤ |2 * z| + |delta P * (P.T - s)| + |delta P * (P.T - s0)| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ 4 * (|delta P| * P.T) := by
          rw [abs_mul, abs_two]; linarith
  have hqd : |qs - q0| ≤ P.p * |delta P| * |s - s0| * (4 * (|delta P| * P.T)) := by
    rw [hd, abs_mul, abs_mul, abs_mul, abs_of_pos P.hp]
    have := mul_nonneg (mul_nonneg P.hp.le (abs_nonneg (delta P))) (abs_nonneg (s - s0))
    calc P.p * (|delta P| * |s - s0|) * |2 * z - delta P * (P.T - s) - delta P * (P.T - s0)|
        = P.p * |delta P| * |s - s0| * |2 * z - delta P * (P.T - s) - delta P * (P.T - s0)| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw this
  have hb1 : muBar P * m * delta P * (s0 - s) ≤ muBar P * P.Amax * |delta P| * |s - s0| := by
    have h := le_abs_self (muBar P * m * delta P * (s0 - s))
    have h2 : |muBar P * m * delta P * (s0 - s)| = muBar P * m * |delta P| * |s - s0| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pw_muBar_nonneg P), abs_of_nonneg hm0,
        abs_sub_comm]
    have h3 : muBar P * m * |delta P| * |s - s0| ≤ muBar P * P.Amax * |delta P| * |s - s0| := by
      have := mul_nonneg (abs_nonneg (delta P)) (abs_nonneg (s - s0))
      have h4 : muBar P * m ≤ muBar P * P.Amax := mul_le_mul_of_nonneg_left hzA (pw_muBar_nonneg P)
      calc muBar P * m * |delta P| * |s - s0| = (muBar P * m) * (|delta P| * |s - s0|) := by ring
        _ ≤ (muBar P * P.Amax) * (|delta P| * |s - s0|) := mul_le_mul_of_nonneg_right h4 this
        _ = _ := by ring
    linarith
  have hb2 : (1 / 2) * ((qs - q0) * sigmaSq P β) ≤ 2 * P.p * S * delta P ^ 2 * P.T * |s - s0| := by
    have h1 : (qs - q0) * sigmaSq P β ≤ |qs - q0| * S := by
      calc (qs - q0) * sigmaSq P β ≤ |qs - q0| * sigmaSq P β :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hσ0
        _ ≤ |qs - q0| * S := mul_le_mul_of_nonneg_left hσ1 (abs_nonneg _)
    have hS0 : 0 ≤ S := le_trans hσ0 hσ1
    have h2 : |qs - q0| * S ≤ P.p * |delta P| * |s - s0| * (4 * (|delta P| * P.T)) * S :=
      mul_le_mul_of_nonneg_right hqd hS0
    have h3 : P.p * |delta P| * |s - s0| * (4 * (|delta P| * P.T)) * S
        = 4 * (P.p * S * delta P ^ 2 * P.T * |s - s0|) := by
      rw [← sq_abs (delta P)]; ring
    linarith
  linarith
theorem pw_cell (T : ℝ) (hT : 0 < T) (n : ℕ) (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
    (cellIdx T n s : ℝ) * T / 2 ^ n ≤ s ∧ s ≤ (cellIdx T n s : ℝ) * T / 2 ^ n + T / 2 ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  set x := s * 2 ^ n / T with hx
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg hs.1 h2.le) hT.le
  have hsx : s = x * T / 2 ^ n := by rw [hx]; field_simp
  unfold cellIdx
  rw [← hx]
  rcases hx0.lt_or_eq with hpos | hzero
  · have hc : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr hpos))
    have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hc, Nat.cast_one]
    rw [hcast]
    have hle : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have hlt : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
    rw [hsx]
    constructor
    · rw [div_le_div_iff_of_pos_right h2]
      exact mul_le_mul_of_nonneg_right (by linarith) hT.le
    · rw [← add_div, div_le_div_iff_of_pos_right h2]
      have : ((⌈x⌉₊ : ℝ) - 1) * T + T = (⌈x⌉₊ : ℝ) * T := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hle hT.le
  · rw [← hzero]
    simp only [Nat.ceil_zero, Nat.zero_sub, Nat.cast_zero, zero_mul, zero_div, zero_add]
    rw [hsx, ← hzero]; simp only [zero_mul, zero_div, le_refl, true_and]
    positivity
theorem pw_negp_le (δ τ T : ℝ) (hτ0 : 0 ≤ τ) (hτ : τ ≤ T) : negp (δ * τ) ≤ negp δ * T := by
  unfold negp
  have hT : 0 ≤ T := hτ0.trans hτ
  apply max_le (mul_nonneg (le_max_left _ _) hT)
  calc -(δ * τ) = (-δ) * τ := by ring
    _ ≤ max 0 (-δ) * τ := mul_le_mul_of_nonneg_right (le_max_right _ _) hτ0
    _ ≤ max 0 (-δ) * T := mul_le_mul_of_nonneg_left hτ (le_max_left _ _)
theorem pw_obj_lb (P : Params N d) (s z g : ℝ) (hs : s ∈ Set.Icc 0 P.T) :
    -(|delta P| * P.T * (muBar P * P.Amax)) ≤ obj P s z g := by
  unfold obj
  obtain ⟨hsum, hc1⟩ := pw_ahat P z
  have hm0 : 0 ≤ min (negp z) P.Amax := le_min (le_max_left _ _) P.hAmax.le
  have hm1 : min (negp z) P.Amax ≤ P.Amax := min_le_right _ _
  have hμ := pw_muBar_nonneg P
  have hβ : bhat P g ∈ EffB P := ((prop2_1_best_response P).2.1 g).1
  have h1 := pw_c2_nonneg P _ hβ
  have h2 := pw_sig_nonneg P _ hβ
  have h3 : 0 ≤ qSB P s z := P.hh.le.trans (pw_q_ge P s z)
  have h4 := pw_c1_nonneg P (ahat P z)
  have hE : |delta P * (P.T - s) * ∑ i, ahat P z i| ≤ |delta P| * P.T * (muBar P * P.Amax) := by
    rw [hsum, abs_mul, abs_mul, abs_of_nonneg (by linarith [hs.2] : (0:ℝ) ≤ P.T - s),
      abs_of_nonneg (mul_nonneg hμ hm0)]
    apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hs.1]) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hm1 hμ) (mul_nonneg hμ hm0)
      (mul_nonneg (abs_nonneg _) P.hT.le)
  have := neg_abs_le (delta P * (P.T - s) * ∑ i, ahat P z i)
  have := mul_nonneg h3 h2
  nlinarith
theorem pw_obj_cont (P : Params N d) (z g : ℝ) : Continuous (fun s => obj P s z g) := by
  unfold obj qSB
  fun_prop
theorem pw_cellIdx_meas (T : ℝ) (n : ℕ) : Measurable (fun s => cellIdx T n s) := by
  have h : Measurable (fun s : ℝ => ⌈s * 2 ^ n / T⌉₊) :=
    (by fun_prop : Measurable fun s : ℝ => s * 2 ^ n / T).nat_ceil
  exact (measurable_from_nat (f := fun k : ℕ => k - 1)).comp h
theorem pw_step_meas (P : Params N d) (n : ℕ) (z g : ℕ → ℝ) :
    Measurable (fun s => obj P s (stepR P.T n z s) (stepR P.T n g s)) := by
  have hF : Measurable (fun x : ℝ × ℕ => obj P x.1 (z x.2) (g x.2)) := by
    refine measurable_from_prod_countable_left fun k => ?_
    exact (pw_obj_cont P (z k) (g k)).measurable
  have hc : Measurable (fun s : ℝ => (s, cellIdx P.T n s)) :=
    measurable_id.prodMk (pw_cellIdx_meas P.T n)
  have heq : (fun s => obj P s (stepR P.T n z s) (stepR P.T n g s)) =
      (fun x : ℝ × ℕ => obj P x.1 (z x.2) (g x.2)) ∘ (fun s : ℝ => (s, cellIdx P.T n s)) := by
    funext s
    simp only [Function.comp_apply, stepR]
  rw [heq]
  exact hF.comp hc
theorem lower_approx (P : Params N d) (hcap : negp (delta P) * P.T ≤ P.Amax) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ (n : ℕ) (z g : ℕ → ℝ),
      ∫ s in (0 : ℝ)..P.T, obj P s (stepR P.T n z s) (stepR P.T n g s)
        ≤ -(∫ s in (0 : ℝ)..P.T, mSB P s) + ε := by
  have hT := P.hT
  set S := ∑ j, P.σ j ^ 2 with hS_def
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  set C := muBar P * P.Amax * |delta P| + 2 * P.p * S * delta P ^ 2 * P.T with hC_def
  have hC : 0 ≤ C := by
    have := pw_muBar_nonneg P
    have := P.hAmax; have := P.hp
    positivity
  have hcont := mSB_continuous P
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := P.T)).uniformContinuousOn_of_continuous
    hcont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  have hε2 : 0 < ε / (2 * P.T) := by positivity
  obtain ⟨η, hη, hηf⟩ := huc _ hε2
  set δ' := min η (ε / (2 * P.T) / (C + 1)) with hδ'
  have hδ'pos : 0 < δ' := lt_min hη (div_pos hε2 (by linarith))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, P.T / 2 ^ n < δ' := by
    obtain ⟨n, hn⟩ := exists_nat_gt (P.T / δ')
    refine ⟨n, ?_⟩
    have h1 : (n : ℝ) < 2 ^ n := by exact_mod_cast n.lt_two_pow_self
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ'pos] at hn
    nlinarith
  choose zs hzs using fun s => pw_min P s
  set tk : ℕ → ℝ := fun k => (k : ℝ) * P.T / 2 ^ n with htk_def
  refine ⟨n, fun k => zs (tk k), fun k => -(qSB P (tk k) (zs (tk k))), ?_⟩
  set f := fun s => obj P s (stepR P.T n (fun k => zs (tk k)) s)
    (stepR P.T n (fun k => -(qSB P (tk k) (zs (tk k)))) s) with hf_def
  have hpt : ∀ s ∈ Set.Icc 0 P.T, f s ≤ -mSB P s + ε / P.T := by
    intro s hs
    obtain ⟨hk1, hk2⟩ := pw_cell P.T hT n s hs
    have htk : tk (cellIdx P.T n s) ∈ Set.Icc 0 P.T := ⟨by positivity, hk1.trans hs.2⟩
    have hdist : |s - tk (cellIdx P.T n s)| ≤ P.T / 2 ^ n := by
      rw [abs_of_nonneg (by linarith)]; linarith
    obtain ⟨hmin, hzb, hzneg⟩ := hzs (tk (cellIdx P.T n s))
    have hτ0 : 0 ≤ P.T - tk (cellIdx P.T n s) := by linarith [htk.2]
    have hτ1 : P.T - tk (cellIdx P.T n s) ≤ P.T := by linarith [htk.1]
    have hzA : negp (zs (tk (cellIdx P.T n s))) ≤ P.Amax :=
      hzneg.trans ((pw_negp_le _ _ _ hτ0 hτ1).trans hcap)
    have hzb' : |zs (tk (cellIdx P.T n s))| ≤ |delta P| * P.T := by
      refine hzb.trans ?_
      rw [abs_mul, abs_of_nonneg hτ0]
      exact mul_le_mul_of_nonneg_left hτ1 (abs_nonneg _)
    have h1 := pw_obj_le P (tk (cellIdx P.T n s)) s (zs (tk (cellIdx P.T n s))) htk hs hmin hzA hzb'
    have h2 := hηf s hs (tk (cellIdx P.T n s)) htk (by
      rw [Real.dist_eq]; exact lt_of_le_of_lt hdist (lt_of_lt_of_le hn (min_le_left _ _)))
    rw [Real.dist_eq, abs_lt] at h2
    have h3 : C * |s - tk (cellIdx P.T n s)| ≤ ε / (2 * P.T) := by
      have h4 : |s - tk (cellIdx P.T n s)| ≤ ε / (2 * P.T) / (C + 1) :=
        hdist.trans ((le_of_lt hn).trans (min_le_right _ _))
      calc C * |s - tk (cellIdx P.T n s)| ≤ C * (ε / (2 * P.T) / (C + 1)) :=
            mul_le_mul_of_nonneg_left h4 hC
        _ ≤ (C + 1) * (ε / (2 * P.T) / (C + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε2.le (by linarith))
        _ = ε / (2 * P.T) := by field_simp
    have h5 : ε / P.T = ε / (2 * P.T) + ε / (2 * P.T) := by field_simp; ring
    show obj P s (zs (tk (cellIdx P.T n s))) (-(qSB P (tk (cellIdx P.T n s))
      (zs (tk (cellIdx P.T n s))))) ≤ -mSB P s + ε / P.T
    linarith
  have hmeas : Measurable f := pw_step_meas P n _ _
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := P.T)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hfi : IntervalIntegrable f MeasureTheory.volume 0 P.T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    refine Measure.integrableOn_of_bounded (M := max (M + ε / P.T)
      (|delta P| * P.T * (muBar P * P.Amax))) (by simp) hmeas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
    have hs' : s ∈ Set.Icc 0 P.T := ⟨hs.1.le, hs.2⟩
    have h1 := hpt s hs'
    have h2 := pw_obj_lb P s (stepR P.T n (fun k => zs (tk k)) s)
      (stepR P.T n (fun k => -(qSB P (tk k) (zs (tk k)))) s) hs'
    have h3 := hM s hs'
    rw [Real.norm_eq_abs] at h3 ⊢
    have h4 := neg_abs_le (mSB P s)
    rw [abs_le]
    constructor
    · have := le_max_right (M + ε / P.T) (|delta P| * P.T * (muBar P * P.Amax))
      show -(max _ _) ≤ obj P s _ _
      linarith
    · have := le_max_left (M + ε / P.T) (|delta P| * P.T * (muBar P * P.Amax))
      show obj P s _ _ ≤ max _ _
      have : f s ≤ -mSB P s + ε / P.T := h1
      linarith
  have hgi : IntervalIntegrable (fun s => -mSB P s + ε / P.T) MeasureTheory.volume 0 P.T :=
    (hcont.neg.add continuous_const).intervalIntegrable _ _
  calc ∫ s in (0 : ℝ)..P.T, f s ≤ ∫ s in (0 : ℝ)..P.T, (-mSB P s + ε / P.T) :=
        intervalIntegral.integral_mono_on hT.le hfi hgi hpt
    _ = -(∫ s in (0 : ℝ)..P.T, mSB P s) + ε := by
        rw [intervalIntegral.integral_add (f := fun s => -mSB P s) (g := fun _ => ε / P.T)
          (hcont.neg.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_neg, intervalIntegral.integral_const]
        simp only [sub_zero, smul_eq_mul]
        field_simp
end DRX
end DemandResponse.SecondBest


