-- Prove2me | Definitions.hex_ad.hex_59.Def_AutobidSPPE_Lib_LocalStep
-- name    : AutobidSPPE_Lib_LocalStep
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T07:00:13.562522+00:00
-- url     : https://prove2.me/theorems/ad59f4fa-91a4-5fa3-82bb-c7b689446903
-- title:
--   Autobidding SPPE library: local estimates and one prefix-induction step
-- statement:
--   Supporting library (Chen–Morgenstern–Yang, Lemmas 2.11, 2.14, 2.15): local estimates and one level of the prefix induction for conditional equilibria.
--
--   A $k$-prefix conditional equilibrium is a profile $z\in\mathcal Y$ with $z_i=b_i(z_{-i})$ for the first $k$ bidders, the remaining endpoints being parameters.
--
--   1. **Local Lipschitz bound.** Every $k$-prefix equilibrium $x$ close enough to a base equilibrium $z^0$ satisfies $\|x_{<k}-z^0_{<k}\|_\infty\le L_p\|x_{\ge k}-z^0_{\ge k}\|_\infty$.
--   2. **Local slope bound.** If $s_k(z^0)\ge\rho_k/2$, the reduced spending of bidder $k$ along equilibria with the same later endpoints has local slope at least $\gamma-\varepsilon$ for every $\varepsilon>0$.
--   3. **Induction step.** If $k$-prefix equilibria exist uniquely for all parameters in the box and depend $L_p$-Lipschitz on them, then $(k+1)$-prefix equilibria exist uniquely, and the reduced scalar residual of bidder $k$ satisfies the sector bound $\gamma\le q(t)/(t-h)\le b_0$ of Lemma 2.15.
--
--   The local estimates compare with the base point and use only the Fréchet derivative there, the Jacobian determinant bounds and Cramer's rule.
-- source:
--   Chen–Morgenstern–Yang, Convergent Dynamics in Second Price Autobidding Games, STOC 2027 submission #758, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/758.pdf, §2 (pp. 7–24)

import Mathlib
import Definitions.hex_04.hex_25.Def_AutobidSPPE_Lib_ConstES
import Definitions.hex_f7.hex_7f.Def_AutobidSPPE_Lib_DiffB
import Definitions.hex_dc.hex_9e.Def_AutobidSPPE_Lib_LA
import Definitions.hex_62.hex_46.Def_AutobidSPPE_Lib_RespModel
section
namespace AutobidSPPE.FLO
open AutobidSPPE
theorem mulVec_ext {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) (e : Fin n → ℝ)
    (he : ∀ j, j ∉ S → e j = 0) (i : S) :
    (J.submatrix (fun x : S => (x : Fin n)) (fun x : S => (x : Fin n))).mulVec (fun j : S => e j) i =
      J.mulVec e i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by rw [he j hj, mul_zero])]
  exact Finset.sum_coe_sort S (fun j => J i j * e j)
theorem row_bound {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (hrow : ∑ j ∈ Finset.univ.erase i, |J i j| ≤ 1) (w : Fin n → ℝ) (hwi : w i = 0) (M : ℝ)
    (hM : ∀ j, |w j| ≤ M) (hM0 : 0 ≤ M) : |J.mulVec w i| ≤ M := by
  have h1 : J.mulVec w i = ∑ j ∈ Finset.univ.erase i, J i j * w j := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_erase _ (by rw [hwi, mul_zero])]
  rw [h1]
  calc |∑ j ∈ Finset.univ.erase i, J i j * w j| ≤ ∑ j ∈ Finset.univ.erase i, |J i j * w j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.univ.erase i, |J i j| * M := by
        apply Finset.sum_le_sum; intro j _; rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hM j) (abs_nonneg _)
    _ = (∑ j ∈ Finset.univ.erase i, |J i j|) * M := by rw [Finset.sum_mul]
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right hrow hM0
    _ = M := one_mul M
theorem entry_le {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i, ∑ j ∈ Finset.univ.erase i, |J i j| ≤ 1) (hdiag : ∀ i, 0 ≤ J i i ∧ J i i ≤ 1)
    (i j : Fin n) : |J i j| ≤ 1 := by
  by_cases h : j = i
  · subst h; rw [abs_of_nonneg (hdiag j).1]; exact (hdiag j).2
  · exact le_trans (Finset.single_le_sum (f := fun j => |J i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)) (hrow i)
theorem near {n : ℕ} (vbar ρ z0 : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (hJ : HasFDerivAt (fun z : Fin n → ℝ => fun i => endpointSpend z i)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) z0) (η : ℝ) (hη : 0 < η) :
    ∃ r > 0, ∀ x : Fin n → ℝ, ‖x - z0‖ < r →
      (∀ i, |endpointSpend x i - endpointSpend z0 i - J.mulVec (x - z0) i| ≤ η * ‖x - z0‖) ∧
      (∀ i, z0 i < vbar i → x i < vbar i) ∧
      (∀ i, endpointSpend z0 i < ρ i → 2 * ‖x - z0‖ < ρ i - endpointSpend z0 i) := by
  have h1 := hJ.isLittleO.def hη
  have h2 : ∀ᶠ x in nhds z0, ∀ i, z0 i < vbar i → x i < vbar i := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases h : z0 i < vbar i
    · exact (Filter.Tendsto.eventually_lt_const h ((continuous_apply i).tendsto z0)).mono
        fun x hx _ => hx
    · exact Filter.Eventually.of_forall fun x h' => absurd h' h
  have h3 : ∀ᶠ x in nhds z0, ∀ i, endpointSpend z0 i < ρ i →
      2 * ‖x - z0‖ < ρ i - endpointSpend z0 i := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases h : endpointSpend z0 i < ρ i
    · refine Metric.eventually_nhds_iff.2 ⟨(ρ i - endpointSpend z0 i) / 2, by linarith,
        fun y hy _ => ?_⟩
      rw [dist_eq_norm] at hy; linarith
    · exact Filter.Eventually.of_forall fun x h' => absurd h' h
  obtain ⟨r, hr, hall⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and h3))
  refine ⟨r, hr, fun x hx => ?_⟩
  obtain ⟨hA, hB, hC⟩ := hall (by rwa [dist_eq_norm])
  refine ⟨fun i => ?_, hB, hC⟩
  have := norm_le_pi_norm (fun i => endpointSpend x i - endpointSpend z0 i -
      J.mulVec (x - z0) i) i
  rw [Real.norm_eq_abs] at this
  refine le_trans this (le_trans (le_of_eq ?_) hA)
  congr 1
theorem bc {n : ℕ} (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i) (hρ : ∀ i, 0 < ρ i) (k : ℕ)
    (x z0 : Fin n → ℝ) (hx : IsCondEq vbar ρ k x) (hz0 : IsCondEq vbar ρ k z0) (i : Fin n)
    (hi : i.val < k) (h1 : z0 i < vbar i → x i < vbar i)
    (h2 : endpointSpend z0 i < ρ i → endpointSpend x i < ρ i) :
    x i = z0 i ∨ (endpointSpend x i = ρ i ∧ endpointSpend z0 i = ρ i) := by
  have px := fun j => box_pos vbar ρ hvbar hρ x hx.1 j
  have pz := fun j => box_pos vbar ρ hvbar hρ z0 hz0.1 j
  have fx := (EB_fixed_iff vbar ρ hvbar hρ x (fun j => (px j).2.1.le) i (px i).2.2.1).1
    (hx.2 i hi).symm
  have fz := (EB_fixed_iff vbar ρ hvbar hρ z0 (fun j => (pz j).2.1.le) i (pz i).2.2.1).1
    (hz0.2 i hi).symm
  rcases lt_or_eq_of_le (pz i).2.2.1 with hlt | heq
  · exact Or.inr ⟨fx.2.2 (h1 hlt), fz.2.2 hlt⟩
  · rcases lt_or_eq_of_le fz.2.1 with hs | hs
    · left
      rcases lt_or_eq_of_le (px i).2.2.1 with hxl | hxe
      · exact absurd (fx.2.2 hxl) (ne_of_lt (h2 hs))
      · rw [hxe, heq]
    · rcases lt_or_eq_of_le (px i).2.2.1 with hxl | hxe
      · exact Or.inr ⟨fx.2.2 hxl, hs⟩
      · left; rw [hxe, heq]
theorem ratio_ge {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i)
    (y : Fin n → ℝ) (hy : y ∈ endpointBox vbar ρ) (i : Fin n)
    (hs : ρ i / 2 ≤ endpointSpend y i) :
    varrho vhat ρ ≤ endpointSpend y i / y i := by
  have hn1 : 1 ≤ n := by omega
  have hv : ∀ i, 0 < vhat i := fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2
  obtain ⟨-, -, hvr⟩ := varrho_spec hn1 vhat ρ hv hρ
  obtain ⟨hU, hUi⟩ := supU_spec hn1 vhat hv
  obtain ⟨hm, hmi⟩ := rhoMin_spec hn1 ρ hρ
  obtain ⟨-, hy0, hyv, -, -⟩ := box_pos vbar ρ (fun i => (hvbar i).1) hρ y hy i
  have hyU : y i ≤ supU vhat := le_trans hyv (le_trans (hvbar i).2 (hUi i))
  refine le_trans hvr ?_
  rw [div_le_div_iff₀ (by positivity) hy0]
  have := hmi i
  nlinarith
theorem det_lower {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i)
    (z0 : Fin n → ℝ) (hz : z0 ∈ endpointBox vbar ρ) (J : Matrix (Fin n) (Fin n) ℝ)
    (hE : ∀ i, ∑ j, J i j * z0 j = endpointSpend z0 i)
    (hU : ∀ i j, j ≠ i → z0 i ≤ z0 j → J i j * z0 j = - endpointSpend z0 i)
    (hP : ∀ i, ∑ j ∈ Finset.univ.erase i, max (J i j * z0 j) 0 ≤
        endpointSpend z0 i - endpointSpend z0 i ^ 2 / z0 i)
    (I : Finset (Fin n)) (hI : ∀ i ∈ I, ρ i / 2 ≤ endpointSpend z0 i) :
    varrho vhat ρ ^ (2 * I.card) ≤
      (J.submatrix (fun x : I => (x : Fin n)) (fun x : I => (x : Fin n))).det := by
  have hn1 : 1 ≤ n := by omega
  have hv : ∀ i, 0 < vhat i := fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2
  have hpos : ∀ j, 0 < z0 j := fun j => (box_pos vbar ρ (fun i => (hvbar i).1) hρ z0 hz j).2.1
  have h := det_jac_ge z0 (fun i => endpointSpend z0 i) J hpos hE hU hP I
    (fun i _ => ES_pos hn z0 hpos i)
  refine le_trans ?_ h
  obtain ⟨hr0, -, -⟩ := varrho_spec hn1 vhat ρ hv hρ
  rw [pow_mul, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun i _ => by positivity)
  intro i hi
  have := ratio_ge hn vbar vhat ρ hvbar hρ z0 hz i (hI i hi)
  gcongr
theorem solve_bound {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i)
    (z0 : Fin n → ℝ) (hz : z0 ∈ endpointBox vbar ρ) (J : Matrix (Fin n) (Fin n) ℝ)
    (hE : ∀ i, ∑ j, J i j * z0 j = endpointSpend z0 i)
    (hU : ∀ i j, j ≠ i → z0 i ≤ z0 j → J i j * z0 j = - endpointSpend z0 i)
    (hP : ∀ i, ∑ j ∈ Finset.univ.erase i, max (J i j * z0 j) 0 ≤
        endpointSpend z0 i - endpointSpend z0 i ^ 2 / z0 i)
    (hA : ∀ i j, |J i j| ≤ 1)
    (S : Finset (Fin n)) (hS : ∀ i ∈ S, ρ i / 2 ≤ endpointSpend z0 i)
    (e : Fin n → ℝ) (he : ∀ j, j ∉ S → e j = 0) (B : ℝ)
    (hB : ∀ i ∈ S, |J.mulVec e i| ≤ B) :
    ∀ i ∈ S, gammaLow vhat ρ * |e i| ≤ B := by
  intro i hi
  have hn1 : 1 ≤ n := by omega
  have hv : ∀ i, 0 < vhat i := fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2
  obtain ⟨hγ, -, -, hγm, -⟩ := gammaLow_spec hn1 vhat ρ hv hρ
  obtain ⟨hr0, -, -⟩ := varrho_spec hn1 vhat ρ hv hρ
  set A := J.submatrix (fun x : S => (x : Fin n)) (fun x : S => (x : Fin n)) with hAdef
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB i hi)
  have hcr := cramer_bound A (fun a b => hA a b) (fun j : S => e j) _ rfl ⟨i, hi⟩
  have hc : ‖A.mulVec (fun j : S => e j)‖ ≤ B := by
    rw [pi_norm_le_iff_of_nonneg hB0]
    intro j
    rw [Real.norm_eq_abs, mulVec_ext J S e he j]
    exact hB j j.2
  have hdet := det_lower hn vbar vhat ρ hvbar hρ z0 hz J hE hU hP S hS
  have hdpos : 0 < A.det := lt_of_lt_of_le (by positivity) hdet
  rw [abs_of_pos hdpos, Fintype.card_coe] at hcr
  have hcard : S.card ≤ n := by
    simpa using Finset.card_le_univ S
  have hgm := hγm S.card hcard
  have hf : (0 : ℝ) < (S.card.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h1 : gammaLow vhat ρ * |e i| * (S.card.factorial : ℝ) ≤ |e i| * A.det := by
    calc gammaLow vhat ρ * |e i| * (S.card.factorial : ℝ)
        = |e i| * (gammaLow vhat ρ * (S.card.factorial : ℝ)) := by ring
      _ ≤ |e i| * varrho vhat ρ ^ (2 * S.card) := mul_le_mul_of_nonneg_left hgm (abs_nonneg _)
      _ ≤ |e i| * A.det := mul_le_mul_of_nonneg_left hdet (abs_nonneg _)
  have h2 : gammaLow vhat ρ * |e i| * (S.card.factorial : ℝ) ≤ B * (S.card.factorial : ℝ) := by
    calc _ ≤ |e i| * A.det := h1
      _ ≤ (S.card.factorial : ℝ) * ‖A.mulVec (fun j : S => e j)‖ := hcr
      _ ≤ (S.card.factorial : ℝ) * B := mul_le_mul_of_nonneg_left hc hf.le
      _ = B * (S.card.factorial : ℝ) := by ring
  exact le_of_mul_le_mul_right h2 hf
theorem e1_arith (a b c η Δn γ L t ε : ℝ) (hγ : 0 < γ) (hη : 0 ≤ η)
    (hηε : η * (L * (1 / γ + 1)) = ε) (h1 : a ≤ b + c) (h2 : b ≤ η * Δn)
    (h3 : c ≤ η * Δn / γ) (hΔ : Δn ≤ L * |t|) : a ≤ ε * |t| := by
  have hpos : 0 ≤ η * (1 / γ + 1) := by positivity
  have h4 : η * Δn + η * Δn / γ = η * (1 / γ + 1) * Δn := by ring
  have h5 : η * (1 / γ + 1) * Δn ≤ η * (1 / γ + 1) * (L * |t|) :=
    mul_le_mul_of_nonneg_left hΔ hpos
  have h6 : η * (1 / γ + 1) * (L * |t|) = ε * |t| := by rw [← hηε]; ring
  linarith
theorem final_arith (γ σ ε D t : ℝ) (hσ : γ ≤ σ) (hE1 : |D - t * σ| ≤ ε * |t|) :
    (γ - ε) * t ^ 2 ≤ D * t := by
  have h4 := neg_abs_le ((D - t * σ) * t)
  rw [abs_mul] at h4
  have h5 := mul_le_mul_of_nonneg_right hE1 (abs_nonneg t)
  have h6 : |t| * |t| = t ^ 2 := by rw [← abs_mul, abs_mul_self, sq]
  have h7 : γ * t ^ 2 ≤ σ * t ^ 2 := mul_le_mul_of_nonneg_right hσ (sq_nonneg t)
  have h8 : (D - t * σ) * t = D * t - σ * t ^ 2 := by ring
  have h9 : ε * |t| * |t| = ε * t ^ 2 := by rw [mul_assoc, h6]
  have h10 : (γ - ε) * t ^ 2 = γ * t ^ 2 - ε * t ^ 2 := by ring
  linarith
end AutobidSPPE.FLO
namespace AutobidSPPE
theorem loc_lip {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i)
    (k : ℕ) (hk : k < n) (z0 : Fin n → ℝ) (hz0 : IsCondEq vbar ρ k z0) :
    ∃ r > 0, ∀ x : Fin n → ℝ, IsCondEq vbar ρ k x → ‖x - z0‖ < r →
      ‖fun j : {j : Fin n // j.val < k} => x j - z0 j‖ ≤
        Lp vhat ρ * ‖fun j : {j : Fin n // k ≤ j.val} => x j - z0 j‖ := by
  have hn1 : 1 ≤ n := by omega
  have hv : ∀ i, 0 < vhat i := fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2
  have hvb : ∀ i, 0 < vbar i := fun i => (hvbar i).1
  obtain ⟨hγ, -, -, -, -⟩ := gammaLow_spec hn1 vhat ρ hv hρ
  obtain ⟨hLp2, hLpγ⟩ := Lp_spec hn1 vhat ρ hv hρ
  have hz0pos : ∀ j, 0 < z0 j := fun j => (box_pos vbar ρ hvb hρ z0 hz0.1 j).2.1
  obtain ⟨J, hJ, hE, hU, hP, hrow, hdiag⟩ := ES_jac hn z0 hz0pos
  have hA := FLO.entry_le J hrow hdiag
  obtain ⟨r, hr, hnear⟩ := FLO.near vbar ρ z0 J hJ (gammaLow vhat ρ / 2) (by positivity)
  refine ⟨r, hr, fun x hx hxr => ?_⟩
  obtain ⟨hrem, hcap, hsp⟩ := hnear x hxr
  set Mpre := ‖fun j : {j : Fin n // j.val < k} => x j - z0 j‖ with hMpre
  set Msuf := ‖fun j : {j : Fin n // k ≤ j.val} => x j - z0 j‖ with hMsuf
  have hMpre0 : 0 ≤ Mpre := norm_nonneg _
  have hMsuf0 : 0 ≤ Msuf := norm_nonneg _
  have hpre_le : ∀ j : Fin n, j.val < k → |x j - z0 j| ≤ Mpre := fun j hj => by
    have := norm_le_pi_norm (fun j : {j : Fin n // j.val < k} => x j - z0 j) ⟨j, hj⟩
    rwa [Real.norm_eq_abs] at this
  have hsuf_le : ∀ j : Fin n, k ≤ j.val → |x j - z0 j| ≤ Msuf := fun j hj => by
    have := norm_le_pi_norm (fun j : {j : Fin n // k ≤ j.val} => x j - z0 j) ⟨j, hj⟩
    rwa [Real.norm_eq_abs] at this
  have hΔ : ‖x - z0‖ ≤ max Mpre Msuf := by
    rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left hMpre0)]
    intro j; rw [Real.norm_eq_abs, Pi.sub_apply]
    by_cases hj : j.val < k
    · exact le_trans (hpre_le j hj) (le_max_left _ _)
    · exact le_trans (hsuf_le j (by omega)) (le_max_right _ _)
  have hxnn : ∀ j, 0 ≤ x j := fun j => (box_pos vbar ρ hvb hρ x hx.1 j).2.1.le
  have hznn : ∀ j, 0 ≤ z0 j := fun j => (hz0pos j).le
  have hbc : ∀ i : Fin n, i.val < k → x i = z0 i ∨
      (endpointSpend x i = ρ i ∧ endpointSpend z0 i = ρ i) := fun i hi =>
    FLO.bc vbar ρ hvb hρ k x z0 hx hz0 i hi (hcap i) (fun h => by
      have h1 := ES_lip2 x z0 hxnn hznn i
      have h2 := hsp i h
      linarith [le_abs_self (endpointSpend x i - endpointSpend z0 i)])
  set S := Finset.univ.filter (fun i : Fin n => i.val < k ∧ x i ≠ z0 i) with hSdef
  have hSρ : ∀ i ∈ S, endpointSpend x i = ρ i ∧ endpointSpend z0 i = ρ i := by
    intro i hi
    rw [hSdef, Finset.mem_filter] at hi
    exact (hbc i hi.2.1).resolve_left hi.2.2
  set e : Fin n → ℝ := fun j => if j ∈ S then x j - z0 j else 0 with hedef
  set w : Fin n → ℝ := fun j => if k ≤ j.val then x j - z0 j else 0 with hwdef
  have hdec : x - z0 = e + w := by
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, hedef, hwdef, hSdef, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hj : j.val < k
    · have hnk : ¬ k ≤ j.val := by omega
      by_cases hxj : x j = z0 j
      · simp [hxj]
      · simp [hj, hxj, hnk]
    · have hnk : k ≤ j.val := by omega
      simp [hj, hnk]
  have hBe : ∀ i ∈ S, |J.mulVec e i| ≤ gammaLow vhat ρ / 2 * ‖x - z0‖ + Msuf := by
    intro i hi
    have hik : i.val < k := by
      rw [hSdef, Finset.mem_filter] at hi; exact hi.2.1
    have h1 := hrem i
    rw [(hSρ i hi).1, (hSρ i hi).2, sub_self, zero_sub, abs_neg, hdec, Matrix.mulVec_add,
      Pi.add_apply] at h1
    have h2 : |J.mulVec w i| ≤ Msuf := by
      refine FLO.row_bound J i (hrow i) w ?_ Msuf (fun j => ?_) hMsuf0
      · simp only [hwdef]; rw [if_neg (by omega)]
      · simp only [hwdef]
        split_ifs with h
        · exact hsuf_le j h
        · simpa using hMsuf0
    calc |J.mulVec e i| = |(J.mulVec e i + J.mulVec w i) - J.mulVec w i| := by ring_nf
      _ ≤ |J.mulVec e i + J.mulVec w i| + |J.mulVec w i| := abs_sub _ _
      _ ≤ _ := by rw [← hdec] at h1; linarith
  have hsol := FLO.solve_bound hn vbar vhat ρ hvbar hρ z0 hz0.1 J hE hU hP hA S
    (fun i hi => by rw [(hSρ i hi).2]; linarith [hρ i]) e
    (fun j hj => by simp [hedef, hj]) _ hBe
  have hpre : gammaLow vhat ρ * Mpre ≤ gammaLow vhat ρ / 2 * ‖x - z0‖ + Msuf := by
    have hB0 : 0 ≤ gammaLow vhat ρ / 2 * ‖x - z0‖ + Msuf := by positivity
    have : Mpre ≤ (gammaLow vhat ρ / 2 * ‖x - z0‖ + Msuf) / gammaLow vhat ρ := by
      rw [hMpre, pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      rw [Real.norm_eq_abs, le_div_iff₀ hγ]
      by_cases hj : (j : Fin n) ∈ S
      · have := hsol j hj
        simp only [hedef, if_pos hj] at this
        linarith
      · have hxj : x j = z0 j := by
          rw [hSdef, Finset.mem_filter] at hj
          by_contra hne; exact hj ⟨Finset.mem_univ _, j.2, hne⟩
        rw [hxj, sub_self, abs_zero, zero_mul]; exact hB0
    rwa [le_div_iff₀ hγ, mul_comm] at this
  rcases le_total Mpre Msuf with hle | hle
  · nlinarith
  · have : ‖x - z0‖ ≤ Mpre := le_trans hΔ (max_le le_rfl hle)
    have h3 : gammaLow vhat ρ / 2 * Mpre ≤ Msuf := by nlinarith
    calc Mpre = Lp vhat ρ * (gammaLow vhat ρ / 2 * Mpre) := by
          rw [← mul_assoc, mul_div_assoc', hLpγ]; ring
      _ ≤ Lp vhat ρ * Msuf := mul_le_mul_of_nonneg_left h3 (by linarith)
end AutobidSPPE
namespace AutobidSPPE
theorem loc_slope {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i)
    (k : ℕ) (hk : k < n)
    (hL : ∀ y z : Fin n → ℝ, IsCondEq vbar ρ k y → IsCondEq vbar ρ k z →
      ‖fun j : {j : Fin n // j.val < k} => y j - z j‖ ≤
        Lp vhat ρ * ‖fun j : {j : Fin n // k ≤ j.val} => y j - z j‖)
    (z0 : Fin n → ℝ) (hz0 : IsCondEq vbar ρ k z0)
    (hhalf : ρ ⟨k, hk⟩ / 2 ≤ endpointSpend z0 ⟨k, hk⟩) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ∀ x : Fin n → ℝ, IsCondEq vbar ρ k x → (∀ j : Fin n, k < j.val → x j = z0 j) →
      |x ⟨k, hk⟩ - z0 ⟨k, hk⟩| < r →
      (gammaLow vhat ρ - ε) * (x ⟨k, hk⟩ - z0 ⟨k, hk⟩) ^ 2 ≤
        (endpointSpend x ⟨k, hk⟩ - endpointSpend z0 ⟨k, hk⟩) * (x ⟨k, hk⟩ - z0 ⟨k, hk⟩) := by
  have hn1 : 1 ≤ n := by omega
  have hv : ∀ i, 0 < vhat i := fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2
  have hvb : ∀ i, 0 < vbar i := fun i => (hvbar i).1
  obtain ⟨hγ, -, -, -, hγ5⟩ := gammaLow_spec hn1 vhat ρ hv hρ
  obtain ⟨hr0', -, -⟩ := varrho_spec hn1 vhat ρ hv hρ
  obtain ⟨hLp2, hLpγ⟩ := Lp_spec hn1 vhat ρ hv hρ
  set γ := gammaLow vhat ρ with hγdef
  set L := Lp vhat ρ with hLdef
  set kk : Fin n := ⟨k, hk⟩ with hkkdef
  have hz0pos : ∀ j, 0 < z0 j := fun j => (box_pos vbar ρ hvb hρ z0 hz0.1 j).2.1
  obtain ⟨J, hJ, hE, hU, hP, hrow, hdiag⟩ := ES_jac hn z0 hz0pos
  have hA := FLO.entry_le J hrow hdiag
  set η := ε / (L * (1 / γ + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hηε : η * (L * (1 / γ + 1)) = ε := by
    rw [hηdef]; field_simp
  obtain ⟨r0, hr0, hnear⟩ := FLO.near vbar ρ z0 J hJ η hη
  refine ⟨r0 / L, by positivity, fun x hx hsuf ht => ?_⟩
  set t := x kk - z0 kk with htdef
  have hsufle : ‖fun j : {j : Fin n // k ≤ j.val} => x j - z0 j‖ ≤ |t| := by
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg t)]
    intro j
    rw [Real.norm_eq_abs]
    by_cases hjk : (j : Fin n).val = k
    · have : (j : Fin n) = kk := Fin.ext hjk
      rw [this]
    · rw [hsuf j (by have := j.2; omega), sub_self, abs_zero]; exact abs_nonneg t
  have hpre := le_trans (hL x z0 hx hz0) (mul_le_mul_of_nonneg_left hsufle (by linarith))
  have hΔ : ‖x - z0‖ ≤ L * |t| := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j; rw [Real.norm_eq_abs, Pi.sub_apply]
    by_cases hj : j.val < k
    · have := norm_le_pi_norm (fun j : {j : Fin n // j.val < k} => x j - z0 j) ⟨j, hj⟩
      rw [Real.norm_eq_abs] at this
      exact le_trans this hpre
    · have := norm_le_pi_norm (fun j : {j : Fin n // k ≤ j.val} => x j - z0 j) ⟨j, by omega⟩
      rw [Real.norm_eq_abs] at this
      have h1 : |t| ≤ L * |t| := le_mul_of_one_le_left (abs_nonneg t) (by linarith)
      exact le_trans this (le_trans hsufle h1)
  have hxr : ‖x - z0‖ < r0 := by
    have : L * |t| < r0 := by
      rw [lt_div_iff₀ (by linarith)] at ht; linarith
    linarith
  obtain ⟨hrem, hcap, hsp⟩ := hnear x hxr
  have hxnn : ∀ j, 0 ≤ x j := fun j => (box_pos vbar ρ hvb hρ x hx.1 j).2.1.le
  have hznn : ∀ j, 0 ≤ z0 j := fun j => (hz0pos j).le
  have hbc : ∀ i : Fin n, i.val < k → x i = z0 i ∨
      (endpointSpend x i = ρ i ∧ endpointSpend z0 i = ρ i) := fun i hi =>
    FLO.bc vbar ρ hvb hρ k x z0 hx hz0 i hi (hcap i) (fun h => by
      have h1 := ES_lip2 x z0 hxnn hznn i
      have h2 := hsp i h
      linarith [le_abs_self (endpointSpend x i - endpointSpend z0 i)])
  by_cases ht0 : t = 0
  · rw [ht0]; simp
  set S := Finset.univ.filter (fun i : Fin n => i.val < k ∧ x i ≠ z0 i) with hSdef
  have hSρ : ∀ i ∈ S, endpointSpend x i = ρ i ∧ endpointSpend z0 i = ρ i := by
    intro i hi
    rw [hSdef, Finset.mem_filter] at hi
    exact (hbc i hi.2.1).resolve_left hi.2.2
  have hSk : ∀ i ∈ S, i.val < k := by
    intro i hi; rw [hSdef, Finset.mem_filter] at hi; exact hi.2.1
  have hkS : kk ∉ S := fun h => by have := hSk kk h; simp [hkkdef] at this
  have hShalf : ∀ i ∈ S, ρ i / 2 ≤ endpointSpend z0 i := fun i hi => by
    rw [(hSρ i hi).2]; linarith [hρ i]
  set A := J.submatrix (fun x : S => (x : Fin n)) (fun x : S => (x : Fin n)) with hAdef
  have hdetA := FLO.det_lower hn vbar vhat ρ hvbar hρ z0 hz0.1 J hE hU hP S hShalf
  have hdpos : 0 < A.det := lt_of_lt_of_le (by positivity) hdetA
  set v : S → ℝ := (A.det)⁻¹ • A.cramer (fun i : S => - J i kk) with hvdef
  have hAv : A.mulVec v = fun i : S => - J i kk := by
    rw [hvdef, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hdpos.ne',
      one_smul]
  set uS : Fin n → ℝ := fun j => if h : j ∈ S then v ⟨j, h⟩ else 0 with huSdef
  set u : Fin n → ℝ := uS + Pi.single kk 1 with hudef
  have hu_k : u kk = 1 := by
    simp [hudef, huSdef, hkS]
  have hu0 : ∀ j, j ∉ S → j ≠ kk → u j = 0 := by
    intro j hj hjk
    simp [hudef, huSdef, hj, hjk]
  have huS : ∀ i ∈ S, J.mulVec u i = 0 := by
    intro i hi
    rw [hudef, Matrix.mulVec_add, Matrix.mulVec_single_one, Pi.add_apply]
    have h1 := FLO.mulVec_ext J S uS (fun j hj => by simp [huSdef, hj]) ⟨i, hi⟩
    have h2 : (fun j : S => uS j) = v := by
      funext j; simp [huSdef, j.2]
    rw [h2, hAv] at h1
    simp only at h1
    rw [← h1]; simp []
  have hschur := schur_det J S kk hkS u hu_k hu0 huS
  set σ := J.mulVec u kk with hσdef
  have hins : ∀ i ∈ insert kk S, ρ i / 2 ≤ endpointSpend z0 i := by
    intro i hi
    rcases Finset.mem_insert.1 hi with h | h
    · rw [h]; exact hhalf
    · exact hShalf i h
  have hdetI := FLO.det_lower hn vbar vhat ρ hvbar hρ z0 hz0.1 J hE hU hP (insert kk S) hins
  rw [Finset.card_insert_of_notMem hkS] at hdetI
  have hcardI : S.card + 1 ≤ n := by
    have := Finset.card_le_univ (insert kk S)
    rw [Finset.card_insert_of_notMem hkS, Fintype.card_fin] at this; exact this
  have hg := hγ5 S.card hcardI
  have hdetle : A.det ≤ (S.card.factorial : ℝ) := by
    have := abs_det_le_factorial A (fun a b => hA a b)
    rw [Fintype.card_coe] at this
    exact le_trans (le_abs_self _) this
  have hσ : γ ≤ σ := by
    have h1 : γ * A.det ≤ σ * A.det := by
      calc γ * A.det ≤ γ * (S.card.factorial : ℝ) := mul_le_mul_of_nonneg_left hdetle hγ.le
        _ ≤ varrho vhat ρ ^ (2 * (S.card + 1)) := hg
        _ ≤ _ := hdetI
        _ = σ * A.det := hschur.symm
    exact le_of_mul_le_mul_right h1 hdpos
  set e : Fin n → ℝ := (x - z0) - t • u with hedef
  have he0 : ∀ j, j ∉ S → e j = 0 := by
    intro j hj
    by_cases hjk : j = kk
    · rw [hjk, hedef, Pi.sub_apply, Pi.smul_apply, hu_k, smul_eq_mul, mul_one, Pi.sub_apply,
        htdef, sub_self]
    · rw [hedef, Pi.sub_apply, Pi.smul_apply, hu0 j hj hjk, smul_zero, sub_zero, Pi.sub_apply]
      by_cases hjl : j.val < k
      · have : x j = z0 j := by
          by_contra hne
          exact hj (by rw [hSdef, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hjl, hne⟩)
        rw [this, sub_self]
      · have : k < j.val := by
          rcases lt_or_eq_of_le (not_lt.1 hjl) with h | h
          · exact h
          · exact absurd (Fin.ext h.symm) hjk
        rw [hsuf j this, sub_self]
  have hJe : ∀ i, J.mulVec e i = J.mulVec (x - z0) i - t * J.mulVec u i := by
    intro i
    rw [hedef, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have heS : ∀ i ∈ S, |J.mulVec e i| ≤ η * ‖x - z0‖ := by
    intro i hi
    have h1 := hrem i
    rw [(hSρ i hi).1, (hSρ i hi).2, sub_self, zero_sub, abs_neg] at h1
    rw [hJe i, huS i hi, mul_zero, sub_zero]; exact h1
  have hsol := FLO.solve_bound hn vbar vhat ρ hvbar hρ z0 hz0.1 J hE hU hP hA S hShalf e he0 _ heS
  have hB0 : 0 ≤ η * ‖x - z0‖ / γ := div_nonneg (mul_nonneg hη.le (norm_nonneg _)) hγ.le
  have hall : ∀ j, |e j| ≤ η * ‖x - z0‖ / γ := by
    intro j
    by_cases hj : j ∈ S
    · rw [le_div_iff₀ hγ]; have := hsol j hj; linarith
    · rw [he0 j hj, abs_zero]; exact hB0
  have hek : e kk = 0 := he0 kk hkS
  have hJek := FLO.row_bound J kk (hrow kk) e hek _ hall hB0
  have hJxk : J.mulVec (x - z0) kk = J.mulVec e kk + t * σ := by rw [hJe kk]; ring
  set D := endpointSpend x kk - endpointSpend z0 kk with hDdef
  have hremk := hrem kk
  have hE1 : |D - t * σ| ≤ ε * |t| := by
    have h1 : |D - t * σ| ≤ |D - J.mulVec (x - z0) kk| + |J.mulVec e kk| := by
      have : D - t * σ = (D - J.mulVec (x - z0) kk) + J.mulVec e kk := by rw [hJxk]; ring
      rw [this]; exact abs_add_le _ _
    exact FLO.e1_arith _ _ _ _ _ _ _ _ _ hγ hη.le hηε h1 hremk hJek hΔ
  exact FLO.final_arith _ _ _ _ _ hσ hE1
end AutobidSPPE
end

section
namespace AutobidSPPE
namespace FST
open Function Set
theorem growth_abstract {F : ℝ → ℝ} {a b γ θ0 : ℝ} (hγ : 0 < γ) (hF : ContinuousOn F (Icc a b))
    (hloc : ∀ x ∈ Icc a b, θ0 ≤ F x → ∀ ε > 0, ∃ r > 0, ∀ y ∈ Icc a b, |y - x| < r →
      (γ - ε) * (y - x) ^ 2 ≤ (F y - F x) * (y - x))
    {t1 t2 : ℝ} (h1 : t1 ∈ Icc a b) (h2 : t2 ∈ Icc a b) (h12 : t1 ≤ t2) (hf : θ0 ≤ F t1) :
    F t1 + γ * (t2 - t1) ≤ F t2 := by
  have key : ∀ c, 0 < c → c < γ → F t1 + c * (t2 - t1) ≤ F t2 := by
    intro c hc hcγ
    have hsub : Icc t1 t2 ⊆ {x | F t1 + c * (x - t1) ≤ F x} := by
      apply IsClosed.Icc_subset_of_forall_exists_gt
      · have hcont : ContinuousOn (fun x => F x - (F t1 + c * (x - t1))) (Icc t1 t2) :=
          (hF.mono (Icc_subset_Icc h1.1 h2.2)).sub (by fun_prop)
        have hset : {x | F t1 + c * (x - t1) ≤ F x} ∩ Icc t1 t2 =
            Icc t1 t2 ∩ (fun x => F x - (F t1 + c * (x - t1))) ⁻¹' Ici 0 := by
          ext x
          simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_preimage, mem_Ici, sub_nonneg]
          tauto
        rw [hset]
        exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      · show F t1 + c * (t1 - t1) ≤ F t1
        simp
      · rintro x ⟨hxs, hx⟩ y hy
        have hxs' : F t1 + c * (x - t1) ≤ F x := hxs
        have hxI : x ∈ Icc a b := ⟨h1.1.trans hx.1, hx.2.le.trans h2.2⟩
        have hfx : θ0 ≤ F x := by
          have : 0 ≤ c * (x - t1) := mul_nonneg hc.le (by linarith [hx.1])
          linarith
        obtain ⟨r, hr, hloc'⟩ := hloc x hxI hfx (γ - c) (by linarith)
        have hy'x : x < min y (min (x + r / 2) t2) :=
          lt_min hy (lt_min (by linarith) hx.2)
        have hy'2 : min y (min (x + r / 2) t2) ≤ t2 :=
          (min_le_right _ _).trans (min_le_right _ _)
        have hy'r : min y (min (x + r / 2) t2) ≤ x + r / 2 :=
          (min_le_right _ _).trans (min_le_left _ _)
        refine ⟨min y (min (x + r / 2) t2), ?_, hy'x, min_le_left _ _⟩
        set y' := min y (min (x + r / 2) t2) with hy'
        have hy'I : y' ∈ Icc a b := ⟨by linarith [h1.1, hx.1], hy'2.trans h2.2⟩
        have hdist : |y' - x| < r := by
          rw [abs_of_pos (by linarith)]
          linarith
        have h3 := hloc' y' hy'I hdist
        have hpos : 0 < y' - x := by linarith
        have h4 : c * (y' - x) ≤ F y' - F x := by
          have h5 : (c * (y' - x)) * (y' - x) ≤ (F y' - F x) * (y' - x) := by
            have e1 : γ - (γ - c) = c := by ring
            rw [e1] at h3
            have e2 : (c * (y' - x)) * (y' - x) = c * (y' - x) ^ 2 := by ring
            rw [e2]
            exact h3
          exact le_of_mul_le_mul_right h5 hpos
        show F t1 + c * (y' - t1) ≤ F y'
        linarith
    exact hsub ⟨h12, le_rfl⟩
  rcases eq_or_lt_of_le h12 with h | h
  · subst h
    simp
  by_contra hcon
  have hcon' := not_le.1 hcon
  have hd0 : 0 < t2 - t1 := by linarith
  have hg0 : 0 < F t1 + γ * (t2 - t1) - F t2 := by linarith
  set d := t2 - t1 with hd
  set g := F t1 + γ * d - F t2 with hg
  have hgd : 0 < g / (2 * d) := by positivity
  have hc := key (max (γ / 2) (γ - g / (2 * d))) (lt_max_of_lt_left (by linarith))
    (max_lt (by linarith) (by linarith))
  have h6 : (γ - g / (2 * d)) * d ≤ max (γ / 2) (γ - g / (2 * d)) * d :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hd0.le
  have h7 : (γ - g / (2 * d)) * d = γ * d - g / 2 := by
    rw [sub_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hd0.ne']
  linarith
structure Ctx {n : ℕ} (vbar vhat ρ : Fin n → ℝ) (k : ℕ) : Prop where
  hn : 2 ≤ n
  hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i
  hρ : ∀ i, 0 < ρ i
  hEU : ∀ v : Fin n → ℝ, (∀ j : Fin n, k ≤ j.val → endpointFloor vbar ρ j ≤ v j ∧ v j ≤ vbar j) →
      ∃! z : Fin n → ℝ, IsCondEq vbar ρ k z ∧ ∀ j : Fin n, k ≤ j.val → z j = v j
  hL : ∀ y z : Fin n → ℝ, IsCondEq vbar ρ k y → IsCondEq vbar ρ k z →
      ‖fun j : {j : Fin n // j.val < k} => y j - z j‖ ≤
        Lp vhat ρ * ‖fun j : {j : Fin n // k ≤ j.val} => y j - z j‖
noncomputable def Z {n : ℕ} (vbar ρ : Fin n → ℝ) (k : ℕ) (i : Fin n) (v : Fin n → ℝ) (t : ℝ) :
    Fin n → ℝ := by
  classical
  exact if h : ∃ z, IsCondEq vbar ρ k z ∧ ∀ j : Fin n, k ≤ j.val → z j = Function.update v i t j
    then h.choose else v
section
variable {n : ℕ} {vbar vhat ρ : Fin n → ℝ} {k : ℕ}
theorem consts (H : Ctx vbar vhat ρ k) :
    0 < gammaLow vhat ρ ∧ gammaLow vhat ρ ≤ 1 ∧ 2 ≤ Lp vhat ρ ∧ 1 ≤ Lr vhat ρ ∧
    b0 vhat ρ = 1 + Lr vhat ρ * Lp vhat ρ ∧
    (∀ i, gammaLow vhat ρ * vbar i ≤ ρ i / 2) := by
  have hn1 : 1 ≤ n := by have := H.hn; omega
  have hv : ∀ i, 0 < vhat i := fun i => (H.hvbar i).1.trans_le (H.hvbar i).2
  obtain ⟨g0, gv, g1, -, -⟩ := gammaLow_spec hn1 vhat ρ hv H.hρ
  obtain ⟨-, -, vr⟩ := varrho_spec hn1 vhat ρ hv H.hρ
  obtain ⟨U0, hU⟩ := supU_spec hn1 vhat hv
  obtain ⟨m0, hm⟩ := rhoMin_spec hn1 ρ H.hρ
  refine ⟨g0, g1, (Lp_spec hn1 vhat ρ hv H.hρ).1, (Lr_spec hn1 vhat ρ hv H.hρ).1,
    (b0_spec hn1 vhat ρ hv H.hρ).2, fun i => ?_⟩
  have h1 : gammaLow vhat ρ * vbar i ≤ rhoMin ρ / (2 * supU vhat) * supU vhat := by
    apply mul_le_mul (gv.trans vr) ((H.hvbar i).2.trans (hU i)) (H.hvbar i).1.le
    positivity
  have h2 : rhoMin ρ / (2 * supU vhat) * supU vhat = rhoMin ρ / 2 := by
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ U0.ne']
  linarith [hm i]
theorem norm_le_max_presuf (k : ℕ) (x y : Fin n → ℝ) :
    ‖x - y‖ ≤ max ‖fun j : {j : Fin n // j.val < k} => x j - y j‖
      ‖fun j : {j : Fin n // k ≤ j.val} => x j - y j‖ := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 fun j => ?_
  rw [Pi.sub_apply]
  by_cases hj : j.val < k
  · exact le_max_of_le_left
      (norm_le_pi_norm (fun j : {j : Fin n // j.val < k} => x j - y j) ⟨j, hj⟩)
  · exact le_max_of_le_right
      (norm_le_pi_norm (fun j : {j : Fin n // k ≤ j.val} => x j - y j) ⟨j, by omega⟩)
theorem suf_norm_le (hk : k < n) (x y : Fin n → ℝ) (h : ∀ j : Fin n, k < j.val → x j = y j) :
    ‖fun j : {j : Fin n // k ≤ j.val} => x j - y j‖ ≤ |x ⟨k, hk⟩ - y ⟨k, hk⟩| := by
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => ?_
  rcases j with ⟨j, hj⟩
  show ‖x j - y j‖ ≤ _
  rw [Real.norm_eq_abs]
  rcases eq_or_lt_of_le hj with h' | h'
  · have : j = ⟨k, hk⟩ := Fin.ext h'.symm
    subst this
    exact le_rfl
  · rw [h j h', sub_self, abs_zero]
    exact abs_nonneg _
theorem eq_lip (H : Ctx vbar vhat ρ k) (hk : k < n) {x y : Fin n → ℝ}
    (hx : IsCondEq vbar ρ k x) (hy : IsCondEq vbar ρ k y) (h : ∀ j : Fin n, k < j.val → x j = y j) :
    ‖x - y‖ ≤ Lp vhat ρ * |x ⟨k, hk⟩ - y ⟨k, hk⟩| := by
  have hLp := (consts H).2.2.1
  have h1 := H.hL x y hx hy
  have h2 := suf_norm_le hk x y h
  refine (norm_le_max_presuf k x y).trans (max_le ?_ ?_)
  · exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  · calc _ ≤ |x ⟨k, hk⟩ - y ⟨k, hk⟩| := h2
      _ ≤ _ := le_mul_of_one_le_left (abs_nonneg _) (by linarith)
theorem eq_unique (H : Ctx vbar vhat ρ k) (hk : k < n) {x y : Fin n → ℝ}
    (hx : IsCondEq vbar ρ k x) (hy : IsCondEq vbar ρ k y) (h : ∀ j : Fin n, k < j.val → x j = y j)
    (hi : x ⟨k, hk⟩ = y ⟨k, hk⟩) : x = y := by
  have := eq_lip H hk hx hy h
  rw [hi, sub_self, abs_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
theorem Z_spec (H : Ctx vbar vhat ρ k) (hk : k < n) {v : Fin n → ℝ}
    (hv : ∀ j : Fin n, k < j.val → endpointFloor vbar ρ j ≤ v j ∧ v j ≤ vbar j) {t : ℝ}
    (ht : t ∈ Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩)) :
    IsCondEq vbar ρ k (Z vbar ρ k ⟨k, hk⟩ v t) ∧ Z vbar ρ k ⟨k, hk⟩ v t ⟨k, hk⟩ = t ∧
      ∀ j : Fin n, k < j.val → Z vbar ρ k ⟨k, hk⟩ v t j = v j := by
  have hw : ∀ j : Fin n, k ≤ j.val →
      endpointFloor vbar ρ j ≤ update v ⟨k, hk⟩ t j ∧ update v ⟨k, hk⟩ t j ≤ vbar j := by
    intro j hj
    by_cases hjk : j = ⟨k, hk⟩
    · subst hjk
      simpa using ht
    · rw [update_of_ne hjk]
      apply hv j
      rcases eq_or_lt_of_le hj with h | h
      · exact absurd (Fin.ext h.symm) hjk
      · exact h
  have hex : ∃ z, IsCondEq vbar ρ k z ∧ ∀ j : Fin n, k ≤ j.val → z j = update v ⟨k, hk⟩ t j :=
    (H.hEU _ hw).exists
  have hZ : Z vbar ρ k ⟨k, hk⟩ v t = hex.choose := by
    unfold Z
    rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  rw [hZ]
  refine ⟨h1, ?_, fun j hj => ?_⟩
  · rw [h2 _ (le_refl k)]
    simp
  · rw [h2 _ hj.le, update_of_ne]
    intro h
    rw [h] at hj
    exact lt_irrefl _ hj
theorem Z_uniq (H : Ctx vbar vhat ρ k) (hk : k < n) {v : Fin n → ℝ}
    (hv : ∀ j : Fin n, k < j.val → endpointFloor vbar ρ j ≤ v j ∧ v j ≤ vbar j) {x : Fin n → ℝ}
    (hx : IsCondEq vbar ρ k x) (hxv : ∀ j : Fin n, k < j.val → x j = v j) :
    Z vbar ρ k ⟨k, hk⟩ v (x ⟨k, hk⟩) = x := by
  obtain ⟨h1, h2, h3⟩ := Z_spec H hk hv (hx.1 ⟨k, hk⟩)
  exact eq_unique H hk h1 hx (fun j hj => by rw [h3 j hj, hxv j hj]) h2
theorem Z_lip (H : Ctx vbar vhat ρ k) (hk : k < n) {v : Fin n → ℝ}
    (hv : ∀ j : Fin n, k < j.val → endpointFloor vbar ρ j ≤ v j ∧ v j ≤ vbar j) {s t : ℝ}
    (hs : s ∈ Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩))
    (ht : t ∈ Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩)) :
    ‖Z vbar ρ k ⟨k, hk⟩ v s - Z vbar ρ k ⟨k, hk⟩ v t‖ ≤ Lp vhat ρ * |s - t| := by
  obtain ⟨a1, a2, a3⟩ := Z_spec H hk hv hs
  obtain ⟨b1, b2, b3⟩ := Z_spec H hk hv ht
  have := eq_lip H hk a1 b1 (fun j hj => by rw [a3 j hj, b3 j hj])
  rwa [a2, b2] at this
theorem nn_of_box (hvb : ∀ i, 0 < vbar i) (hρ : ∀ i, 0 < ρ i) {z : Fin n → ℝ}
    (hz : z ∈ endpointBox vbar ρ) : ∀ j, 0 ≤ z j :=
  fun j => (box_pos vbar ρ hvb hρ z hz j).2.1.le
theorem resp_le (hvb : ∀ i, 0 < vbar i) (hρ : ∀ i, 0 < ρ i) {z : Fin n → ℝ}
    (hz : z ∈ endpointBox vbar ρ) (i : Fin n) (h : endpointSpend z i ≤ ρ i) :
    z i ≤ endpointResponse vbar ρ z i :=
  (EB_spec vbar ρ hvb hρ z (nn_of_box hvb hρ hz) i).2.2.2.2.1 (z i) (nn_of_box hvb hρ hz i)
    (hz i).2 (by rwa [update_eq_self])
theorem resp_lt (hvb : ∀ i, 0 < vbar i) (hρ : ∀ i, 0 < ρ i) {z : Fin n → ℝ}
    (hz : z ∈ endpointBox vbar ρ) (i : Fin n) (h : ρ i < endpointSpend z i) :
    endpointResponse vbar ρ z i < z i := by
  by_contra hc
  have hc' := not_lt.1 hc
  obtain ⟨-, -, hfe, -⟩ := EB_spec vbar ρ hvb hρ z (nn_of_box hvb hρ hz) i
  have := (ES_own_upper z (nn_of_box hvb hρ hz) i (z i) (endpointResponse vbar ρ z i)
    (nn_of_box hvb hρ hz i) hc').1
  rw [update_eq_self] at this
  linarith
theorem resp_root (hvb : ∀ i, 0 < vbar i) (hρ : ∀ i, 0 < ρ i) {z : Fin n → ℝ}
    (hz : z ∈ endpointBox vbar ρ) (i : Fin n) (h : endpointResponse vbar ρ z i < vbar i) :
    endpointSpend (update z i (endpointResponse vbar ρ z i)) i = ρ i :=
  (EB_spec vbar ρ hvb hρ z (nn_of_box hvb hρ hz) i).2.2.2.1 h
theorem resp_feas (hvb : ∀ i, 0 < vbar i) (hρ : ∀ i, 0 < ρ i) {z : Fin n → ℝ}
    (hz : z ∈ endpointBox vbar ρ) (i : Fin n) :
    endpointSpend (update z i (endpointResponse vbar ρ z i)) i ≤ ρ i :=
  (EB_spec vbar ρ hvb hρ z (nn_of_box hvb hρ hz) i).2.2.1
theorem resp_range (hvb : ∀ i, 0 < vbar i) (hρ : ∀ i, 0 < ρ i) {z : Fin n → ℝ}
    (hz : z ∈ endpointBox vbar ρ) (i : Fin n) :
    0 < endpointFloor vbar ρ i ∧ 2 * endpointFloor vbar ρ i ≤ endpointResponse vbar ρ z i ∧
      endpointResponse vbar ρ z i ≤ vbar i := by
  obtain ⟨h1, h2, -⟩ := EB_spec vbar ρ hvb hρ z (nn_of_box hvb hρ hz) i
  obtain ⟨f0, -, -, f2, -⟩ := box_pos vbar ρ hvb hρ z hz i
  exact ⟨f0, f2 ▸ h1, h2⟩
theorem f_cont (H : Ctx vbar vhat ρ k) (hk : k < n) {v : Fin n → ℝ}
    (hv : ∀ j : Fin n, k < j.val → endpointFloor vbar ρ j ≤ v j ∧ v j ≤ vbar j) :
    ContinuousOn (fun t => endpointSpend (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩)
      (Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩)) := by
  have hvb : ∀ i, 0 < vbar i := fun i => (H.hvbar i).1
  have hLp := (consts H).2.2.1
  have hC : (0 : ℝ) ≤ 2 * Lp vhat ρ := by linarith
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨2 * Lp vhat ρ, hC⟩) fun s hs t ht => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq]
  show _ ≤ 2 * Lp vhat ρ * |s - t|
  calc _ ≤ 2 * ‖Z vbar ρ k ⟨k, hk⟩ v s - Z vbar ρ k ⟨k, hk⟩ v t‖ :=
        ES_lip2 _ _ (nn_of_box hvb H.hρ (Z_spec H hk hv hs).1.1)
          (nn_of_box hvb H.hρ (Z_spec H hk hv ht).1.1) _
    _ ≤ 2 * (Lp vhat ρ * |s - t|) := mul_le_mul_of_nonneg_left (Z_lip H hk hv hs ht) (by norm_num)
    _ = _ := by ring
theorem b_lip (H : Ctx vbar vhat ρ k) (hk : k < n) {v : Fin n → ℝ}
    (hv : ∀ j : Fin n, k < j.val → endpointFloor vbar ρ j ≤ v j ∧ v j ≤ vbar j) {s t : ℝ}
    (hs : s ∈ Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩))
    (ht : t ∈ Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩)) :
    |endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ v s) ⟨k, hk⟩ -
      endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩| ≤
      Lr vhat ρ * Lp vhat ρ * |s - t| := by
  have hLr := (consts H).2.2.2.1
  calc _ ≤ Lr vhat ρ * ‖Z vbar ρ k ⟨k, hk⟩ v s - Z vbar ρ k ⟨k, hk⟩ v t‖ :=
        EB_lip_box H.hn vbar vhat ρ H.hvbar H.hρ _ _ (Z_spec H hk hv hs).1.1
          (Z_spec H hk hv ht).1.1 _
    _ ≤ Lr vhat ρ * (Lp vhat ρ * |s - t|) :=
        mul_le_mul_of_nonneg_left (Z_lip H hk hv hs ht) (by linarith)
    _ = _ := by ring
theorem b_cont (H : Ctx vbar vhat ρ k) (hk : k < n) {v : Fin n → ℝ}
    (hv : ∀ j : Fin n, k < j.val → endpointFloor vbar ρ j ≤ v j ∧ v j ≤ vbar j) :
    ContinuousOn (fun t => endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩)
      (Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩)) := by
  obtain ⟨-, -, hLp, hLr, -⟩ := consts H
  have hC : (0 : ℝ) ≤ Lr vhat ρ * Lp vhat ρ := by positivity
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨Lr vhat ρ * Lp vhat ρ, hC⟩)
    fun s hs t ht => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq]
  exact b_lip H hk hv hs ht
theorem f_loc (H : Ctx vbar vhat ρ k) (hk : k < n) {v : Fin n → ℝ}
    (hv : ∀ j : Fin n, k < j.val → endpointFloor vbar ρ j ≤ v j ∧ v j ≤ vbar j) :
    ∀ x ∈ Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩),
      ρ ⟨k, hk⟩ / 2 ≤ (fun t => endpointSpend (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩) x →
      ∀ ε > 0, ∃ r > 0, ∀ y ∈ Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩), |y - x| < r →
        (gammaLow vhat ρ - ε) * (y - x) ^ 2 ≤
          ((fun t => endpointSpend (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩) y -
            (fun t => endpointSpend (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩) x) * (y - x) := by
  intro x hx hfx ε hε
  obtain ⟨a1, a2, a3⟩ := Z_spec H hk hv hx
  obtain ⟨r, hr, hloc⟩ := loc_slope H.hn vbar vhat ρ H.hvbar H.hρ k hk H.hL _ a1 hfx ε hε
  refine ⟨r, hr, fun y hy hyx => ?_⟩
  obtain ⟨b1, b2, b3⟩ := Z_spec H hk hv hy
  have := hloc _ b1 (fun j hj => by rw [b3 j hj, a3 j hj]) (by rw [b2, a2]; exact hyx)
  rw [b2, a2] at this
  exact this
theorem f_growth (H : Ctx vbar vhat ρ k) (hk : k < n) {v : Fin n → ℝ}
    (hv : ∀ j : Fin n, k < j.val → endpointFloor vbar ρ j ≤ v j ∧ v j ≤ vbar j) {t1 t2 : ℝ}
    (h1 : t1 ∈ Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩))
    (h2 : t2 ∈ Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩)) (h12 : t1 ≤ t2)
    (hf : ρ ⟨k, hk⟩ / 2 ≤ endpointSpend (Z vbar ρ k ⟨k, hk⟩ v t1) ⟨k, hk⟩) :
    endpointSpend (Z vbar ρ k ⟨k, hk⟩ v t1) ⟨k, hk⟩ + gammaLow vhat ρ * (t2 - t1) ≤
      endpointSpend (Z vbar ρ k ⟨k, hk⟩ v t2) ⟨k, hk⟩ :=
  growth_abstract (F := fun t => endpointSpend (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩)
    (consts H).1 (f_cont H hk hv) (f_loc H hk hv) h1 h2 h12 hf
theorem above (H : Ctx vbar vhat ρ k) (hk : k < n) {v : Fin n → ℝ}
    (hv : ∀ j : Fin n, k < j.val → endpointFloor vbar ρ j ≤ v j ∧ v j ≤ vbar j) {h t : ℝ}
    (hh : h ∈ Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩))
    (hzero : endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ v h) ⟨k, hk⟩ = h)
    (ht : t ∈ Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩)) (hht : h < t) :
    gammaLow vhat ρ * (t - h) ≤ t - endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩ := by
  obtain ⟨g0, -, -, -, -, -⟩ := consts H
  have hvb : ∀ i, 0 < vbar i := fun i => (H.hvbar i).1
  obtain ⟨hzh, hzhi, -⟩ := Z_spec H hk hv hh
  obtain ⟨hzt, hzti, -⟩ := Z_spec H hk hv ht
  have hfh : endpointSpend (Z vbar ρ k ⟨k, hk⟩ v h) ⟨k, hk⟩ = ρ ⟨k, hk⟩ := by
    have := resp_root hvb H.hρ hzh.1 ⟨k, hk⟩ (by rw [hzero]; exact hht.trans_le ht.2)
    rwa [hzero, update_eq_self_iff.2 hzhi.symm] at this
  have hg := f_growth H hk hv hh ht hht.le (by rw [hfh]; linarith [H.hρ ⟨k, hk⟩])
  rw [hfh] at hg
  have hp : 0 < gammaLow vhat ρ * (t - h) := mul_pos g0 (by linarith)
  have hbt := resp_lt hvb H.hρ hzt.1 ⟨k, hk⟩ (by linarith)
  rw [hzti] at hbt
  have hroot := resp_root hvb H.hρ hzt.1 ⟨k, hk⟩ (hbt.trans_le ht.2)
  have hb0 := (resp_range hvb H.hρ hzt.1 ⟨k, hk⟩)
  have hlip := (ES_own_upper _ (nn_of_box hvb H.hρ hzt.1) ⟨k, hk⟩ _ t (by linarith) hbt.le).2
  rw [hroot, update_eq_self_iff.2 hzti.symm] at hlip
  linarith
theorem below (H : Ctx vbar vhat ρ k) (hk : k < n) {v : Fin n → ℝ}
    (hv : ∀ j : Fin n, k < j.val → endpointFloor vbar ρ j ≤ v j ∧ v j ≤ vbar j) {h t : ℝ}
    (hh : h ∈ Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩))
    (hzero : endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ v h) ⟨k, hk⟩ = h)
    (ht : t ∈ Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩)) (hth : t < h) :
    gammaLow vhat ρ * (h - t) ≤ endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩ - t := by
  obtain ⟨g0, g1, -, -, -, hgρ⟩ := consts H
  have hvb : ∀ i, 0 < vbar i := fun i => (H.hvbar i).1
  obtain ⟨hzh, hzhi, -⟩ := Z_spec H hk hv hh
  obtain ⟨hzt, hzti, -⟩ := Z_spec H hk hv ht
  have hfh : endpointSpend (Z vbar ρ k ⟨k, hk⟩ v h) ⟨k, hk⟩ ≤ ρ ⟨k, hk⟩ := by
    have := resp_feas hvb H.hρ hzh.1 ⟨k, hk⟩
    rwa [hzero, update_eq_self_iff.2 hzhi.symm] at this
  obtain ⟨f0, hb2, hbv⟩ := resp_range hvb H.hρ hzt.1 ⟨k, hk⟩
  have hhmt : 0 < h - t := by linarith
  have hγle : gammaLow vhat ρ * (h - t) ≤ h - t := mul_le_of_le_one_left hhmt.le g1
  by_cases hb : endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩ < vbar ⟨k, hk⟩
  · have hroot := resp_root hvb H.hρ hzt.1 ⟨k, hk⟩ hb
    have hρ0 := H.hρ ⟨k, hk⟩
    have key : endpointSpend (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩ ≤ ρ ⟨k, hk⟩ →
        ρ ⟨k, hk⟩ - endpointSpend (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩ ≤
          endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩ - t := by
      intro hle
      have htb := resp_le hvb H.hρ hzt.1 ⟨k, hk⟩ hle
      rw [hzti] at htb
      have hlip := (ES_own_upper _ (nn_of_box hvb H.hρ hzt.1) ⟨k, hk⟩ t _
        (by linarith [ht.1]) htb).2
      rw [hroot, update_eq_self_iff.2 hzti.symm] at hlip
      exact hlip
    by_cases hf : ρ ⟨k, hk⟩ / 2 ≤ endpointSpend (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩
    · have hg := f_growth H hk hv ht hh hth.le hf
      have := key (by nlinarith)
      linarith
    · have hf' := not_le.1 hf
      have := key (by linarith)
      have h3 : gammaLow vhat ρ * (h - t) ≤ gammaLow vhat ρ * vbar ⟨k, hk⟩ :=
        mul_le_mul_of_nonneg_left (by linarith [hh.2, ht.1]) g0.le
      linarith [hgρ ⟨k, hk⟩]
  · have hbe : endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩ = vbar ⟨k, hk⟩ :=
      le_antisymm hbv (not_lt.1 hb)
    rw [hbe]
    linarith [hh.2]
theorem upper (H : Ctx vbar vhat ρ k) (hk : k < n) {v : Fin n → ℝ}
    (hv : ∀ j : Fin n, k < j.val → endpointFloor vbar ρ j ≤ v j ∧ v j ≤ vbar j) {h t : ℝ}
    (hh : h ∈ Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩))
    (hzero : endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ v h) ⟨k, hk⟩ = h)
    (ht : t ∈ Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩)) :
    |t - endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩| ≤ b0 vhat ρ * |t - h| := by
  obtain ⟨-, -, -, -, hb0, -⟩ := consts H
  have hl := b_lip H hk hv ht hh
  rw [hzero] at hl
  calc _ = |(t - h) - (endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩ - h)| := by ring_nf
    _ ≤ |t - h| + |endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩ - h| := abs_sub _ _
    _ ≤ |t - h| + Lr vhat ρ * Lp vhat ρ * |t - h| := by linarith
    _ = _ := by rw [hb0]; ring
theorem sector (H : Ctx vbar vhat ρ k) (hk : k < n) {v : Fin n → ℝ}
    (hv : ∀ j : Fin n, k < j.val → endpointFloor vbar ρ j ≤ v j ∧ v j ≤ vbar j) {h t : ℝ}
    (hh : h ∈ Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩))
    (hzero : endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ v h) ⟨k, hk⟩ = h)
    (ht : t ∈ Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩)) (hne : t ≠ h) :
    gammaLow vhat ρ ≤ (t - endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩) / (t - h) ∧
    (t - endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩) / (t - h) ≤ b0 vhat ρ := by
  constructor
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hb := below H hk hv hh hzero ht hlt
      rw [← neg_div_neg_eq, neg_sub, neg_sub, le_div_iff₀ (by linarith)]
      exact hb
    · have hb := above H hk hv hh hzero ht hgt
      rw [le_div_iff₀ (by linarith)]
      exact hb
  · have hu := upper H hk hv hh hzero ht
    have hpos : 0 < |t - h| := abs_pos.2 (sub_ne_zero.2 hne)
    calc _ ≤ |(t - endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩) / (t - h)| :=
          le_abs_self _
      _ = |t - endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩| / |t - h| := abs_div _ _
      _ ≤ _ := (div_le_iff₀ hpos).2 hu
theorem exists_zero (H : Ctx vbar vhat ρ k) (hk : k < n) {v : Fin n → ℝ}
    (hv : ∀ j : Fin n, k < j.val → endpointFloor vbar ρ j ≤ v j ∧ v j ≤ vbar j) :
    ∃ h ∈ Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩),
      endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ v h) ⟨k, hk⟩ = h := by
  have hvb : ∀ i, 0 < vbar i := fun i => (H.hvbar i).1
  have hvb2 := hvb ⟨k, hk⟩
  have hfl : endpointFloor vbar ρ ⟨k, hk⟩ ≤ vbar ⟨k, hk⟩ := by
    unfold endpointFloor
    exact (min_le_left _ _).trans (by linarith)
  have hfl0 : 0 < endpointFloor vbar ρ ⟨k, hk⟩ := by
    unfold endpointFloor
    exact lt_min (by linarith) (by linarith [H.hρ ⟨k, hk⟩])
  have hl : endpointFloor vbar ρ ⟨k, hk⟩ ∈ Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩) :=
    ⟨le_rfl, hfl⟩
  have hr : vbar ⟨k, hk⟩ ∈ Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩) := ⟨hfl, le_rfl⟩
  have hgc : ContinuousOn (fun t => t - endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ v t) ⟨k, hk⟩)
      (Icc (endpointFloor vbar ρ ⟨k, hk⟩) (vbar ⟨k, hk⟩)) := continuousOn_id.sub (b_cont H hk hv)
  obtain ⟨-, a2, -⟩ := resp_range hvb H.hρ (Z_spec H hk hv hl).1.1 ⟨k, hk⟩
  obtain ⟨-, -, b3⟩ := resp_range hvb H.hρ (Z_spec H hk hv hr).1.1 ⟨k, hk⟩
  obtain ⟨h, hh, hgh⟩ := intermediate_value_Icc hfl hgc
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  exact ⟨h, hh, by (try simp only at hgh); linarith⟩
theorem condEq_succ_iff {k : ℕ} (hk : k < n) {z : Fin n → ℝ} :
    IsCondEq vbar ρ (k + 1) z ↔
      IsCondEq vbar ρ k z ∧ z ⟨k, hk⟩ = endpointResponse vbar ρ z ⟨k, hk⟩ := by
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨⟨hb, fun j hj => h j (by omega)⟩, h _ (by show k < k + 1; omega)⟩
  · rintro ⟨⟨hb, h⟩, h'⟩
    refine ⟨hb, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact h j hj
    · have : j = ⟨k, hk⟩ := Fin.ext hj
      subst this
      exact h'
end
end FST
open FST in
theorem level_step {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i)
    (k : ℕ) (hk : k < n)
    (hEU : ∀ v : Fin n → ℝ, (∀ j : Fin n, k ≤ j.val → endpointFloor vbar ρ j ≤ v j ∧ v j ≤ vbar j) →
      ∃! z : Fin n → ℝ, IsCondEq vbar ρ k z ∧ ∀ j : Fin n, k ≤ j.val → z j = v j)
    (hL : ∀ y z : Fin n → ℝ, IsCondEq vbar ρ k y → IsCondEq vbar ρ k z →
      ‖fun j : {j : Fin n // j.val < k} => y j - z j‖ ≤
        Lp vhat ρ * ‖fun j : {j : Fin n // k ≤ j.val} => y j - z j‖) :
    (∀ v : Fin n → ℝ,
      (∀ j : Fin n, k + 1 ≤ j.val → endpointFloor vbar ρ j ≤ v j ∧ v j ≤ vbar j) →
      ∃! z : Fin n → ℝ, IsCondEq vbar ρ (k + 1) z ∧ ∀ j : Fin n, k + 1 ≤ j.val → z j = v j) ∧
    (∀ yh : Fin n → ℝ, IsCondEq vbar ρ (k + 1) yh →
      ∀ yt : Fin n → ℝ, IsCondEq vbar ρ k yt → (∀ j : Fin n, k < j.val → yt j = yh j) →
        (yt ⟨k, hk⟩ = yh ⟨k, hk⟩ → yt ⟨k, hk⟩ - endpointResponse vbar ρ yt ⟨k, hk⟩ = 0) ∧
        (yt ⟨k, hk⟩ ≠ yh ⟨k, hk⟩ →
          gammaLow vhat ρ ≤ (yt ⟨k, hk⟩ - endpointResponse vbar ρ yt ⟨k, hk⟩) /
            (yt ⟨k, hk⟩ - yh ⟨k, hk⟩) ∧
          (yt ⟨k, hk⟩ - endpointResponse vbar ρ yt ⟨k, hk⟩) / (yt ⟨k, hk⟩ - yh ⟨k, hk⟩) ≤
            b0 vhat ρ)) := by
  have H : Ctx vbar vhat ρ k := ⟨hn, hvbar, hρ, hEU, hL⟩
  have g0 := (consts H).1
  refine ⟨fun v hv => ?_, fun yh hyh yt hyt hsuf => ?_⟩
  · have hv' : ∀ j : Fin n, k < j.val → endpointFloor vbar ρ j ≤ v j ∧ v j ≤ vbar j :=
      fun j hj => hv j (Nat.succ_le_of_lt hj)
    obtain ⟨h, hh, hzero⟩ := exists_zero H hk hv'
    obtain ⟨hz, hzi, hzv⟩ := Z_spec H hk hv' hh
    refine ⟨Z vbar ρ k ⟨k, hk⟩ v h, ⟨(condEq_succ_iff hk).2 ⟨hz, hzi.trans hzero.symm⟩,
      fun j hj => hzv j hj⟩, ?_⟩
    rintro z' ⟨hz', hz'v⟩
    obtain ⟨hz'k, hz'i⟩ := (condEq_succ_iff hk).1 hz'
    have hZ' : Z vbar ρ k ⟨k, hk⟩ v (z' ⟨k, hk⟩) = z' := Z_uniq H hk hv' hz'k (fun j hj => hz'v j hj)
    have hz'I := hz'.1 ⟨k, hk⟩
    have hzero' : endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ v (z' ⟨k, hk⟩)) ⟨k, hk⟩ = z' ⟨k, hk⟩ := by
      rw [hZ']
      exact hz'i.symm
    have heq : z' ⟨k, hk⟩ = h := by
      rcases lt_trichotomy (z' ⟨k, hk⟩) h with hl | he | hg
      · have := above H hk hv' hz'I hzero' hh hl
        rw [hzero, sub_self] at this
        nlinarith [mul_pos g0 (sub_pos.2 hl)]
      · exact he
      · have := above H hk hv' hh hzero hz'I hg
        rw [hzero', sub_self] at this
        nlinarith [mul_pos g0 (sub_pos.2 hg)]
    rw [← hZ', heq]
  · obtain ⟨hyhk, hyhi⟩ := (condEq_succ_iff hk).1 hyh
    have hv : ∀ j : Fin n, k < j.val → endpointFloor vbar ρ j ≤ yh j ∧ yh j ≤ vbar j :=
      fun j _ => hyh.1 j
    have hZh : Z vbar ρ k ⟨k, hk⟩ yh (yh ⟨k, hk⟩) = yh := Z_uniq H hk hv hyhk (fun j _ => rfl)
    have hZt : Z vbar ρ k ⟨k, hk⟩ yh (yt ⟨k, hk⟩) = yt := Z_uniq H hk hv hyt hsuf
    have hzero : endpointResponse vbar ρ (Z vbar ρ k ⟨k, hk⟩ yh (yh ⟨k, hk⟩)) ⟨k, hk⟩ =
        yh ⟨k, hk⟩ := by
      rw [hZh]
      exact hyhi.symm
    refine ⟨fun he => ?_, fun hne => ?_⟩
    · have : yt = yh := eq_unique H hk hyt hyhk hsuf he
      rw [this, ← hyhi, sub_self]
    · have := sector H hk hv (hyh.1 ⟨k, hk⟩) hzero (hyt.1 ⟨k, hk⟩) hne
      rw [hZt] at this
      exact this
end AutobidSPPE
end


