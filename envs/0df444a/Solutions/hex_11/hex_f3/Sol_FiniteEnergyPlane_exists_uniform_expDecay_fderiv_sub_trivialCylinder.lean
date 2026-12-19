-- Prove2me | solution 1 for FiniteEnergyPlane.exists_uniform_expDecay_fderiv_sub_trivialCylinder
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T14:38:04.95158+00:00
-- url     : https://prove2.me/submissions/dd485c67-a6c4-4aa9-bdef-d7aa26924eb0

import Definitions.hex_98.hex_ce.Def_FiniteEnergyPlane_Asymptotics
import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Mathlib
import Theorems.hex_27.hex_c9.Thm_FiniteEnergyPlane_isCompact_energySurface
import Theorems.hex_70.hex_f1.Thm_FiniteEnergyPlane_exists_abs_integral_liouville_sub_period_le
import Theorems.hex_71.hex_c2.Thm_FiniteEnergyPlane_exists_uniform_expDecay_fderiv_of_laplacian_nonneg

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real
open FiniteEnergyPlane
open scoped ContDiff Topology in
open scoped ContDiff Topology

/-! Basic identities for the symplectization of a star-shaped level (copied, renamed, from the
`ka_*` helpers of accepted solution a386257a). -/


set_option linter.unusedSimpArgs false

def ka_sig {n : ℕ} (k : Fin (2 * (n + 1))) : Fin (2 * (n + 1)) :=
  if h : (k : ℕ) % 2 = 0 then ⟨k + 1, by have := k.2; omega⟩ else ⟨k - 1, by have := k.2; omega⟩

def ka_sgn {n : ℕ} (k : Fin (2 * (n + 1))) : ℝ := if (k : ℕ) % 2 = 0 then -1 else 1

theorem ka_sig_val {n : ℕ} (k : Fin (2 * (n + 1))) :
    ((ka_sig k : Fin (2 * (n + 1))) : ℕ) = if (k : ℕ) % 2 = 0 then (k : ℕ) + 1 else (k : ℕ) - 1 := by
  unfold ka_sig; split_ifs <;> rfl

theorem ka_sig_sig {n : ℕ} (k : Fin (2 * (n + 1))) : ka_sig (ka_sig k) = k := by
  ext
  rw [ka_sig_val, ka_sig_val]
  split_ifs <;> omega

theorem ka_sgn_sig {n : ℕ} (k : Fin (2 * (n + 1))) : ka_sgn (ka_sig k) = - ka_sgn k := by
  unfold ka_sgn
  rw [ka_sig_val]
  split_ifs <;> (try norm_num) <;> omega

theorem ka_sgn_sq {n : ℕ} (k : Fin (2 * (n + 1))) : ka_sgn k * ka_sgn k = 1 := by
  unfold ka_sgn; split_ifs <;> norm_num

def ka_sigE (n : ℕ) : Equiv.Perm (Fin (2 * (n + 1))) :=
  Function.Involutive.toPerm ka_sig ka_sig_sig

theorem ka_sigE_apply {n : ℕ} (k : Fin (2 * (n + 1))) : ka_sigE n k = ka_sig k := rfl

theorem ka_j0_apply {n : ℕ} (v : V n) (k : Fin (2 * (n + 1))) :
    j0 v k = ka_sgn k * v (ka_sig k) := by
  unfold j0 ka_sgn ka_sig
  split_ifs <;> simp

theorem ka_j0_j0 {n : ℕ} (v : V n) : j0 (j0 v) = -v := by
  funext k
  rw [ka_j0_apply, ka_j0_apply, ka_sig_sig, ka_sgn_sig]
  simp only [Pi.neg_apply]
  have := ka_sgn_sq k
  linear_combination (-(v k)) * this

theorem ka_j0_smul {n : ℕ} (a : ℝ) (v : V n) : j0 (a • v) = a • j0 v := by
  funext k; simp only [ka_j0_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem ka_j0_add {n : ℕ} (u v : V n) : j0 (u + v) = j0 u + j0 v := by
  funext k; simp only [ka_j0_apply, Pi.add_apply]; ring

theorem ka_j0_sub {n : ℕ} (u v : V n) : j0 (u - v) = j0 u - j0 v := by
  funext k; simp only [ka_j0_apply, Pi.sub_apply]; ring

theorem ka_dot_comm {n : ℕ} (u v : V n) : dot u v = dot v u := by
  unfold dot; exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

theorem ka_dot_smul_right {n : ℕ} (a : ℝ) (u v : V n) : dot u (a • v) = a * dot u v := by
  unfold dot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

theorem ka_dot_smul_left {n : ℕ} (a : ℝ) (u v : V n) : dot (a • u) v = a * dot u v := by
  rw [ka_dot_comm, ka_dot_smul_right, ka_dot_comm]

theorem ka_dot_add_right {n : ℕ} (u v w : V n) : dot u (v + w) = dot u v + dot u w := by
  unfold dot; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

theorem ka_dot_add_left {n : ℕ} (u v w : V n) : dot (v + w) u = dot v u + dot w u := by
  rw [ka_dot_comm, ka_dot_add_right, ka_dot_comm, ka_dot_comm u]

theorem ka_dot_sub_right {n : ℕ} (u v w : V n) : dot u (v - w) = dot u v - dot u w := by
  unfold dot; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

theorem ka_dot_sub_left {n : ℕ} (u v w : V n) : dot (v - w) u = dot v u - dot w u := by
  rw [ka_dot_comm, ka_dot_sub_right, ka_dot_comm, ka_dot_comm u]

theorem ka_dot_neg_right {n : ℕ} (u v : V n) : dot u (-v) = - dot u v := by
  unfold dot; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp)

theorem ka_dot_neg_left {n : ℕ} (u v : V n) : dot (-u) v = - dot u v := by
  rw [ka_dot_comm, ka_dot_neg_right, ka_dot_comm]

theorem ka_dot_j0_left {n : ℕ} (u v : V n) : dot (j0 u) v = - dot u (j0 v) := by
  unfold dot
  rw [← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp (ka_sigE n)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [ka_sigE_apply, ka_j0_apply, ka_sig_sig, ka_sgn_sig]
  ring

theorem ka_dot_j0_j0 {n : ℕ} (u v : V n) : dot (j0 u) (j0 v) = dot u v := by
  rw [ka_dot_j0_left, ka_j0_j0, ka_dot_neg_right, neg_neg]

theorem ka_dot_self_j0 {n : ℕ} (u : V n) : dot u (j0 u) = 0 := by
  have := ka_dot_j0_left u u
  rw [ka_dot_comm] at this
  linarith

theorem ka_clm_apply {n : ℕ} (L : V n →L[ℝ] ℝ) (v : V n) :
    L v = ∑ k, v k * L (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show (Pi.single k (v k) : V n) = v k • Pi.single k 1 by
    rw [← Pi.single_smul]; simp]
  rw [map_smul, smul_eq_mul]

theorem ka_fderiv_eq_dot {n : ℕ} (H : V n → ℝ) (x v : V n) :
    fderiv ℝ H x v = dot (grad H x) v := by
  rw [ka_clm_apply]; unfold dot grad
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

theorem ka_liouville_ham {n : ℕ} (H : V n → ℝ) (x : V n) :
    liouville x (hamVF H x) = fderiv ℝ H x x / 2 := by
  unfold liouville omega0 hamVF
  rw [ka_dot_j0_j0, ka_fderiv_eq_dot, ka_dot_comm]

theorem ka_reeb_spec {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : x ∈ energySurface H) :
    0 < liouville x (hamVF H x) ∧ liouville x (reeb H x) = 1 ∧ fderiv ℝ H x (reeb H x) = 0 ∧
      ∀ w : V n, fderiv ℝ H x w = 0 → omega0 (reeb H x) w = 0 := by
  have hpos : 0 < liouville x (hamVF H x) := by
    rw [ka_liouville_ham]; have := hH.2.2 x hx; linarith
  refine ⟨hpos, ?_, ?_, ?_⟩
  · unfold reeb
    have : liouville x ((liouville x (hamVF H x))⁻¹ • hamVF H x) =
        (liouville x (hamVF H x))⁻¹ * liouville x (hamVF H x) := by
      unfold liouville omega0; rw [ka_dot_smul_right]; ring
    rw [this, inv_mul_cancel₀ hpos.ne']
  · unfold reeb hamVF
    rw [map_smul, ka_fderiv_eq_dot, ka_dot_self_j0, smul_zero]
  · intro w hw
    unfold reeb hamVF omega0
    rw [ka_j0_smul, ka_j0_j0, ka_dot_smul_left, ka_dot_neg_left,
      ← ka_fderiv_eq_dot, hw]; ring

theorem ka_om_add_left {n : ℕ} (u v w : V n) : omega0 (u + v) w = omega0 u w + omega0 v w := by
  unfold omega0; rw [ka_j0_add, ka_dot_add_left]
theorem ka_om_add_right {n : ℕ} (u v w : V n) : omega0 w (u + v) = omega0 w u + omega0 w v := by
  unfold omega0; rw [ka_dot_add_right]
theorem ka_om_sub_left {n : ℕ} (u v w : V n) : omega0 (u - v) w = omega0 u w - omega0 v w := by
  unfold omega0; rw [ka_j0_sub, ka_dot_sub_left]
theorem ka_om_sub_right {n : ℕ} (u v w : V n) : omega0 w (u - v) = omega0 w u - omega0 w v := by
  unfold omega0; rw [ka_dot_sub_right]
theorem ka_om_smul_left {n : ℕ} (a : ℝ) (u w : V n) : omega0 (a • u) w = a * omega0 u w := by
  unfold omega0; rw [ka_j0_smul, ka_dot_smul_left]
theorem ka_om_smul_right {n : ℕ} (a : ℝ) (u w : V n) : omega0 w (a • u) = a * omega0 w u := by
  unfold omega0; rw [ka_dot_smul_right]
theorem ka_om_anti {n : ℕ} (u v : V n) : omega0 u v = - omega0 v u := by
  unfold omega0; rw [ka_dot_j0_left, ka_dot_comm]
theorem ka_om_self {n : ℕ} (u : V n) : omega0 u u = 0 := by
  have := ka_om_anti u u; linarith

theorem ka_liouvilleCLM_apply {n : ℕ} (x v : V n) : liouvilleCLM x v = liouville x v := by
  unfold liouvilleCLM liouville omega0 dot
  simp [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => by ring)

theorem ka_scale_spec {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) : 0 < scaleToS H y ∧ H (scaleToS H y • y) = 1 := by
  have hex : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := (hH.2.1 y hy).exists
  unfold scaleToS
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem ka_scale_unique {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) (t : ℝ) (ht : 0 < t) (hHt : H (t • y) = 1) : scaleToS H y = t := by
  obtain ⟨r, _, hu⟩ := hH.2.1 y hy
  have h1 := hu t ⟨ht, hHt⟩
  have h2 := hu (scaleToS H y) (ka_scale_spec H hH y hy)
  rw [h1, h2]

theorem ka_scale_contDiffAt {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y₀ : V n)
    (hy₀ : y₀ ≠ 0) : ContDiffAt ℝ ∞ (scaleToS H) y₀ := by
  obtain ⟨hr, hHx⟩ := ka_scale_spec H hH y₀ hy₀
  set r := scaleToS H y₀
  set f : V n × ℝ → ℝ := fun p => H (p.2 • p.1) with hf
  have hfc : ContDiff ℝ ∞ f := hH.1.comp (ContDiff.smul contDiff_snd contDiff_fst)
  set u : V n × ℝ := (y₀, r)
  have cdf : ContDiffAt ℝ ∞ f u := hfc.contDiffAt
  have pn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- derivative
  have hg : HasFDerivAt (fun p : V n × ℝ => p.2 • p.1)
      (r • ContinuousLinearMap.fst ℝ (V n) ℝ + (ContinuousLinearMap.snd ℝ (V n) ℝ).smulRight y₀) u := by
    have h1 : HasFDerivAt (fun p : V n × ℝ => p.2) (ContinuousLinearMap.snd ℝ (V n) ℝ) u :=
      hasFDerivAt_snd
    have h2 : HasFDerivAt (fun p : V n × ℝ => p.1) (ContinuousLinearMap.fst ℝ (V n) ℝ) u :=
      hasFDerivAt_fst
    exact h1.smul h2
  have hHd : HasFDerivAt H (fderiv ℝ H (r • y₀)) (r • y₀) :=
    (hH.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hfd : HasFDerivAt f ((fderiv ℝ H (r • y₀)).comp
      (r • ContinuousLinearMap.fst ℝ (V n) ℝ + (ContinuousLinearMap.snd ℝ (V n) ℝ).smulRight y₀)) u :=
    hHd.comp u hg
  have hpos : 0 < fderiv ℝ H (r • y₀) y₀ := by
    have := hH.2.2 (r • y₀) hHx
    rw [map_smul, smul_eq_mul] at this
    exact pos_of_mul_pos_right this hr.le
  set c := fderiv ℝ H (r • y₀) y₀
  have hL1 : (fderiv ℝ f u ∘L .inr ℝ (V n) ℝ) 1 = c := by
    rw [hfd.fderiv]; simp [c]
  have if₂ : (fderiv ℝ f u ∘L .inr ℝ (V n) ℝ).IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
    · apply ContinuousLinearMap.ext_ring
      rw [ContinuousLinearMap.comp_apply]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
      rw [show c⁻¹ = c⁻¹ • (1:ℝ) by simp, map_smul, hL1, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
    · apply ContinuousLinearMap.ext_ring
      rw [ContinuousLinearMap.comp_apply, hL1]
      simp [inv_mul_cancel₀ hpos.ne']
  set ψ := ContDiffAt.implicitFunction cdf pn if₂
  have hψc : ContDiffAt ℝ ∞ ψ y₀ := ContDiffAt.contDiffAt_implicitFunction cdf pn if₂
  have hψ0 : ψ y₀ = r := ContDiffAt.implicitFunction_apply_self cdf pn if₂
  have hψeq := ContDiffAt.eventually_apply_implicitFunction cdf pn if₂
  have hψpos : ∀ᶠ y in 𝓝 y₀, 0 < ψ y := by
    have := hψc.continuousAt.eventually (lt_mem_nhds (show (0:ℝ) < ψ y₀ by rw [hψ0]; exact hr))
    exact this
  have hne : ∀ᶠ y in 𝓝 y₀, y ≠ 0 := isOpen_ne.mem_nhds hy₀
  have hev : ψ =ᶠ[𝓝 y₀] scaleToS H := by
    filter_upwards [hψeq, hψpos, hne] with y h1 h2 h3
    have h1' : H (ψ y • y) = 1 := by
      have : f (y, ψ y) = f u := h1
      simp only [hf, u] at this
      rw [this, hHx]
    exact (ka_scale_unique H hH y h3 (ψ y) h2 h1').symm
  exact hψc.congr_of_eventuallyEq hev.symm


theorem ka_j0_contDiff {n : ℕ} : ContDiff ℝ ∞ (j0 : V n → V n) := by
  refine contDiff_pi.2 (fun k => ?_)
  have : (fun v : V n => j0 v k) = fun v => ka_sgn k * v (ka_sig k) := by
    funext v; exact ka_j0_apply v k
  rw [this]
  exact contDiff_const.mul (contDiff_apply ℝ ℝ (ka_sig k))

theorem ka_dH_contDiff {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (m := ∞) (by simp)

theorem ka_grad_contDiff {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (grad H) := by
  refine contDiff_pi.2 (fun k => ?_)
  exact (ka_dH_contDiff H hH).clm_apply contDiff_const

theorem ka_hamVF_contDiff {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (hamVF H) := ka_j0_contDiff.comp (ka_grad_contDiff H hH)

theorem ka_liouvilleCLM_contDiff {n : ℕ} : ContDiff ℝ ∞ (liouvilleCLM : V n → V n →L[ℝ] ℝ) := by
  unfold liouvilleCLM
  refine ContDiff.const_smul _ (ContDiff.sum (fun k _ => ?_))
  exact ((contDiff_apply ℝ ℝ k).comp ka_j0_contDiff).smul contDiff_const

theorem ka_reeb_contDiffAt {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : x ∈ energySurface H) : ContDiffAt ℝ ∞ (reeb H) x := by
  have hpos := (ka_reeb_spec H hH x hx).1
  have hL : (fun x => liouville x (hamVF H x)) = fun x => liouvilleCLM x (hamVF H x) := by
    funext x; rw [ka_liouvilleCLM_apply]
  have hc : ContDiff ℝ ∞ (fun x => liouville x (hamVF H x)) := by
    rw [hL]; exact ka_liouvilleCLM_contDiff.clm_apply (ka_hamVF_contDiff H hH.1)
  unfold reeb
  exact (hc.contDiffAt.inv hpos.ne').smul (ka_hamVF_contDiff H hH.1).contDiffAt

theorem ka_scale_hasFDerivAt {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) :
    HasFDerivAt (scaleToS H)
      ((-(scaleToS H y ^ 2 / fderiv ℝ H (proj H y) (proj H y))) • fderiv ℝ H (proj H y)) y := by
  obtain ⟨hr, hHx⟩ := ka_scale_spec H hH y hy
  have hd : DifferentiableAt ℝ (scaleToS H) y :=
    (ka_scale_contDiffAt H hH y hy).differentiableAt (by simp)
  set r := scaleToS H y
  set x := proj H y
  have hxr : x = r • y := rfl
  set L := fderiv ℝ (scaleToS H) y
  have hm : HasFDerivAt (fun y' => scaleToS H y' • y') (r • ContinuousLinearMap.id ℝ (V n) +
      L.smulRight y) y := hd.hasFDerivAt.smul (hasFDerivAt_id y)
  have hHd : HasFDerivAt H (fderiv ℝ H x) x :=
    (hH.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hg := hHd.comp y hm
  have hev : (H ∘ fun y' => scaleToS H y' • y') =ᶠ[𝓝 y] fun _ => (1:ℝ) := by
    filter_upwards [isOpen_ne.mem_nhds hy] with y' hy'
    exact (ka_scale_spec H hH y' hy').2
  have h0 := hg.fderiv
  rw [hev.fderiv_eq, fderiv_fun_const] at h0
  have hD : 0 < fderiv ℝ H x x := hH.2.2 x hHx
  have hL : ∀ v, L v = -(r ^ 2 / fderiv ℝ H x x) * fderiv ℝ H x v := by
    intro v
    have := congrArg (fun T => T v) h0
    simp only [Pi.zero_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      smul_eq_mul] at this
    have hxy : fderiv ℝ H x y = fderiv ℝ H x x / r := by
      rw [hxr, map_smul, smul_eq_mul]; field_simp
    rw [hxy] at this
    field_simp
    field_simp at this
    linarith
  have : L = (-(r ^ 2 / fderiv ℝ H x x)) • fderiv ℝ H x := by
    ext1 v; rw [hL v]; rfl
  rw [← this]; exact hd.hasFDerivAt

theorem ka_hol_abstract {n : ℕ} (A B : V n) (P : V n → Prop) (J' : V n →L[ℝ] V n)
    (α β : V n →L[ℝ] ℝ)
    (hW : ∀ v, P (v - α v • A - β v • B)) (hJP : ∀ w, P w → P (J' w))
    (hαA : α A = 1) (hαB : α B = 0) (hβA : β A = 0) (hβB : β B = 1)
    (hαP : ∀ w, P w → α w = 0) (hβP : ∀ w, P w → β w = 0)
    (hB : ∀ w, P w → omega0 B w = 0) (us ut : V n)
    (hhol : us + (α ut • B - β ut • A + J' (ut - α ut • A - β ut • B)) = 0) :
    α us = β ut ∧ α ut = - β us ∧
      omega0 (us - α us • A) (ut - α ut • A) =
        omega0 (ut - α ut • A - β ut • B) (J' (ut - α ut • A - β ut • B)) ∧
      (β us = 0 → β ut = 0 → ut - α ut • A - β ut • B = 0 → us = 0 ∧ ut = 0) := by
  set w := ut - α ut • A - β ut • B with hwdef
  have hPw : P w := hW ut
  have hPJw := hJP _ hPw
  have hs : us = -(α ut • B - β ut • A + J' w) := eq_neg_of_add_eq_zero_left hhol
  have e1 : α us = β ut := by
    rw [hs, map_neg, map_add, hαP _ hPJw]
    simp only [map_sub, map_smul, hαA, hαB, smul_eq_mul]; ring
  have e2 : β us = - α ut := by
    rw [hs, map_neg, map_add, hβP _ hPJw]
    simp only [map_sub, map_smul, hβA, hβB, smul_eq_mul]; ring
  have hus : us - α us • A = β us • B - J' w := by
    rw [e1, e2]; rw [hs]; module
  have hut : ut - α ut • A = β ut • B + w := by rw [hwdef]; module
  have hBB : omega0 B B = 0 := ka_om_self B
  have hJwB : omega0 (J' w) B = 0 := by rw [ka_om_anti, hB _ hPJw, neg_zero]
  refine ⟨e1, by linarith, ?_, ?_⟩
  · rw [hus, hut]
    simp only [ka_om_add_right, ka_om_sub_left, ka_om_smul_left, ka_om_smul_right,
      hBB, hB _ hPw, hJwB]
    rw [ka_om_anti (J' w) w]; ring
  · intro h1 h2 h3
    have hw0 : w = 0 := h3
    have hα : α ut = 0 := by linarith
    have hJ0 : J' w = 0 := by rw [hw0, map_zero]
    constructor
    · rw [hs, hJ0, h2, hα]; simp
    · have : ut = α ut • A + β ut • B + w := by rw [hwdef]; module
      rw [this, hα, h2, hw0]; simp

theorem ka_clm_complex_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℂ →L[ℝ] E) (h1 : L 1 = 0) (hI : L Complex.I = 0) : L = 0 := by
  ext1 z
  have : z = z.re • (1:ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  rw [this, map_add, map_smul, map_smul, h1, hI]; simp

theorem ka_cr {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (z : ℂ)
    (hdu : DifferentiableAt ℝ u z) (hz : u z ≠ 0)
    (hhol : JHolomorphic.dbarJ (Jtilde H J) u z = 0) :
    ds (fun z => aCoord H (u z)) z = liouville (proj H (u z)) (dt (fun z => proj H (u z)) z) ∧
    dt (fun z => aCoord H (u z)) z = -liouville (proj H (u z)) (ds (fun z => proj H (u z)) z) := by
  set y := u z with hydef
  obtain ⟨hr, hHx⟩ := ka_scale_spec H hH y hz
  set r := scaleToS H y with hrdef
  set x := proj H y with hxdef
  have hxr : x = r • y := rfl
  have hx : x ∈ energySurface H := hHx
  have hyx : y = r⁻¹ • x := by rw [hxr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  obtain ⟨hc, hR1, hRH, hRw⟩ := ka_reeb_spec H hH x hx
  set R := reeb H x
  set D := fderiv ℝ H x x
  have hD : 0 < D := hH.2.2 x hx
  set α : V n →L[ℝ] ℝ := (r / (2 * D)) • fderiv ℝ H x with hαdef
  set β : V n →L[ℝ] ℝ := r • liouvilleCLM x with hβdef
  set A : V n := (2:ℝ) • y
  set B : V n := r⁻¹ • R
  have hLA : liouvilleCLM x A = 0 := by
    simp only [A, hyx, ka_liouvilleCLM_apply]
    unfold liouville; simp only [ka_om_smul_right, ka_om_self]; ring
  -- derivatives
  have hS' := ka_scale_hasFDerivAt H hH y hz
  have ha' : HasFDerivAt (aCoord H) α y := by
    have h1 := (hS'.log hr.ne').const_mul (-1/2 : ℝ)
    have : (fun y => (-1/2 : ℝ) * Real.log (scaleToS H y)) = aCoord H := by
      funext y; unfold aCoord; ring
    rw [this] at h1
    have heq : α = ((-1 / 2 : ℝ) • (scaleToS H y)⁻¹ • -(scaleToS H y ^ 2 /
        (fderiv ℝ H (proj H y)) (proj H y)) • fderiv ℝ H (proj H y)) := by
      ext1 v
      simp only [hαdef, ContinuousLinearMap.smul_apply, smul_eq_mul, ← hrdef, ← hxdef]
      have hD' : fderiv ℝ H x x ≠ 0 := hD.ne'
      field_simp
      exact mul_comm _ _
    rw [heq]; exact h1
  have hp' : HasFDerivAt (proj H) (r • (ContinuousLinearMap.id ℝ (V n) - α.smulRight A)) y := by
    have h1 := hS'.smul (hasFDerivAt_id y)
    have heq : r • (ContinuousLinearMap.id ℝ (V n) - α.smulRight A) =
        scaleToS H y • ContinuousLinearMap.id ℝ (V n) +
        ((-(scaleToS H y ^ 2 / fderiv ℝ H (proj H y) (proj H y))) • fderiv ℝ H (proj H y)).smulRight y := by
      ext1 v
      simp only [hαdef, A, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, smul_eq_mul, ← hrdef, ← hxdef, smul_sub, smul_smul]
      have hD' : fderiv ℝ H x x ≠ 0 := hD.ne'
      rw [sub_eq_add_neg, ← neg_smul]
      congr 2
      field_simp
      ring
    rw [heq]; exact h1
  set us := fderiv ℝ u z 1
  set ut := fderiv ℝ u z Complex.I
  have hdsa : ds (fun z => aCoord H (u z)) z = α us := by
    unfold ds; rw [show (fun z => aCoord H (u z)) = aCoord H ∘ u from rfl, (ha'.comp z hdu.hasFDerivAt).fderiv]; rfl
  have hdta : dt (fun z => aCoord H (u z)) z = α ut := by
    unfold dt; rw [show (fun z => aCoord H (u z)) = aCoord H ∘ u from rfl, (ha'.comp z hdu.hasFDerivAt).fderiv]; rfl
  have hdsw : ds (fun z => proj H (u z)) z = r • (us - α us • A) := by
    unfold ds; rw [show (fun z => proj H (u z)) = proj H ∘ u from rfl, (hp'.comp z hdu.hasFDerivAt).fderiv]; rfl
  have hdtw : dt (fun z => proj H (u z)) z = r • (ut - α ut • A) := by
    unfold dt; rw [show (fun z => proj H (u z)) = proj H ∘ u from rfl, (hp'.comp z hdu.hasFDerivAt).fderiv]; rfl
  have hWgen : ∀ v, IsInXi H x (v - α v • A - β v • B) := by
    intro v
    simp only [hαdef, hβdef, ContinuousLinearMap.smul_apply, ka_liouvilleCLM_apply, smul_eq_mul]
    constructor
    · unfold liouville
      rw [ka_om_sub_right, ka_om_sub_right]
      simp only [A, B, hyx, ka_om_smul_right]
      have h1 : omega0 x x = 0 := ka_om_self x
      have h2 : omega0 x R = 2 := by unfold liouville at hR1; linarith
      rw [h1, h2]; field_simp; ring
    · simp only [A, B, map_sub, map_smul, smul_eq_mul, hRH, hyx]
      field_simp; ring
  have key := ka_hol_abstract A B (IsInXi H x) (J x) α β hWgen
    (fun w hw => (hJ.2 x hx w w hw hw).1)
    (by
      simp only [hαdef, A, ContinuousLinearMap.smul_apply, smul_eq_mul, map_smul, hyx]
      field_simp
      rfl)
    (by simp only [hαdef, B, ContinuousLinearMap.smul_apply, smul_eq_mul, map_smul, hRH]; ring)
    (by
      simp only [hβdef, A, ContinuousLinearMap.smul_apply, smul_eq_mul, ka_liouvilleCLM_apply, hyx]
      unfold liouville; simp only [ka_om_smul_right, ka_om_self]; ring)
    (by
      simp only [hβdef, B, ContinuousLinearMap.smul_apply, smul_eq_mul, ka_liouvilleCLM_apply]
      unfold liouville; simp only [ka_om_smul_right]
      have h2 : omega0 x R = 2 := by unfold liouville at hR1; linarith
      rw [h2]; field_simp)
    (fun w hw => by
      simp only [hαdef, ContinuousLinearMap.smul_apply, smul_eq_mul, hw.2]; ring)
    (fun w hw => by
      simp only [hβdef, ContinuousLinearMap.smul_apply, smul_eq_mul, ka_liouvilleCLM_apply, hw.1]; ring)
    (fun w hw => by simp only [B]; rw [ka_om_smul_left, hRw w hw.2]; ring)
    us ut hhol
  obtain ⟨e1, e2, e3, e4⟩ := key
  set W := ut - α ut • A - β ut • B
  have hPW : IsInXi H x W := hWgen ut
  have hm : 0 ≤ omega0 W (J x W) := by
    by_cases h0 : W = 0
    · rw [h0, map_zero, ka_om_self]
    · exact ((hJ.2 x hx W W hPW hPW).2.2.1 h0).le
  have hLs : liouville x (r • (us - α us • A)) = β us := by
    rw [← ka_liouvilleCLM_apply]; simp only [map_smul, map_sub, hLA, hβdef]; simp
  have hLt : liouville x (r • (ut - α ut • A)) = β ut := by
    rw [← ka_liouvilleCLM_apply]; simp only [map_smul, map_sub, hLA, hβdef]; simp
  refine ⟨?_, ?_⟩
  · rw [hdsa, hdtw, hLt, e1]
  · rw [hdta, hdsw, hLs, e2]



namespace KAo
open FiniteEnergyPlane
variable {n : ℕ}

/-- `j0` as a continuous linear map. -/
noncomputable def j0L : V n →L[ℝ] V n :=
  LinearMap.toContinuousLinearMap
    { toFun := j0, map_add' := ka_j0_add, map_smul' := ka_j0_smul }

/-- `ω₀` as a continuous bilinear map. -/
noncomputable def omegaL : V n →L[ℝ] V n →L[ℝ] ℝ :=
  ∑ k, ((ContinuousLinearMap.proj k).comp j0L).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (n + 1)) => ℝ) k)

theorem omegaL_apply (u v : V n) : omegaL u v = omega0 u v := by
  simp [omegaL, omega0, dot, ContinuousLinearMap.sum_apply, j0L]

end KAo

set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

/-- The Liouville pairing as a continuous bilinear map. -/
theorem deepdec_bilin (n : ℕ) : ∃ om : V n →L[ℝ] V n →L[ℝ] ℝ, ∀ u v, om u v = liouville u v := by
  refine ⟨LinearMap.toContinuousLinearMap
    { toFun := fun u => (liouvilleCLM u : V n →L[ℝ] ℝ)
      map_add' := fun u v => ?_
      map_smul' := fun a u => ?_ }, fun u v => ka_liouvilleCLM_apply u v⟩
  · ext w
    simp only [ContinuousLinearMap.add_apply, ka_liouvilleCLM_apply, liouville, ka_om_add_left]
    ring
  · ext w
    simp only [ContinuousLinearMap.smul_apply, ka_liouvilleCLM_apply, liouville, ka_om_smul_left,
      RingHom.id_apply, smul_eq_mul]
    ring

theorem deepdec_fderiv_ds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ × ℝ → E)
    (O : Set (ℝ × ℝ)) (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) (s t : ℝ) (hz : (s, t) ∈ O)
    (e : ℝ × ℝ) :
    HasDerivAt (fun σ => g (σ, t)) (fderiv ℝ g (s, t) (1, 0)) s ∧
    HasDerivAt (fun τ => g (s, τ)) (fderiv ℝ g (s, t) (0, 1)) t ∧
    HasDerivAt (fun σ => fderiv ℝ g (σ, t) e) (fderiv ℝ (fderiv ℝ g) (s, t) (1, 0) e) s ∧
    HasDerivAt (fun τ => fderiv ℝ g (s, τ) e) (fderiv ℝ (fderiv ℝ g) (s, t) (0, 1) e) t := by
  have h1 : HasFDerivAt g (fderiv ℝ g (s, t)) (s, t) :=
    ((hg.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (s, t)) (s, t) :=
    (((hg.fderiv_of_isOpen (m := ∞) hO (by simp)).contDiffAt (hO.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
  have cs : HasDerivAt (fun σ : ℝ => (σ, t)) ((1:ℝ), (0:ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have ct : HasDerivAt (fun τ : ℝ => (s, τ)) ((0:ℝ), (1:ℝ)) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  refine ⟨HasFDerivAt.comp_hasDerivAt (f := fun σ : ℝ => (σ, t)) s h1 cs,
    HasFDerivAt.comp_hasDerivAt (f := fun τ : ℝ => (s, τ)) t h1 ct, ?_, ?_⟩
  · have h3 : HasDerivAt (fun σ => fderiv ℝ g (σ, t)) (fderiv ℝ (fderiv ℝ g) (s, t) (1, 0)) s :=
      HasFDerivAt.comp_hasDerivAt (f := fun σ : ℝ => (σ, t)) s h2 cs
    simpa using h3.clm_apply (hasDerivAt_const s e)
  · have h3 : HasDerivAt (fun τ => fderiv ℝ g (s, τ)) (fderiv ℝ (fderiv ℝ g) (s, t) (0, 1)) t :=
      HasFDerivAt.comp_hasDerivAt (f := fun τ : ℝ => (s, τ)) t h2 ct
    simpa using h3.clm_apply (hasDerivAt_const t e)

/-- Splitting along the Reeb direction: `2λ(y, z)` only sees the `ξ`-parts. -/
theorem deepdec_split {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x y z : V n)
    (hx : x ∈ energySurface H) (hy : fderiv ℝ H x y = 0) (hz : fderiv ℝ H x z = 0)
    (J : V n → V n →L[ℝ] V n) (hJ : piXi H x y + J x (piXi H x z) = 0) :
    IsInXi H x (piXi H x z) ∧ omega0 y z = omega0 (piXi H x z) (J x (piXi H x z)) := by
  obtain ⟨-, h1, h2, h3⟩ := ka_reeb_spec H hH x hx
  have hp : ∀ u, fderiv ℝ H x u = 0 → fderiv ℝ H x (piXi H x u) = 0 := fun u hu => by
    unfold piXi; rw [map_sub, map_smul, h2, hu, smul_zero, sub_zero]
  have hl : ∀ u, liouville x (piXi H x u) = 0 := fun u => by
    unfold piXi
    rw [← ka_liouvilleCLM_apply, map_sub, map_smul, ka_liouvilleCLM_apply, ka_liouvilleCLM_apply,
      h1, smul_eq_mul, mul_one, sub_self]
  have hd : ∀ u, u = liouville x u • reeb H x + piXi H x u := fun u => by unfold piXi; abel
  refine ⟨⟨hl z, hp z hz⟩, ?_⟩
  have hJ' : piXi H x y = -(J x (piXi H x z)) := eq_neg_of_add_eq_zero_left hJ
  have e1 : omega0 y z = omega0 (piXi H x y) z := by
    conv_lhs => rw [hd y]
    rw [ka_om_add_left, ka_om_smul_left, h3 z hz, mul_zero, zero_add]
  have e2 : omega0 (piXi H x y) z = omega0 (piXi H x y) (piXi H x z) := by
    conv_lhs => rw [hd z]
    rw [ka_om_add_right, ka_om_smul_right, ka_om_anti _ (reeb H x), h3 _ (hp y hy), neg_zero,
      mul_zero, zero_add]
  rw [e1, e2, hJ', ka_om_anti, ← neg_one_smul ℝ (J x (piXi H x z)), ka_om_smul_right]
  ring

set_option maxHeartbeats 1600000 in
theorem exists_uniform_expDecay_fderiv_sub_trivialCylinder_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (hP : P.IsNondegenerate) (m B : ℝ)
    (hm : 0 < m) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ μ : ℝ, 0 < μ ∧ ∃ K : ℝ, ∀ J : V n → V n →L[ℝ] V n,
      (∀ x ∈ energySurface H, ∀ y : V n, IsInXi H x y →
        m * ‖y‖ ^ 2 ≤ omega0 y (J x y) ∧ ‖J x y‖ ≤ B * ‖y‖) →
      ∀ (s₀ : ℝ) (v : ℝ × ℝ → ℝ × V n), ContDiffOn ℝ ∞ v (Ioi s₀ ×ˢ univ) →
      (∀ s > s₀, ∀ t : ℝ, v (s, t + 1) = v (s, t) ∧ H (v (s, t)).2 = 1 ∧
        (fderiv ℝ v (s, t) (1, 0)).1 = liouville (v (s, t)).2 (fderiv ℝ v (s, t) (0, 1)).2 ∧
        (fderiv ℝ v (s, t) (0, 1)).1 = -liouville (v (s, t)).2 (fderiv ℝ v (s, t) (1, 0)).2 ∧
        piXi H (v (s, t)).2 (fderiv ℝ v (s, t) (1, 0)).2 +
          J (v (s, t)).2 (piXi H (v (s, t)).2 (fderiv ℝ v (s, t) (0, 1)).2) = 0 ∧
        ∀ k ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ k v (s, t)‖ ≤ B) →
      (∀ s > s₀, ∃ c : ℝ, ∀ t : ℝ, ‖(v (s, t)).2 - P.x (-P.T * t + c)‖ ≤ θ ∧
        ‖(fderiv ℝ v (s, t) (0, 1)).2 - (-P.T) • reeb H (P.x (-P.T * t + c))‖ ≤ θ) →
      ∀ s > s₀, ∀ t : ℝ,
        ‖fderiv ℝ v (s, t) (1, 0) - (-P.T, 0)‖ ≤ K * Real.exp (-(μ * (s - s₀))) ∧
        ‖fderiv ℝ v (s, t) (0, 1) - (0, (-P.T) • reeb H (v (s, t)).2)‖ ≤
          K * Real.exp (-(μ * (s - s₀))) := by
  obtain ⟨θ, hθ, C, hC, hiso⟩ := exists_abs_integral_liouville_sub_period_le H hH P hP
  obtain ⟨μ, hμ, K₁, hscal⟩ := exists_uniform_expDecay_fderiv_of_laplacian_nonneg P.T B (C / m)
  obtain ⟨Rb, hRb⟩ := (isCompact_energySurface H hH).exists_bound_of_continuousOn (f := reeb H)
    (fun x hx => (ka_reeb_contDiffAt H hH x hx).continuousAt.continuousWithinAt)
  have hRb0 : 0 ≤ Rb := (norm_nonneg _).trans (hRb _ (P.mem 0))
  obtain ⟨om, hom⟩ := deepdec_bilin n
  set K₂ := max K₁ 0 with hK₂
  have hK₂0 : 0 ≤ K₂ := le_max_right _ _
  refine ⟨θ, hθ, μ / 2, by positivity, K₂ * (1 + Rb) + (|B| + 1) * (1 + K₂ / m), ?_⟩
  intro J hJ s₀ v hv hvp hclose
  set O : Set (ℝ × ℝ) := Ioi s₀ ×ˢ univ with hOdef
  have hO : IsOpen O := isOpen_Ioi.prod isOpen_univ
  have hmem : ∀ s > s₀, ∀ t : ℝ, (s, t) ∈ O := fun s hs t => ⟨hs, mem_univ _⟩
  set a : ℝ × ℝ → ℝ := fun z => (v z).1 with ha
  set w : ℝ × ℝ → V n := fun z => (v z).2 with hw
  have has : ContDiffOn ℝ ∞ a O := contDiff_fst.comp_contDiffOn hv
  have hws : ContDiffOn ℝ ∞ w O := contDiff_snd.comp_contDiffOn hv
  have hvd : ∀ z ∈ O, HasFDerivAt v (fderiv ℝ v z) z := fun z hz =>
    ((hv.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hda : ∀ z ∈ O, ∀ e, fderiv ℝ a z e = (fderiv ℝ v z e).1 := fun z hz e => by
    have h1 : HasFDerivAt a ((ContinuousLinearMap.fst ℝ ℝ (V n)).comp (fderiv ℝ v z)) z :=
      (ContinuousLinearMap.fst ℝ ℝ (V n)).hasFDerivAt.comp z (hvd z hz)
    rw [h1.fderiv]; rfl
  have hdw : ∀ z ∈ O, ∀ e, fderiv ℝ w z e = (fderiv ℝ v z e).2 := fun z hz e => by
    have h1 : HasFDerivAt w ((ContinuousLinearMap.snd ℝ ℝ (V n)).comp (fderiv ℝ v z)) z :=
      (ContinuousLinearMap.snd ℝ ℝ (V n)).hasFDerivAt.comp z (hvd z hz)
    rw [h1.fderiv]; rfl
  -- the equations in terms of `a`, `w`
  have eqs : ∀ z ∈ O, H (w z) = 1 ∧ fderiv ℝ a z (1, 0) = om (w z) (fderiv ℝ w z (0, 1)) ∧
      fderiv ℝ a z (0, 1) = -om (w z) (fderiv ℝ w z (1, 0)) ∧
      piXi H (w z) (fderiv ℝ w z (1, 0)) + J (w z) (piXi H (w z) (fderiv ℝ w z (0, 1))) = 0 := by
    rintro ⟨s, t⟩ hz
    obtain ⟨-, h1, h2, h3, h4, -⟩ := hvp s hz.1 t
    rw [hda _ hz, hda _ hz, hdw _ hz, hdw _ hz, hom, hom]
    exact ⟨h1, h2, h3, h4⟩
  have htan : ∀ z ∈ O, ∀ e, fderiv ℝ H (w z) (fderiv ℝ w z e) = 0 := by
    intro z hz e
    have h1 : HasFDerivAt (fun y => H (w y)) ((fderiv ℝ H (w z)).comp (fderiv ℝ w z)) z :=
      HasFDerivAt.comp (g := H) z (hH.1.differentiable (by simp) _).hasFDerivAt
        ((hws.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have h2 : (fun y => H (w y)) =ᶠ[𝓝 z] fun _ => (1:ℝ) := by
      filter_upwards [hO.mem_nhds hz] with y hy using (eqs y hy).1
    have h3 := h1.unique ((hasFDerivAt_const (1:ℝ) z).congr_of_eventuallyEq h2)
    simpa using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L e) h3
  -- the Laplacian of `a`
  have hlap : ∀ z ∈ O, fderiv ℝ (fderiv ℝ a) z (1, 0) (1, 0) +
      fderiv ℝ (fderiv ℝ a) z (0, 1) (0, 1) =
        omega0 (fderiv ℝ w z (1, 0)) (fderiv ℝ w z (0, 1)) := by
    rintro ⟨s, t⟩ hz
    obtain ⟨-, -, a3, -⟩ := deepdec_fderiv_ds a O hO has s t hz (1, 0)
    obtain ⟨-, -, -, a4⟩ := deepdec_fderiv_ds a O hO has s t hz (0, 1)
    obtain ⟨w1, w2, w3, -⟩ := deepdec_fderiv_ds w O hO hws s t hz (0, 1)
    obtain ⟨-, -, -, w4⟩ := deepdec_fderiv_ds w O hO hws s t hz (1, 0)
    have b1 : HasDerivAt (fun σ => om (w (σ, t)) (fderiv ℝ w (σ, t) (0, 1)))
        (om (fderiv ℝ w (s, t) (1, 0)) (fderiv ℝ w (s, t) (0, 1)) +
          om (w (s, t)) (fderiv ℝ (fderiv ℝ w) (s, t) (1, 0) (0, 1))) s :=
      (om.hasFDerivAt.comp_hasDerivAt s w1).clm_apply w3
    have b2 : HasDerivAt (fun τ => -om (w (s, τ)) (fderiv ℝ w (s, τ) (1, 0)))
        (-(om (fderiv ℝ w (s, t) (0, 1)) (fderiv ℝ w (s, t) (1, 0)) +
          om (w (s, t)) (fderiv ℝ (fderiv ℝ w) (s, t) (0, 1) (1, 0)))) t :=
      ((om.hasFDerivAt.comp_hasDerivAt t w2).clm_apply w4).neg
    have c1 : (fun σ => fderiv ℝ a (σ, t) (1, 0)) =ᶠ[𝓝 s]
        fun σ => om (w (σ, t)) (fderiv ℝ w (σ, t) (0, 1)) := by
      filter_upwards [Ioi_mem_nhds hz.1] with σ hσ using (eqs _ (hmem σ hσ t)).2.1
    have c2 : (fun τ => fderiv ℝ a (s, τ) (0, 1)) =
        fun τ => -om (w (s, τ)) (fderiv ℝ w (s, τ) (1, 0)) := by
      funext τ; exact (eqs _ (hmem s hz.1 τ)).2.2.1
    have d1 := a3.unique (b1.congr_of_eventuallyEq c1)
    rw [c2] at a4
    have d2 := a4.unique b2
    have hsym : IsSymmSndFDerivAt ℝ w (s, t) :=
      (hws.contDiffAt (hO.mem_nhds hz)).isSymmSndFDerivAt (by
        rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
    rw [d1, d2, hsym.eq (1, 0) (0, 1), hom, hom (fderiv ℝ w (s, t) (0, 1))]
    unfold liouville
    rw [ka_om_anti (fderiv ℝ w (s, t) (0, 1))]
    ring
  have hspl : ∀ z ∈ O, IsInXi H (w z) (piXi H (w z) (fderiv ℝ w z (0, 1))) ∧
      omega0 (fderiv ℝ w z (1, 0)) (fderiv ℝ w z (0, 1)) =
        omega0 (piXi H (w z) (fderiv ℝ w z (0, 1)))
          (J (w z) (piXi H (w z) (fderiv ℝ w z (0, 1)))) := fun z hz =>
    deepdec_split H hH _ _ _ (eqs z hz).1 (htan z hz _) (htan z hz _) J (eqs z hz).2.2.2
  have hlow : ∀ z ∈ O, m * ‖piXi H (w z) (fderiv ℝ w z (0, 1))‖ ^ 2 ≤
      fderiv ℝ (fderiv ℝ a) z (1, 0) (1, 0) + fderiv ℝ (fderiv ℝ a) z (0, 1) (0, 1) := by
    intro z hz
    rw [hlap z hz, (hspl z hz).2]
    exact (hJ _ (eqs z hz).1 _ (hspl z hz).1).1
  -- continuity on slices
  have hslice : ∀ {E : Type} [TopologicalSpace E] (g : ℝ × ℝ → E), ContinuousOn g O → ∀ s > s₀,
      Continuous fun t => g (s, t) := fun g hg s hs =>
    hg.comp_continuous (continuous_const.prodMk continuous_id) fun t => hmem s hs t
  have cw : ∀ s > s₀, Continuous fun t => w (s, t) := fun s hs => hslice w hws.continuousOn s hs
  have cdw : ∀ s > s₀, ∀ e, Continuous fun t => fderiv ℝ w (s, t) e := fun s hs e =>
    hslice (fun z => fderiv ℝ w z e)
      ((hws.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const) s hs
  have cda : ∀ s > s₀, ∀ e, Continuous fun t => fderiv ℝ (fderiv ℝ a) (s, t) e e := fun s hs e =>
    hslice (fun z => fderiv ℝ (fderiv ℝ a) z e e)
      ((((has.fderiv_of_isOpen (m := ∞) hO (by simp)).continuousOn_fderiv_of_isOpen hO
        (by simp)).clm_apply continuousOn_const).clm_apply continuousOn_const) s hs
  have cR : ∀ s > s₀, Continuous fun t => reeb H (w (s, t)) := fun s hs =>
    continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (f := fun t => w (s, t))
      (ka_reeb_contDiffAt H hH _ (eqs _ (hmem s hs t)).1).continuousAt (cw s hs).continuousAt
  have cpi : ∀ s > s₀, Continuous fun t => piXi H (w (s, t)) (fderiv ℝ w (s, t) (0, 1)) := by
    intro s hs
    have h1 : Continuous fun t => om (w (s, t)) (fderiv ℝ w (s, t) (0, 1)) :=
      (om.continuous.comp (cw s hs)).clm_apply (cdw s hs _)
    have h2 : (fun t => piXi H (w (s, t)) (fderiv ℝ w (s, t) (0, 1))) = fun t =>
        fderiv ℝ w (s, t) (0, 1) -
          om (w (s, t)) (fderiv ℝ w (s, t) (0, 1)) • reeb H (w (s, t)) := by
      funext t; rw [hom]; rfl
    rw [h2]; exact (cdw s hs _).sub (h1.smul (cR s hs))
  -- periodicity
  have perw : ∀ s > s₀, ∀ t, w (s, t + 1) = w (s, t) := fun s hs t =>
    congrArg Prod.snd (hvp s hs t).1
  have perdw : ∀ s > s₀, ∀ t e, fderiv ℝ w (s, t + 1) e = fderiv ℝ w (s, t) e := by
    intro s hs t e
    have h1 : (fun z : ℝ × ℝ => w (z + (0, 1))) =ᶠ[𝓝 (s, t)] w := by
      filter_upwards [hO.mem_nhds (hmem s hs t)] with z hz
      have := perw z.1 hz.1 z.2
      simpa [Prod.add_def] using this
    have h2 := h1.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp_add_right] at h2
    simpa using congrArg (fun L : ℝ × ℝ →L[ℝ] V n => L e) h2
  have hrefl : ∀ f : ℝ → ℝ, Function.Periodic f 1 →
      ∫ t in (0:ℝ)..1, f (-t) = ∫ t in (0:ℝ)..1, f t := by
    intro f hf
    rw [intervalIntegral.integral_comp_neg, neg_zero]
    have := hf.intervalIntegral_add_eq (-1) 0
    simpa using this
  -- the comparison of the action with the period
  have hmean : ∀ s > s₀, |(∫ t in (0:ℝ)..1, fderiv ℝ a (s, t) (1, 0)) + P.T| ≤
      C / m * ∫ t in (0:ℝ)..1, (fderiv ℝ (fderiv ℝ a) (s, t) (1, 0) (1, 0) +
        fderiv ℝ (fderiv ℝ a) (s, t) (0, 1) (0, 1)) := by
    intro s hs
    obtain ⟨c, hc⟩ := hclose s hs
    have h1 := hiso (fun t => w (s, -t)) (fun t => -fderiv ℝ w (s, -t) (0, 1)) c
      (fun t => by
        have h2 := (deepdec_fderiv_ds w O hO hws s (-t) (hmem s hs _) (0, 1)).2.1
        refine (h2.scomp t (hasDerivAt_neg t)).congr_deriv ?_
        rw [neg_one_smul])
      ((cdw s hs _).comp continuous_neg).neg
      (fun t => by
        have := perw s hs (-(t + 1))
        simp only
        rw [← this]; congr 2; ring)
      (fun t => (eqs _ (hmem s hs _)).1)
      (fun t => by
        obtain ⟨h3, h4⟩ := hc (-t)
        rw [show -P.T * -t + c = P.T * t + c by ring] at h3 h4
        refine ⟨h3, ?_⟩
        rw [← hdw _ (hmem s hs _)] at h4
        rw [← norm_neg]
        refine le_trans (le_of_eq ?_) h4
        congr 1; rw [neg_smul]; abel)
    have e1 : (∫ t in (0:ℝ)..1, liouville (w (s, -t)) (-fderiv ℝ w (s, -t) (0, 1))) =
        -∫ t in (0:ℝ)..1, fderiv ℝ a (s, t) (1, 0) := by
      rw [← intervalIntegral.integral_neg, ← hrefl (fun t => -fderiv ℝ a (s, t) (1, 0))
        (fun t => by
          simp only
          rw [(eqs _ (hmem s hs _)).2.1, (eqs _ (hmem s hs _)).2.1, perw s hs, perdw s hs])]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [(eqs _ (hmem s hs _)).2.1, ← hom, map_neg]
    have e2 : (∫ t in (0:ℝ)..1, ‖piXi H (w (s, -t)) (-fderiv ℝ w (s, -t) (0, 1))‖ ^ 2) =
        ∫ t in (0:ℝ)..1, ‖piXi H (w (s, t)) (fderiv ℝ w (s, t) (0, 1))‖ ^ 2 := by
      rw [← hrefl (fun t => ‖piXi H (w (s, t)) (fderiv ℝ w (s, t) (0, 1))‖ ^ 2)
        (fun t => by simp only; rw [perw s hs, perdw s hs])]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← norm_neg]
      congr 2
      unfold piXi
      rw [← hom, ← hom, map_neg, neg_smul]; abel
    simp only [e1, e2] at h1
    have e3 : |(∫ t in (0:ℝ)..1, fderiv ℝ a (s, t) (1, 0)) + P.T| =
        |-(∫ t in (0:ℝ)..1, fderiv ℝ a (s, t) (1, 0)) - P.T| := by
      rw [← abs_neg]; congr 1; ring
    rw [e3]
    refine h1.trans ?_
    have e4 : m * (∫ t in (0:ℝ)..1, ‖piXi H (w (s, t)) (fderiv ℝ w (s, t) (0, 1))‖ ^ 2) ≤
        ∫ t in (0:ℝ)..1, (fderiv ℝ (fderiv ℝ a) (s, t) (1, 0) (1, 0) +
          fderiv ℝ (fderiv ℝ a) (s, t) (0, 1) (0, 1)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on zero_le_one
        ((continuous_const.mul ((cpi s hs).norm.pow 2)).intervalIntegrable _ _)
        (((cda s hs _).add (cda s hs _)).intervalIntegrable _ _)
        fun t _ => hlow _ (hmem s hs t)
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    have := mul_le_mul_of_nonneg_left e4 hC.le
    linarith
  -- the scalar estimate
  have hS := hscal s₀ a has (fun s hs t => by
    refine ⟨congrArg Prod.fst (hvp s hs t).1, fun k hk => ?_, ?_⟩
    · have h1 : ContDiffAt ℝ k v (s, t) :=
        (hv.contDiffAt (hO.mem_nhds (hmem s hs t))).of_le (by exact_mod_cast le_top)
      have h2 := (ContinuousLinearMap.fst ℝ ℝ (V n)).norm_iteratedFDeriv_comp_left h1 le_rfl
      refine h2.trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans
        ((hvp s hs t).2.2.2.2.2 k hk))
      exact ContinuousLinearMap.norm_fst_le ℝ ℝ (V n)
    · exact (by positivity : 0 ≤ m * ‖piXi H (w (s, t)) (fderiv ℝ w (s, t) (0, 1))‖ ^ 2).trans
        (hlow _ (hmem s hs t))) hmean
  intro s hs t
  have hz := hmem s hs t
  obtain ⟨p1, p2, p3⟩ := hS s hs t
  set Y := Real.exp (-(μ / 2 * (s - s₀))) with hY
  have hY0 : 0 < Y := Real.exp_pos _
  have hY1 : Y ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 < μ / 2 * (s - s₀) := mul_pos (by positivity) (by linarith)
    linarith)
  have hX : Real.exp (-(μ * (s - s₀))) = Y ^ 2 := by
    rw [hY, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hXb : K₁ * Real.exp (-(μ * (s - s₀))) ≤ K₂ * Y ^ 2 := by
    rw [hX]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hXY : K₂ * Y ^ 2 ≤ K₂ * Y := mul_le_mul_of_nonneg_left (by nlinarith) hK₂0
  have q1 := (p1.trans hXb).trans hXY
  have q2 := (p2.trans hXb).trans hXY
  set ft := piXi H (w (s, t)) (fderiv ℝ w (s, t) (0, 1)) with hft
  set fs := piXi H (w (s, t)) (fderiv ℝ w (s, t) (1, 0)) with hfs
  have hD0 : 0 ≤ 1 + K₂ / m := by positivity
  have hftb : ‖ft‖ ≤ (1 + K₂ / m) * Y := by
    have h1 : m * ‖ft‖ ^ 2 ≤ K₂ * Y ^ 2 := ((hlow _ hz).trans p3).trans hXb
    have h2 : ‖ft‖ ^ 2 ≤ ((1 + K₂ / m) * Y) ^ 2 := by
      have h3 : ‖ft‖ ^ 2 ≤ K₂ / m * Y ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm]; linarith
      refine h3.trans ?_
      rw [mul_pow]
      have h4 : 0 ≤ K₂ / m := by positivity
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    exact (abs_le_of_sq_le_sq' h2 (by positivity)).2
  have hfsb : ‖fs‖ ≤ |B| * ((1 + K₂ / m) * Y) := by
    have h1 : fs = -(J (w (s, t)) ft) := eq_neg_of_add_eq_zero_left (eqs _ hz).2.2.2
    rw [h1, norm_neg]
    refine ((hJ _ (eqs _ hz).1 _ (hspl _ hz).1).2).trans ?_
    exact mul_le_mul (le_abs_self B) hftb (norm_nonneg _) (abs_nonneg _)
  have hRz := hRb _ (eqs _ hz).1
  have dt2 : fderiv ℝ w (s, t) (0, 1) = fderiv ℝ a (s, t) (1, 0) • reeb H (w (s, t)) + ft := by
    rw [(eqs _ hz).2.1, hom, hft]; unfold piXi; abel
  have ds2 : fderiv ℝ w (s, t) (1, 0) = (-fderiv ℝ a (s, t) (0, 1)) • reeb H (w (s, t)) + fs := by
    rw [(eqs _ hz).2.2.1, neg_neg, hom, hfs]; unfold piXi; abel
  have hkey : ∀ (x₁ x₂ : ℝ) (f : V n) (M : ℝ), |x₁| ≤ K₂ * Y → |x₂| ≤ K₂ * Y →
      ‖f‖ ≤ M * ((1 + K₂ / m) * Y) → 0 ≤ M → M ≤ |B| + 1 →
      ‖((x₁, x₂ • reeb H (w (s, t)) + f) : ℝ × V n)‖ ≤
        (K₂ * (1 + Rb) + (|B| + 1) * (1 + K₂ / m)) * Y := by
    intro x₁ x₂ f M h1 h2 h3 hM0 hM
    have hZ : 0 ≤ (1 + K₂ / m) * Y := by positivity
    have h4 := mul_le_mul_of_nonneg_right hM hZ
    have h5 : 0 ≤ K₂ * Y := by positivity
    have h6 : 0 ≤ K₂ * Y * Rb := by positivity
    have h7 : 0 ≤ (|B| + 1) * ((1 + K₂ / m) * Y) := by positivity
    rw [Prod.norm_mk, Real.norm_eq_abs]
    refine max_le (by linarith) ?_
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h8 : |x₂| * ‖reeb H (w (s, t))‖ ≤ K₂ * Y * Rb :=
      mul_le_mul h2 hRz (norm_nonneg _) h5
    linarith
  constructor
  · have e : fderiv ℝ v (s, t) (1, 0) - (-P.T, 0) = (fderiv ℝ a (s, t) (1, 0) + P.T,
        (-fderiv ℝ a (s, t) (0, 1)) • reeb H (w (s, t)) + fs) := by
      rw [← ds2, hda _ hz, hdw _ hz]
      refine Prod.ext ?_ ?_ <;> simp
    rw [e]
    exact hkey _ _ _ |B| q1 (by rw [abs_neg]; exact q2) hfsb (abs_nonneg _) (by linarith)
  · have e : fderiv ℝ v (s, t) (0, 1) - (0, (-P.T) • reeb H (v (s, t)).2) =
        (fderiv ℝ a (s, t) (0, 1),
          (fderiv ℝ a (s, t) (1, 0) + P.T) • reeb H (w (s, t)) + ft) := by
      have h1 : (fderiv ℝ a (s, t) (1, 0) + P.T) • reeb H (w (s, t)) + ft =
          fderiv ℝ w (s, t) (0, 1) - (-P.T) • reeb H (w (s, t)) := by
        rw [dt2, add_smul, neg_smul]; abel
      rw [h1, hda _ hz, hdw _ hz]
      refine Prod.ext ?_ ?_ <;> simp [hw]
    rw [e]
    exact hkey _ _ _ 1 q2 q1 (by rw [one_mul]; exact hftb) zero_le_one
      (by linarith [abs_nonneg B])

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (hP : P.IsNondegenerate) (m B : ℝ)
    (hm : 0 < m) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ μ : ℝ, 0 < μ ∧ ∃ K : ℝ, ∀ J : V n → V n →L[ℝ] V n,
      (∀ x ∈ energySurface H, ∀ y : V n, IsInXi H x y →
        m * ‖y‖ ^ 2 ≤ omega0 y (J x y) ∧ ‖J x y‖ ≤ B * ‖y‖) →
      ∀ (s₀ : ℝ) (v : ℝ × ℝ → ℝ × V n), ContDiffOn ℝ ∞ v (Ioi s₀ ×ˢ univ) →
      (∀ s > s₀, ∀ t : ℝ, v (s, t + 1) = v (s, t) ∧ H (v (s, t)).2 = 1 ∧
        (fderiv ℝ v (s, t) (1, 0)).1 = liouville (v (s, t)).2 (fderiv ℝ v (s, t) (0, 1)).2 ∧
        (fderiv ℝ v (s, t) (0, 1)).1 = -liouville (v (s, t)).2 (fderiv ℝ v (s, t) (1, 0)).2 ∧
        piXi H (v (s, t)).2 (fderiv ℝ v (s, t) (1, 0)).2 +
          J (v (s, t)).2 (piXi H (v (s, t)).2 (fderiv ℝ v (s, t) (0, 1)).2) = 0 ∧
        ∀ k ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ k v (s, t)‖ ≤ B) →
      (∀ s > s₀, ∃ c : ℝ, ∀ t : ℝ, ‖(v (s, t)).2 - P.x (-P.T * t + c)‖ ≤ θ ∧
        ‖(fderiv ℝ v (s, t) (0, 1)).2 - (-P.T) • reeb H (P.x (-P.T * t + c))‖ ≤ θ) →
      ∀ s > s₀, ∀ t : ℝ,
        ‖fderiv ℝ v (s, t) (1, 0) - (-P.T, 0)‖ ≤ K * Real.exp (-(μ * (s - s₀))) ∧
        ‖fderiv ℝ v (s, t) (0, 1) - (0, (-P.T) • reeb H (v (s, t)).2)‖ ≤
          K * Real.exp (-(μ * (s - s₀))) :=
  FiniteEnergyPlane.exists_uniform_expDecay_fderiv_sub_trivialCylinder_aux H hH P hP m B hm
