-- Prove2me | solution 1 for FiniteEnergyPlane.exists_normalCoord_of_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T11:20:10.752157+00:00
-- url     : https://prove2.me/submissions/617d939c-6190-4119-9266-284f5d607cc3

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Definitions.hex_98.hex_ce.Def_FiniteEnergyPlane_Asymptotics
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_69.hex_a3.Thm_FiniteEnergyPlane_jtilde_frame_of_mem_energySurface
import Theorems.hex_8f.hex_8a.Thm_FiniteEnergyPlane_eq_liouville_smul_reeb_of_hasDerivAt_of_mem_range
import Theorems.hex_d5.hex_db.Thm_FiniteEnergyPlane_exists_norm_le_mul_norm_snd_of_eq_zero
import Theorems.hex_6f.hex_8d.Thm_FiniteEnergyPlane_exists_pos_forall_dist_lt_of_injOn_of_isCompact
import Theorems.hex_42.hex_69.Thm_FiniteEnergyPlane_exists_contDiffOn_leftInverse_on_image_ball
import Theorems.hex_57.hex_60.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface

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

/-! Basic identities for the normal-coordinate construction (copied from `IFL_T`, `FAS_B`). -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- On `S`: `scaleToS = 1`, so `proj x = x`. -/
theorem c3n_proj_of_mem {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : H x = 1) : proj H x = x := by
  have hx0 : x ≠ 0 := by
    intro h0
    have := hH.2.2 x hx
    rw [h0, map_zero] at this
    exact lt_irrefl _ this
  obtain ⟨r, -, huniq⟩ := hH.2.1 x hx0
  have hex : ∃ r : ℝ, 0 < r ∧ H (r • x) = 1 := ⟨1, one_pos, by rwa [one_smul]⟩
  have h1 : scaleToS H x = 1 := by
    unfold scaleToS
    rw [dif_pos hex]
    have h2 := Classical.choose_spec hex
    rw [huniq _ h2, huniq 1 ⟨one_pos, by rwa [one_smul]⟩]
  rw [proj, h1, one_smul]

/-- The derivative of `proj` at a point of `S` is the identity on `ker dH`. -/
theorem c3n_fderiv_proj {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (x h : V n) (hx : H x = 1)
    (hdH : fderiv ℝ H x h = 0) : fderiv ℝ (proj H) x h = h := by
  obtain ⟨-, hps, has, hrep, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hx0 : x ≠ 0 := by
    intro h0
    have := hH.2.2 x hx
    rw [h0, map_zero] at this
    exact lt_irrefl _ this
  have hU : IsOpen {y : V n | y ≠ 0} := isOpen_ne
  have hUx : {y : V n | y ≠ 0} ∈ 𝓝 x := hU.mem_nhds hx0
  have hp : HasFDerivAt (proj H) (fderiv ℝ (proj H) x) x :=
    ((hps.contDiffAt hUx).differentiableAt (by simp)).hasFDerivAt
  have ha : HasFDerivAt (aCoord H) (fderiv ℝ (aCoord H) x) x :=
    ((has.contDiffAt hUx).differentiableAt (by simp)).hasFDerivAt
  have hpx : proj H x = x := c3n_proj_of_mem H hH x hx
  have hax : Real.exp (2 * aCoord H x) = 1 := by
    have h1 := (hrep x hx0).2
    rw [hpx] at h1
    have h2 : (Real.exp (2 * aCoord H x) - 1) • x = 0 := by
      rw [sub_smul, one_smul, ← h1, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact absurd h3 hx0
  -- derivative of `H ∘ proj`
  have hHd : HasFDerivAt H (fderiv ℝ H x) x :=
    (hH.1.differentiable (by simp) x).hasFDerivAt
  have hc1 : HasFDerivAt (fun y => H (proj H y)) ((fderiv ℝ H x).comp (fderiv ℝ (proj H) x)) x := by
    have hHd' : HasFDerivAt H (fderiv ℝ H x) (proj H x) := by rw [hpx]; exact hHd
    exact hHd'.comp x hp
  have hev1 : (fun y => H (proj H y)) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [hUx] with y hy using (hrep y hy).1
  have hc1' : HasFDerivAt (fun y => H (proj H y)) (0 : V n →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hev1
  have hz := hc1.unique hc1'
  have hdp : fderiv ℝ H x (fderiv ℝ (proj H) x h) = 0 := by
    have := congrArg (fun L : V n →L[ℝ] ℝ => L h) hz
    simpa using this
  -- derivative of `y = exp(2a) proj`
  have he : HasFDerivAt (fun y => Real.exp (2 * aCoord H y))
      (Real.exp (2 * aCoord H x) • ((2 : ℝ) • fderiv ℝ (aCoord H) x)) x :=
    (ha.const_mul 2).exp
  have hc2 := he.smul hp
  have hev2 : (fun y => Real.exp (2 * aCoord H y) • proj H y) =ᶠ[𝓝 x] id := by
    filter_upwards [hUx] with y hy using (hrep y hy).2.symm
  have hc2' : HasFDerivAt (fun y => Real.exp (2 * aCoord H y) • proj H y)
      (ContinuousLinearMap.id ℝ (V n)) x := (hasFDerivAt_id x).congr_of_eventuallyEq hev2
  have hz2 := hc2.unique hc2'
  have hval := congrArg (fun L : V n →L[ℝ] V n => L h) hz2
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, hax, hpx, one_smul,
    smul_eq_mul, one_mul] at hval
  -- `h = Dproj h + (2 Da h) x`
  have happly := congrArg (fderiv ℝ H x) hval
  rw [map_add, map_smul, hdp, hdH, zero_add, smul_eq_mul] at happly
  have hD := hH.2.2 x hx
  have h2a : 2 * fderiv ℝ (aCoord H) x h = 0 := by
    rcases mul_eq_zero.1 happly with h3 | h3
    · exact h3
    · exact absurd h3 hD.ne'
  rw [h2a, zero_smul, add_zero] at hval
  exact hval


section points
variable {H : V 1 → ℝ} {J : V 1 → V 1 →L[ℝ] V 1}

lemma c3n_Jt_apply (y v : V 1) :
    Jtilde H J y v =
      (scaleToS H y / (2 * fderiv ℝ H (proj H y) (proj H y)) * fderiv ℝ H (proj H y) v) •
        ((scaleToS H y)⁻¹ • reeb H (proj H y)) -
      (scaleToS H y * liouville (proj H y) v) • ((2 : ℝ) • y) +
      J (proj H y) (v -
        (scaleToS H y / (2 * fderiv ℝ H (proj H y) (proj H y)) * fderiv ℝ H (proj H y) v) •
          ((2 : ℝ) • y) -
        (scaleToS H y * liouville (proj H y) v) • ((scaleToS H y)⁻¹ • reeb H (proj H y))) := by
  simp only [Jtilde, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ka_liouvilleCLM_apply, smul_eq_mul]


lemma c3n_ne_zero_of_mem (hH : IsStrictlyStarShapedLevel H) {x : V 1}
    (hx : x ∈ energySurface H) : x ≠ 0 := by
  rintro rfl
  have := hH.2.2 0 hx
  simp at this

lemma c3n_scale_mem (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : x ∈ energySurface H) :
    scaleToS H x = 1 :=
  ka_scale_unique H hH x (c3n_ne_zero_of_mem hH hx) 1 one_pos (by rw [one_smul]; exact hx)

lemma c3n_proj_mem (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : x ∈ energySurface H) :
    proj H x = x := by
  rw [proj, c3n_scale_mem hH hx, one_smul]

lemma c3n_Jt_two_mem (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : x ∈ energySurface H) :
    Jtilde H J x ((2 : ℝ) • x) = reeb H x := by
  have hD : 0 < fderiv ℝ H x x := hH.2.2 _ hx
  have hl : liouville x ((2 : ℝ) • x) = 0 := by
    unfold liouville; rw [ka_om_smul_right, ka_om_self]; simp
  rw [c3n_Jt_apply, c3n_proj_mem hH hx, c3n_scale_mem hH hx, hl, map_smul, smul_eq_mul]
  have : (1 : ℝ) / (2 * fderiv ℝ H x x) * (2 * fderiv ℝ H x x) = 1 := by field_simp
  rw [this]; simp

lemma c3n_Jt_reeb_mem (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : x ∈ energySurface H) :
    Jtilde H J x (reeb H x) = -((2 : ℝ) • x) := by
  obtain ⟨-, h1, h2, -⟩ := ka_reeb_spec H hH _ hx
  rw [c3n_Jt_apply, c3n_proj_mem hH hx, c3n_scale_mem hH hx, h1, h2]
  simp

lemma c3n_Jt_xi_mem (hH : IsStrictlyStarShapedLevel H) {x p : V 1} (hx : x ∈ energySurface H)
    (hp : IsInXi H x p) : Jtilde H J x p = J x p := by
  rw [c3n_Jt_apply, c3n_proj_mem hH hx, hp.1, hp.2]
  simp

lemma c3n_Jt_scale (hH : IsStrictlyStarShapedLevel H) (hJ : IsCompatibleXiStructure H J)
    {y : V 1} (hy : y ≠ 0) {c : ℝ} (hc : 0 < c) : Jtilde H J (c • y) = Jtilde H J y :=
  (jtilde_isAlmostComplexOn H hH J hJ).2.2.2.2 y hy c hc

lemma c3n_Jt_contDiffAt (hH : IsStrictlyStarShapedLevel H) (hJ : IsCompatibleXiStructure H J)
    {y : V 1} (hy : y ≠ 0) : ContDiffAt ℝ ∞ (Jtilde H J) y := by
  obtain ⟨hO, hC, -⟩ := (jtilde_isAlmostComplexOn H hH J hJ).1
  exact hC.contDiffAt (hO.mem_nhds hy)

end points

end FiniteEnergyPlane

/-! The chart map of the normal coordinate and its derivative along `σ = 0`. -/

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

noncomputable section

/-- The parameter point `ζ₁ e^{σ.re + i θ}` of the chart at `q = ((a, θ), σ)`. -/
def c3nZ (ζ₁ : ℂ) (q : (ℝ × ℝ) × ℂ) : ℂ :=
  ζ₁ * Complex.exp ((q.2.re : ℂ) + (q.1.2 : ℂ) * Complex.I)

/-- The normal direction `J(e z) π(De(z) z)`. -/
def c3nW (H : V 1 → ℝ) (J : V 1 → V 1 →L[ℝ] V 1) (e : ℂ → V 1) (z : ℂ) : V 1 :=
  J (e z) (piXi H (e z) (fderiv ℝ e z z))

/-- The chart `((a, θ), σ) ↦ e^{2a} proj(e(z) + σ.im W(z))`, `z = ζ₁ e^{σ.re + iθ}`. -/
def c3nPhi (H : V 1 → ℝ) (J : V 1 → V 1 →L[ℝ] V 1) (e : ℂ → V 1) (ζ₁ : ℂ)
    (q : (ℝ × ℝ) × ℂ) : V 1 :=
  Real.exp (2 * q.1.1) • proj H (e (c3nZ ζ₁ q) + q.2.im • c3nW H J e (c3nZ ζ₁ q))

end

section
variable {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {J : V 1 → V 1 →L[ℝ] V 1}
  (hJ : IsCompatibleXiStructure H J) {e : ℂ → V 1} {ρd : ℝ} (hec : ContDiff ℝ ∞ e)
  (hmaps : Set.MapsTo e (ball 0 ρd) (energySurface H))

include hH hJ hec hmaps in
lemma c3n_W_contDiffAt {z : ℂ} (hz : z ∈ ball (0 : ℂ) ρd) : ContDiffAt ℝ ∞ (c3nW H J e) z := by
  have hD : ContDiff ℝ ∞ (fun z => fderiv ℝ e z z) :=
    (hec.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_id
  have hR : ContDiffAt ℝ ∞ (fun z => reeb H (e z)) z :=
    (ka_reeb_contDiffAt H hH (e z) (hmaps hz)).comp z hec.contDiffAt
  have hL : ContDiff ℝ ∞ (fun z => liouvilleCLM (e z)) := ka_liouvilleCLM_contDiff.comp hec
  have heq : c3nW H J e = fun z => J (e z) (fderiv ℝ e z z -
      liouvilleCLM (e z) (fderiv ℝ e z z) • reeb H (e z)) := by
    funext z; simp [c3nW, piXi, ka_liouvilleCLM_apply]
  rw [heq]
  exact (hJ.1.comp hec).contDiffAt.clm_apply
    (hD.contDiffAt.sub ((hL.contDiffAt.clm_apply hD.contDiffAt).smul hR))

include hH hec hmaps in
lemma c3n_dH_De {z : ℂ} (hz : z ∈ ball (0 : ℂ) ρd) (w : ℂ) :
    fderiv ℝ H (e z) (fderiv ℝ e z w) = 0 := by
  have hHd : HasFDerivAt H (fderiv ℝ H (e z)) (e z) :=
    (hH.1.differentiable (by simp) (e z)).hasFDerivAt
  have hed : HasFDerivAt e (fderiv ℝ e z) z := (hec.differentiable (by simp) z).hasFDerivAt
  have h1 := hHd.comp z hed
  have hev : (H ∘ e) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with z' hz' using hmaps hz'
  have h2 : HasFDerivAt (H ∘ e) (0 : ℂ →L[ℝ] ℝ) z :=
    (hasFDerivAt_const (1 : ℝ) z).congr_of_eventuallyEq hev
  have := congrArg (fun L : ℂ →L[ℝ] ℝ => L w) (h1.unique h2)
  simpa using this

include hH hJ hec hmaps in
lemma c3n_xi {z : ℂ} (hz : z ∈ ball (0 : ℂ) ρd) :
    IsInXi H (e z) (piXi H (e z) (fderiv ℝ e z z)) ∧ IsInXi H (e z) (c3nW H J e z) := by
  have hx := hmaps hz
  obtain ⟨-, hlR, hdR, -⟩ := ka_reeb_spec H hH (e z) hx
  set u := fderiv ℝ e z z
  have hl : liouville (e z) (piXi H (e z) u) = 0 := by
    rw [piXi, ← ka_liouvilleCLM_apply, map_sub, map_smul, ka_liouvilleCLM_apply,
      ka_liouvilleCLM_apply, hlR, smul_eq_mul, mul_one, sub_self]
  have hd : fderiv ℝ H (e z) (piXi H (e z) u) = 0 := by
    rw [piXi, map_sub, map_smul, hdR, c3n_dH_De hH hec hmaps hz]; simp
  have hξ : IsInXi H (e z) (piXi H (e z) u) := ⟨hl, hd⟩
  exact ⟨hξ, (hJ.2 (e z) hx _ _ hξ hξ).1⟩

include hH hJ hec hmaps in
/-- The derivative of the chart along a line through a point `((a, θ), 0)`. -/
lemma c3n_line (hρd : 1 < ρd) (ζ₁ : ℂ) (hζ₁ : ‖ζ₁‖ = 1) (a θ : ℝ) (δ : (ℝ × ℝ) × ℂ) (k : ℝ)
    (hk : fderiv ℝ e (ζ₁ * Complex.exp (θ * Complex.I))
        (Complex.I * (ζ₁ * Complex.exp (θ * Complex.I))) =
      k • reeb H (e (ζ₁ * Complex.exp (θ * Complex.I)))) :
    HasDerivAt (fun r : ℝ => c3nPhi H J e ζ₁ (((a, θ), 0) + r • δ))
      (δ.1.1 • ((2 * Real.exp (2 * a)) • e (ζ₁ * Complex.exp (θ * Complex.I))) +
        δ.1.2 • ((Real.exp (2 * a) * k) • reeb H (e (ζ₁ * Complex.exp (θ * Complex.I)))) +
        δ.2.re • (Real.exp (2 * a) • fderiv ℝ e (ζ₁ * Complex.exp (θ * Complex.I))
          (ζ₁ * Complex.exp (θ * Complex.I))) +
        δ.2.im • (Real.exp (2 * a) • c3nW H J e (ζ₁ * Complex.exp (θ * Complex.I)))) 0 := by
  set z := ζ₁ * Complex.exp (θ * Complex.I) with hzdef
  have hz1 : ‖z‖ = 1 := by
    rw [hzdef, norm_mul, hζ₁, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hzb : z ∈ ball (0 : ℂ) ρd := by rw [mem_ball_zero_iff, hz1]; exact hρd
  set c : ℂ := (δ.2.re : ℂ) + (δ.1.2 : ℂ) * Complex.I
  set Zr : ℝ → ℂ := fun r => c3nZ ζ₁ (((a, θ), 0) + r • δ)
  have hZr : Zr = fun r : ℝ => ζ₁ * Complex.exp ((θ : ℂ) * Complex.I + (r : ℂ) * c) := by
    funext r
    simp only [Zr, c3nZ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, zero_add,
      Complex.smul_re, smul_eq_mul, c]
    congr 2
    push_cast; ring
  have hZd : HasDerivAt Zr (z * c) 0 := by
    rw [hZr]
    have h1 : HasDerivAt (fun r : ℝ => (θ : ℂ) * Complex.I + (r : ℂ) * c) c 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const c).const_add
        ((θ : ℂ) * Complex.I)
      simpa using this
    have h2 := (h1.cexp).const_mul ζ₁
    refine h2.congr_deriv ?_
    simp only [hzdef, Complex.ofReal_zero, zero_mul, add_zero]; ring
  have hZ0 : Zr 0 = z := by
    rw [hZr]; simp [hzdef]
  -- derivative of `e ∘ Zr`
  have hed : HasFDerivAt e (fderiv ℝ e z) (Zr 0) := by
    rw [hZ0]; exact (hec.differentiable (by simp) z).hasFDerivAt
  have hE := hed.comp_hasDerivAt (0 : ℝ) hZd
  have hWd : HasFDerivAt (c3nW H J e) (fderiv ℝ (c3nW H J e) z) (Zr 0) := by
    rw [hZ0]; exact ((c3n_W_contDiffAt hH hJ hec hmaps hzb).differentiableAt (by simp)).hasFDerivAt
  have hW := hWd.comp_hasDerivAt (0 : ℝ) hZd
  have ht : HasDerivAt (fun r : ℝ => r * δ.2.im) δ.2.im 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const δ.2.im
  have hg := hE.add (ht.smul hW)
  set g : ℝ → V 1 := fun r => e (Zr r) + (r * δ.2.im) • c3nW H J e (Zr r)
  have hg' : HasDerivAt g (fderiv ℝ e z (z * c) + δ.2.im • c3nW H J e z) 0 := by
    refine hg.congr_deriv ?_
    simp [hZ0]
  have hg0 : g 0 = e z := by simp [g, hZ0]
  -- derivative of `proj ∘ g`
  have hx := hmaps hzb
  have hxne : e z ≠ 0 := c3n_ne_zero_of_mem hH hx
  have hpd : HasFDerivAt (proj H) (fderiv ℝ (proj H) (e z)) (g 0) := by
    rw [hg0]
    obtain ⟨-, hps, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
    exact ((hps.contDiffAt (isOpen_ne.mem_nhds hxne)).differentiableAt (by simp)).hasFDerivAt
  have hP := hpd.comp_hasDerivAt (0 : ℝ) hg'
  have hdH : fderiv ℝ H (e z) (fderiv ℝ e z (z * c) + δ.2.im • c3nW H J e z) = 0 := by
    rw [map_add, map_smul, c3n_dH_De hH hec hmaps hzb, (c3n_xi hH hJ hec hmaps hzb).2.2]; simp
  rw [c3n_fderiv_proj H hH J hJ (e z) _ hx hdH] at hP
  have hexp : HasDerivAt (fun r : ℝ => Real.exp (2 * (a + r * δ.1.1)))
      (Real.exp (2 * a) * (2 * δ.1.1)) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => 2 * (a + r * δ.1.1)) (2 * δ.1.1) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const δ.1.1).const_add a).const_mul 2
      simpa using this
    have := h1.exp
    simpa using this
  have hfin := hexp.smul hP
  have hfun : (fun r : ℝ => c3nPhi H J e ζ₁ (((a, θ), 0) + r • δ)) =
      (fun r : ℝ => Real.exp (2 * (a + r * δ.1.1))) • (proj H ∘ g) := by
    funext r
    simp only [c3nPhi, Pi.smul_apply', Function.comp_apply, g, Zr, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, zero_add, smul_eq_mul, Complex.smul_im]
  rw [hfun]
  refine hfin.congr_deriv ?_
  -- identify the derivative
  have hzc : z * c = δ.2.re • z + δ.1.2 • (Complex.I * z) := by
    simp only [c, Complex.real_smul]; ring
  rw [hzc, map_add, map_smul, map_smul, hk, Function.comp_apply, hg0, c3n_proj_mem hH hx]
  simp only [zero_mul, add_zero, Real.exp_zero]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end

end FiniteEnergyPlane

/-! Smoothness of the chart, its derivative on `σ = 0`, and the `J̃` relation there. -/

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

section
variable {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {J : V 1 → V 1 →L[ℝ] V 1}
  (hJ : IsCompatibleXiStructure H J) {e : ℂ → V 1} {ρd : ℝ} (hec : ContDiff ℝ ∞ e)
  (hmaps : Set.MapsTo e (ball 0 ρd) (energySurface H)) (ζ₁ : ℂ)

lemma c3n_Z_contDiff : ContDiff ℝ ∞ (c3nZ ζ₁) := by
  unfold c3nZ
  have h1 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => ((q.2.re : ℂ) + (q.1.2 : ℂ) * Complex.I)) := by
    have hre : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => (q.2.re : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_snd)
    have him : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => (q.1.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)
    exact hre.add (him.mul contDiff_const)
  exact contDiff_const.mul (Complex.contDiff_exp.comp h1)

include hH hJ hec hmaps in
lemma c3n_g_contDiffAt {q : (ℝ × ℝ) × ℂ} (hq : c3nZ ζ₁ q ∈ ball (0 : ℂ) ρd) :
    ContDiffAt ℝ ∞ (fun q => e (c3nZ ζ₁ q) + q.2.im • c3nW H J e (c3nZ ζ₁ q)) q := by
  have hZ := (c3n_Z_contDiff ζ₁).contDiffAt (x := q)
  have hW : ContDiffAt ℝ ∞ (fun q => c3nW H J e (c3nZ ζ₁ q)) q :=
    (c3n_W_contDiffAt hH hJ hec hmaps hq).comp q hZ
  have him : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => q.2.im) q :=
    (Complex.imCLM.contDiff.comp contDiff_snd).contDiffAt
  exact (hec.contDiffAt.comp q hZ).add (him.smul hW)

include hH hJ hec hmaps in
lemma c3n_Phi_contDiffAt {q : (ℝ × ℝ) × ℂ} (hq : c3nZ ζ₁ q ∈ ball (0 : ℂ) ρd)
    (hg : e (c3nZ ζ₁ q) + q.2.im • c3nW H J e (c3nZ ζ₁ q) ≠ 0) :
    ContDiffAt ℝ ∞ (c3nPhi H J e ζ₁) q := by
  obtain ⟨-, hps, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hp : ContDiffAt ℝ ∞ (proj H) (e (c3nZ ζ₁ q) + q.2.im • c3nW H J e (c3nZ ζ₁ q)) :=
    hps.contDiffAt (isOpen_ne.mem_nhds hg)
  have h1 := hp.comp q (c3n_g_contDiffAt hH hJ hec hmaps ζ₁ hq)
  have h2 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => Real.exp (2 * q.1.1)) q :=
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_fst.comp contDiff_fst))).contDiffAt
  exact h2.smul h1

lemma c3n_Z_zero (a θ : ℝ) : c3nZ ζ₁ ((a, θ), 0) = ζ₁ * Complex.exp (θ * Complex.I) := by
  simp [c3nZ]

include hH hmaps in
lemma c3n_Phi_zero (hζ₁ : ‖ζ₁‖ = 1) (hρd : 1 < ρd) (a θ : ℝ) :
    c3nPhi H J e ζ₁ ((a, θ), 0) = Real.exp (2 * a) • e (ζ₁ * Complex.exp (θ * Complex.I)) := by
  have hz : ‖ζ₁ * Complex.exp (θ * Complex.I)‖ = 1 := by
    rw [norm_mul, hζ₁, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hzb : ζ₁ * Complex.exp (θ * Complex.I) ∈ ball (0 : ℂ) ρd := by
    rw [mem_ball_zero_iff, hz]; exact hρd
  simp only [c3nPhi, c3n_Z_zero, Complex.zero_im, zero_smul, add_zero, Prod.snd]
  rw [c3n_proj_mem hH (hmaps hzb)]

end

end FiniteEnergyPlane

/-! The derivative of the chart on `σ = 0`: formula, bijectivity, and the `J̃` relation. -/

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

section
variable {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {J : V 1 → V 1 →L[ℝ] V 1}
  (hJ : IsCompatibleXiStructure H J) {e : ℂ → V 1} {ρd : ℝ} (hec : ContDiff ℝ ∞ e)
  (hρd : 1 < ρd) (hmaps : Set.MapsTo e (ball 0 ρd) (energySurface H))
  (hDinj : ∀ z ∈ ball (0 : ℂ) ρd, Function.Injective (fderiv ℝ e z))
  (P : ReebOrbit H) (hP : P.IsPrime) (hsph : e '' sphere 0 1 = Set.range P.x)
  (hdir : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z)))
  {ζ₁ : ℂ} (hζ₁ : ‖ζ₁‖ = 1)

include hζ₁ in
lemma c3n_zc_norm (θ : ℝ) : ‖ζ₁ * Complex.exp (θ * Complex.I)‖ = 1 := by
  rw [norm_mul, hζ₁, Complex.norm_exp_ofReal_mul_I, one_mul]

include hH hec hsph hP hζ₁ in
lemma c3n_tangent (θ : ℝ) :
    fderiv ℝ e (ζ₁ * Complex.exp (θ * Complex.I)) (Complex.I * (ζ₁ * Complex.exp (θ * Complex.I))) =
      liouville (e (ζ₁ * Complex.exp (θ * Complex.I)))
        (fderiv ℝ e (ζ₁ * Complex.exp (θ * Complex.I))
          (Complex.I * (ζ₁ * Complex.exp (θ * Complex.I)))) •
        reeb H (e (ζ₁ * Complex.exp (θ * Complex.I))) := by
  set zc : ℝ → ℂ := fun θ => ζ₁ * Complex.exp (θ * Complex.I) with hzc
  have hz : HasDerivAt zc (Complex.I * zc θ) θ := by
    have h := (((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I).cexp.const_mul ζ₁
    have hf : (fun x : ℝ => ζ₁ * Complex.exp (((id x : ℝ) : ℂ) * Complex.I)) = zc := by
      funext x; simp [zc]
    rw [hf] at h
    refine h.congr_deriv ?_
    simp [zc]; ring
  have hγ := (hec.differentiable (by simp) (zc θ)).hasFDerivAt.comp_hasDerivAt θ hz
  have hm : ∀ᶠ θ' in 𝓝 θ, (e ∘ zc) θ' ∈ Set.range P.x := by
    refine Eventually.of_forall fun θ' => ?_
    rw [← hsph]
    refine ⟨zc θ', ?_, rfl⟩
    rw [mem_sphere_zero_iff_norm]; exact c3n_zc_norm hζ₁ θ'
  exact eq_liouville_smul_reeb_of_hasDerivAt_of_mem_range H hH P hP (e ∘ zc) _ θ hγ hm

include hH hec hρd hmaps hDinj hsph hP hdir hζ₁ in
lemma c3n_piXi_ne (θ : ℝ) :
    piXi H (e (ζ₁ * Complex.exp (θ * Complex.I)))
      (fderiv ℝ e (ζ₁ * Complex.exp (θ * Complex.I)) (ζ₁ * Complex.exp (θ * Complex.I))) ≠ 0 := by
  set z := ζ₁ * Complex.exp (θ * Complex.I) with hzdef
  have hz1 : ‖z‖ = 1 := c3n_zc_norm hζ₁ θ
  have hzb : z ∈ ball (0 : ℂ) ρd := by rw [mem_ball_zero_iff, hz1]; exact hρd
  have hzs : z ∈ sphere (0 : ℂ) 1 := by rw [mem_sphere_zero_iff_norm]; exact hz1
  have hk := c3n_tangent hH hec P hP hsph hζ₁ θ
  rw [← hzdef] at hk
  set k := liouville (e z) (fderiv ℝ e z (Complex.I * z))
  have hkpos : 0 < k := hdir z hzs
  intro h
  set l := liouville (e z) (fderiv ℝ e z z)
  have hu : fderiv ℝ e z z = l • reeb H (e z) := by
    rw [piXi, sub_eq_zero] at h; exact h
  have h0 : fderiv ℝ e z (k • z - l • (Complex.I * z)) = 0 := by
    rw [map_sub, map_smul, map_smul, hu, hk, smul_smul, smul_smul, mul_comm k l, sub_self]
  have h1 := hDinj z hzb (h0.trans (map_zero _).symm)
  have hz0 : z ≠ 0 := by intro h'; rw [h', norm_zero] at hz1; exact zero_ne_one hz1
  have h2 : z * ((k : ℂ) - (l : ℂ) * Complex.I) = 0 := by
    rw [Complex.real_smul, Complex.real_smul] at h1
    linear_combination h1
  have h3 := (mul_eq_zero.1 h2).resolve_left hz0
  have h4 := congrArg Complex.re h3
  simp at h4
  linarith

include hH hJ hec hρd hmaps hsph hP hζ₁ in
lemma c3n_fderiv_zero (a θ : ℝ) (δ : (ℝ × ℝ) × ℂ) :
    fderiv ℝ (c3nPhi H J e ζ₁) ((a, θ), 0) δ =
      δ.1.1 • ((2 * Real.exp (2 * a)) • e (ζ₁ * Complex.exp (θ * Complex.I))) +
        δ.1.2 • ((Real.exp (2 * a) * liouville (e (ζ₁ * Complex.exp (θ * Complex.I)))
          (fderiv ℝ e (ζ₁ * Complex.exp (θ * Complex.I))
            (Complex.I * (ζ₁ * Complex.exp (θ * Complex.I))))) •
          reeb H (e (ζ₁ * Complex.exp (θ * Complex.I)))) +
        δ.2.re • (Real.exp (2 * a) • fderiv ℝ e (ζ₁ * Complex.exp (θ * Complex.I))
          (ζ₁ * Complex.exp (θ * Complex.I))) +
        δ.2.im • (Real.exp (2 * a) • c3nW H J e (ζ₁ * Complex.exp (θ * Complex.I))) := by
  set q : (ℝ × ℝ) × ℂ := ((a, θ), 0)
  set z := ζ₁ * Complex.exp (θ * Complex.I) with hzdef
  have hz1 : ‖z‖ = 1 := c3n_zc_norm hζ₁ θ
  have hzb : z ∈ ball (0 : ℂ) ρd := by rw [mem_ball_zero_iff, hz1]; exact hρd
  have hZq : c3nZ ζ₁ q = z := c3n_Z_zero ζ₁ a θ
  have hgq : e (c3nZ ζ₁ q) + q.2.im • c3nW H J e (c3nZ ζ₁ q) ≠ 0 := by
    rw [hZq]; simp only [q, Complex.zero_im, zero_smul, add_zero]
    exact c3n_ne_zero_of_mem hH (hmaps hzb)
  have hd := ((c3n_Phi_contDiffAt hH hJ hec hmaps ζ₁ (by rw [hZq]; exact hzb) hgq).differentiableAt
    (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun r : ℝ => q + r • δ) δ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add q
  have h1 := hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hk := c3n_tangent hH hec P hP hsph hζ₁ θ
  have h2 := c3n_line hH hJ hec hmaps hρd ζ₁ hζ₁ a θ δ _ hk
  exact h1.unique h2

include hH hJ hec hρd hmaps hDinj hsph hP hdir hζ₁ in
lemma c3n_fderiv_bij (a θ : ℝ) :
    Function.Injective (fderiv ℝ (c3nPhi H J e ζ₁) ((a, θ), 0)) ∧
      Function.Surjective (fderiv ℝ (c3nPhi H J e ζ₁) ((a, θ), 0)) := by
  set z := ζ₁ * Complex.exp (θ * Complex.I) with hzdef
  have hz1 : ‖z‖ = 1 := c3n_zc_norm hζ₁ θ
  have hzb : z ∈ ball (0 : ℂ) ρd := by rw [mem_ball_zero_iff, hz1]; exact hρd
  have hzs : z ∈ sphere (0 : ℂ) 1 := by rw [mem_sphere_zero_iff_norm]; exact hz1
  have hkpos := hdir z hzs
  have hE := (jtilde_frame_of_mem_energySurface H hH J hJ (e z) (hmaps hzb) (fderiv ℝ e z z)
    (c3n_dH_De hH hec hmaps hzb z) (c3n_piXi_ne hH hec hρd hmaps hDinj P hP hsph hdir hζ₁ θ)
    (Real.exp (2 * a)) _ (Real.exp_pos _) hkpos.ne').1
  have hinj : Function.Injective (fderiv ℝ (c3nPhi H J e ζ₁) ((a, θ), 0)) := by
    rw [injective_iff_map_eq_zero]
    intro δ hδ
    rw [c3n_fderiv_zero hH hJ hec hρd hmaps P hP hsph hζ₁] at hδ
    simp only [c3nW] at hδ
    obtain ⟨h1, h2, h3, h4⟩ := hE _ _ _ _ hδ
    exact Prod.ext (Prod.ext h1 h2) (Complex.ext h3 h4)
  refine ⟨hinj, ?_⟩
  have hfin : Module.finrank ℝ ((ℝ × ℝ) × ℂ) = Module.finrank ℝ (V 1) := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := (fderiv ℝ (c3nPhi H J e ζ₁) ((a, θ), 0) : (ℝ × ℝ) × ℂ →ₗ[ℝ] V 1))).1 hinj

include hH hJ hec hρd hmaps hDinj hsph hP hdir hζ₁ in
lemma c3n_jtilde_rel (a θ : ℝ) (δ : (ℝ × ℝ) × ℂ) :
    ∃ δ' : (ℝ × ℝ) × ℂ, Jtilde H J (c3nPhi H J e ζ₁ ((a, θ), 0))
        (fderiv ℝ (c3nPhi H J e ζ₁) ((a, θ), 0) δ) =
      fderiv ℝ (c3nPhi H J e ζ₁) ((a, θ), 0) δ' ∧ δ'.2 = Complex.I * δ.2 := by
  set z := ζ₁ * Complex.exp (θ * Complex.I) with hzdef
  have hz1 : ‖z‖ = 1 := c3n_zc_norm hζ₁ θ
  have hzb : z ∈ ball (0 : ℂ) ρd := by rw [mem_ball_zero_iff, hz1]; exact hρd
  have hzs : z ∈ sphere (0 : ℂ) 1 := by rw [mem_sphere_zero_iff_norm]; exact hz1
  have hkpos := hdir z hzs
  have hE := (jtilde_frame_of_mem_energySurface H hH J hJ (e z) (hmaps hzb) (fderiv ℝ e z z)
    (c3n_dH_De hH hec hmaps hzb z) (c3n_piXi_ne hH hec hρd hmaps hDinj P hP hsph hdir hζ₁ θ)
    (Real.exp (2 * a)) _ (Real.exp_pos _) hkpos.ne').2
  obtain ⟨α', β', h⟩ := hE δ.1.1 δ.1.2 δ.2.re δ.2.im
  refine ⟨((α', β'), ⟨-δ.2.im, δ.2.re⟩), ?_, ?_⟩
  · rw [c3n_Phi_zero hH hmaps ζ₁ hζ₁ hρd, c3n_fderiv_zero hH hJ hec hρd hmaps P hP hsph hζ₁,
      c3n_fderiv_zero hH hJ hec hρd hmaps P hP hsph hζ₁]
    simp only [c3nW]
    rw [h]
  · apply Complex.ext <;> simp

end

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem exists_normalCoord_of_mem_range_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀) (p : V 1) (hp : p ∈ Set.range P.x) :
    ∃ (W : Set (V 1)) (N : V 1 → ℂ) (M : ℝ), IsOpen W ∧ p ∈ W ∧ ContDiffOn ℝ ∞ N W ∧
      (∀ y ∈ W, y ≠ 0 ∧ (N y = 0 ↔ proj H y ∈ Set.range P.x)) ∧
      (∀ y ∈ W, y ∈ e '' closedBall 0 1 → (N y).im = 0) ∧
      ∀ y ∈ W, ∀ v : V 1,
        ‖fderiv ℝ N y v + Complex.I * fderiv ℝ N y (Jtilde H J y v)‖ ≤ M * ‖N y‖ * ‖v‖ := by
  obtain ⟨⟨ρd, ⟨hec, hρd, hmaps, hinjD, hDinj⟩, -⟩, hsph, hdir, -, -, -⟩ := he
  obtain ⟨-, hps, has, hrep, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hpS : p ∈ energySurface H := by obtain ⟨τ, rfl⟩ := hp; exact P.mem τ
  have hp0 : p ≠ 0 := c3n_ne_zero_of_mem hH hpS
  have hp' := hp
  rw [← hsph] at hp'
  obtain ⟨ζ₁, hζ₁s, hζ₁p⟩ := hp'
  have hζ₁ : ‖ζ₁‖ = 1 := by simpa using hζ₁s
  have hζ₁0 : ζ₁ ≠ 0 := by intro h; rw [h, norm_zero] at hζ₁; exact zero_ne_one hζ₁
  set Φ := c3nPhi H J e ζ₁ with hΦdef
  set q₀ : (ℝ × ℝ) × ℂ := ((0, 0), 0) with hq₀
  set g : (ℝ × ℝ) × ℂ → V 1 := fun q => e (c3nZ ζ₁ q) + q.2.im • c3nW H J e (c3nZ ζ₁ q)
  have hZq₀ : c3nZ ζ₁ q₀ = ζ₁ := by simp [hq₀, c3nZ]
  have hζ₁b : ζ₁ ∈ ball (0 : ℂ) ρd := by rw [mem_ball_zero_iff, hζ₁]; exact hρd
  have hZq₀' : c3nZ ζ₁ ((0, 0), 0) = ζ₁ := hZq₀
  have hgq₀ : g q₀ = p := by simp [g, hZq₀', hq₀, hζ₁p]
  have hΦq₀ : Φ q₀ = p := by
    have := c3n_Phi_zero hH hmaps (J := J) ζ₁ hζ₁ hρd 0 0
    simp only [mul_zero, Real.exp_zero, one_smul, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one] at this
    rw [hΦdef, this, hζ₁p]
  -- a ball on which `Φ` is smooth
  have hev : ∀ᶠ q in 𝓝 q₀, c3nZ ζ₁ q ∈ ball (0 : ℂ) ρd ∧ g q ≠ 0 := by
    have h1 : ∀ᶠ q in 𝓝 q₀, c3nZ ζ₁ q ∈ ball (0 : ℂ) ρd :=
      (c3n_Z_contDiff ζ₁).continuous.continuousAt.eventually
        (isOpen_ball.mem_nhds (by rw [hZq₀]; exact hζ₁b))
    have hgc : ContinuousAt g q₀ :=
      (c3n_g_contDiffAt hH hJ hec hmaps ζ₁ (by rw [hZq₀]; exact hζ₁b)).continuousAt
    have h2 : ∀ᶠ q in 𝓝 q₀, g q ≠ 0 := hgc.eventually_ne (by rw [hgq₀]; exact hp0)
    exact h1.and h2
  obtain ⟨ε₀, hε₀, hε₀b⟩ := Metric.eventually_nhds_iff.1 hev
  have hΦon : ContDiffOn ℝ ∞ Φ (ball q₀ ε₀) := fun q hq =>
    (c3n_Phi_contDiffAt hH hJ hec hmaps ζ₁ (hε₀b hq).1 (hε₀b hq).2).contDiffWithinAt
  have hΦne : ∀ q ∈ ball q₀ ε₀, Φ q ≠ 0 := by
    intro q hq
    have hg := (hε₀b hq).2
    have hpr := (hrep _ hg).1
    have hpr0 : proj H (g q) ≠ 0 := c3n_ne_zero_of_mem hH hpr
    exact smul_ne_zero (Real.exp_pos _).ne' hpr0
  -- the derivative at `q₀` as an equivalence
  obtain ⟨hinj₀, hsurj₀⟩ := c3n_fderiv_bij hH hJ hec hρd hmaps hDinj P hP hsph hdir hζ₁ 0 0
  set L := ContinuousLinearEquiv.ofBijective (fderiv ℝ Φ q₀) (LinearMap.ker_eq_bot.2 hinj₀)
    (LinearMap.range_eq_top.2 hsurj₀) with hLdef
  have hL : HasFDerivAt Φ (L : (ℝ × ℝ) × ℂ →L[ℝ] V 1) q₀ := by
    rw [hLdef, ContinuousLinearEquiv.coe_ofBijective]
    exact ((c3n_Phi_contDiffAt hH hJ hec hmaps ζ₁ (by rw [hZq₀]; exact hζ₁b)
      (show g q₀ ≠ 0 by rw [hgq₀]; exact hp0)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨δ, hδ, hδε, Ψ, hWo, hΨC, hΨ⟩ :=
    exists_contDiffOn_leftInverse_on_image_ball Φ (ball q₀ ε₀) isOpen_ball hΦon q₀
      (mem_ball_self hε₀) L hL ε₀ hε₀
  set W₀ := Φ '' ball q₀ δ with hW₀
  have hδsub : ball q₀ δ ⊆ ball q₀ ε₀ := ball_subset_ball hδε
  set N : V 1 → ℂ := fun y => (Ψ y).2 with hNdef
  have hNC : ContDiffOn ℝ ∞ N W₀ := contDiff_snd.comp_contDiffOn hΨC
  have hW₀ne : ∀ y ∈ W₀, y ≠ 0 := by
    rintro y ⟨q, hq, rfl⟩; exact hΦne q (hδsub hq)
  -- the Cauchy–Riemann defect
  set mulI : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ Complex.I
  set F : V 1 → (V 1 →L[ℝ] ℂ) := fun y =>
    fderiv ℝ N y + mulI.comp ((fderiv ℝ N y).comp (Jtilde H J y)) with hFdef
  have hFapply : ∀ y v, F y v = fderiv ℝ N y v + Complex.I * fderiv ℝ N y (Jtilde H J y v) := by
    intro y v; simp [hFdef, mulI]
  have hdN : ContDiffOn ℝ ∞ (fderiv ℝ N) W₀ := hNC.fderiv_of_isOpen hWo (by simp)
  have hJt : ContDiffOn ℝ ∞ (Jtilde H J) W₀ := fun y hy =>
    (c3n_Jt_contDiffAt hH hJ (hW₀ne y hy)).contDiffWithinAt
  have hFC : ContDiffOn ℝ ∞ F W₀ :=
    hdN.add (contDiffOn_const.clm_comp (hdN.clm_comp hJt))
  set G := F ∘ Φ
  have hGC : ContDiffOn ℝ 1 G (ball q₀ δ) :=
    (hFC.comp (hΦon.mono hδsub) (fun q hq => ⟨q, hq, rfl⟩)).of_le (by simp)
  -- `G` vanishes on `σ = 0`
  have hG0 : ∀ x : ℝ × ℝ, (x, (0 : ℂ)) ∈ ball q₀ δ → G (x, 0) = 0 := by
    rintro ⟨a, θ⟩ hq
    set q : (ℝ × ℝ) × ℂ := ((a, θ), 0)
    obtain ⟨hinv, hcomp⟩ := hΨ q hq
    have hyW : Φ q ∈ W₀ := ⟨q, hq, rfl⟩
    have hΨd : DifferentiableAt ℝ Ψ (Φ q) :=
      (hΨC.contDiffAt (hWo.mem_nhds hyW)).differentiableAt (by simp)
    have hNd : fderiv ℝ N (Φ q) = (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℂ).comp (fderiv ℝ Ψ (Φ q)) :=
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℂ).hasFDerivAt.comp (Φ q) hΨd.hasFDerivAt).fderiv
    have hNv : ∀ δv, fderiv ℝ N (Φ q) (fderiv ℝ Φ q δv) = δv.2 := by
      intro δv
      rw [hNd, ContinuousLinearMap.comp_apply]
      have := congrArg (fun T : (ℝ × ℝ) × ℂ →L[ℝ] (ℝ × ℝ) × ℂ => T δv) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
      rw [this]; rfl
    obtain ⟨-, hsurj⟩ := c3n_fderiv_bij hH hJ hec hρd hmaps hDinj P hP hsph hdir hζ₁ a θ
    show F (Φ q) = 0
    ext1 v
    obtain ⟨δv, rfl⟩ := hsurj v
    obtain ⟨δ', hδ'1, hδ'2⟩ := c3n_jtilde_rel hH hJ hec hρd hmaps hDinj P hP hsph hdir hζ₁ a θ δv
    rw [hFapply, hδ'1, hNv, hNv, hδ'2, ContinuousLinearMap.zero_apply, ← mul_assoc,
      Complex.I_mul_I]
    ring
  obtain ⟨r, hr, M, hM⟩ := exists_norm_le_mul_norm_snd_of_eq_zero G (ball q₀ δ) isOpen_ball hGC
    hG0 (0, 0) (mem_ball_self hδ)
  set r' := min r δ
  have hr' : 0 < r' := lt_min hr hδ
  -- choice of radii for the zero set and the disk
  have hlog : ContinuousAt (fun ζ : ℂ => Real.log ‖ζ‖) ζ₁ :=
    (Real.continuousAt_log (by rw [hζ₁]; exact one_ne_zero)).comp continuous_norm.continuousAt
  have harg : ContinuousAt (fun ζ : ℂ => Complex.arg (ζ / ζ₁)) ζ₁ := by
    have h1 : ContinuousAt (fun ζ : ℂ => ζ / ζ₁) ζ₁ := continuousAt_id.div_const ζ₁
    have h2 : ContinuousAt Complex.arg 1 := Complex.continuousAt_arg (by simp)
    exact h2.comp_of_eq h1 (div_self hζ₁0)
  have hev2 : ∀ᶠ ζ in 𝓝 ζ₁, |Real.log ‖ζ‖| < r' ∧ |Complex.arg (ζ / ζ₁)| < r' ∧ ζ ≠ 0 := by
    have h1 : ∀ᶠ ζ in 𝓝 ζ₁, |Real.log ‖ζ‖| < r' := by
      have := hlog.eventually (Metric.ball_mem_nhds (Real.log ‖ζ₁‖) hr')
      filter_upwards [this] with ζ hζ
      rw [hζ₁, Real.log_one] at hζ
      simpa [Real.dist_eq] using hζ
    have h2 : ∀ᶠ ζ in 𝓝 ζ₁, |Complex.arg (ζ / ζ₁)| < r' := by
      have := harg.eventually (Metric.ball_mem_nhds (Complex.arg (ζ₁ / ζ₁)) hr')
      filter_upwards [this] with ζ hζ
      rw [div_self hζ₁0, Complex.arg_one] at hζ
      simpa [Real.dist_eq] using hζ
    exact h1.and (h2.and (eventually_ne_nhds hζ₁0))
  obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff.1 hev2
  have hcb : Set.InjOn e (closedBall 0 1) :=
    hinjD.mono (closedBall_subset_ball hρd)
  obtain ⟨η', hη', hη'b⟩ := exists_pos_forall_dist_lt_of_injOn_of_isCompact e (closedBall 0 1)
    (isCompact_closedBall 0 1) hec.continuous.continuousOn hcb ζ₁
    (sphere_subset_closedBall hζ₁s) η hη
  rw [hζ₁p] at hη'b
  have hprojc : ContinuousAt (proj H) p := (hps.continuousOn.continuousAt (isOpen_ne.mem_nhds hp0))
  have hac : ContinuousAt (aCoord H) p := (has.continuousOn.continuousAt (isOpen_ne.mem_nhds hp0))
  have hap : aCoord H p = 0 := by
    simp [aCoord, c3n_scale_mem hH hpS]
  have hpp : proj H p = p := c3n_proj_mem hH hpS
  have hev3 : ∀ᶠ y in 𝓝 p, dist (proj H y) p < η' ∧ |aCoord H y| < r' ∧ dist y p < η' := by
    have h1 := hprojc.eventually (Metric.ball_mem_nhds (proj H p) hη')
    have h2 := hac.eventually (Metric.ball_mem_nhds (aCoord H p) hr')
    have h3 : ∀ᶠ y in 𝓝 p, dist y p < η' := Metric.ball_mem_nhds p hη'
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    rw [hpp] at hy1; rw [hap] at hy2
    exact ⟨hy1, by simpa [Real.dist_eq] using hy2, hy3⟩
  obtain ⟨η₃, hη₃, hη₃b⟩ := Metric.eventually_nhds_iff.1 hev3
  set W := (W₀ ∩ Ψ ⁻¹' ball q₀ r') ∩ ball p η₃ with hWdef
  have hWopen : IsOpen W :=
    (hΨC.continuousOn.isOpen_inter_preimage hWo isOpen_ball).inter isOpen_ball
  have hq₀δ : q₀ ∈ ball q₀ δ := mem_ball_self hδ
  have hΨp : Ψ p = q₀ := by rw [← hΦq₀]; exact (hΨ q₀ hq₀δ).1
  have hpW : p ∈ W := ⟨⟨⟨q₀, hq₀δ, hΦq₀⟩, by rw [Set.mem_preimage, hΨp]; exact mem_ball_self hr'⟩,
    mem_ball_self hη₃⟩
  -- points of `W`
  have hWpt : ∀ y ∈ W, ∃ q ∈ ball q₀ δ, Φ q = y ∧ Ψ y = q ∧ dist q q₀ < r' := by
    rintro y ⟨⟨⟨q, hq, rfl⟩, hΨy⟩, -⟩
    have hinv := (hΨ q hq).1
    refine ⟨q, hq, rfl, hinv, ?_⟩
    rw [Set.mem_preimage, hinv] at hΨy; exact hΨy
  -- membership of `((a, θ), σ)` in the balls
  have hball : ∀ (a θ : ℝ) (σ : ℂ), |a| < r' → |θ| < r' → ‖σ‖ < r' →
      dist (((a, θ), σ) : (ℝ × ℝ) × ℂ) q₀ < r' := by
    intro a θ σ ha hθ hσ
    simp only [hq₀, Prod.dist_eq, Real.dist_eq, sub_zero, dist_zero_right]
    exact max_lt (max_lt ha hθ) hσ
  refine ⟨W, N, M, hWopen, hpW, hNC.mono (fun y hy => hy.1.1), ?_, ?_, ?_⟩
  · -- the zero set
    intro y hy
    obtain ⟨q, hq, hqy, hΨy, hqd⟩ := hWpt y hy
    have hy0 : y ≠ 0 := hqy ▸ hΦne q (hδsub hq)
    refine ⟨hy0, ⟨fun hN => ?_, fun hpr => ?_⟩⟩
    · have hq2 : q.2 = 0 := by rw [← hΨy]; exact hN
      obtain ⟨⟨a, θ⟩, σ⟩ := q
      simp only at hq2
      subst hq2
      rw [← hqy, hΦdef, c3n_Phi_zero hH hmaps ζ₁ hζ₁ hρd,
        proj_smul_eq_of_mem_energySurface H hH _ (hmaps (by
          rw [mem_ball_zero_iff, c3n_zc_norm hζ₁ θ]; exact hρd)) _ (Real.exp_pos _), ← hsph]
      exact ⟨_, by rw [mem_sphere_zero_iff_norm]; exact c3n_zc_norm hζ₁ θ, rfl⟩
    · rw [← hsph] at hpr
      obtain ⟨ζ, hζs, hζy⟩ := hpr
      have hζ1 : ‖ζ‖ = 1 := by simpa using hζs
      have hy3 := hη₃b hy.2
      have hdζ := hη'b ζ (sphere_subset_closedBall hζs) (by rw [hζy]; exact hy3.1)
      obtain ⟨-, harg', -⟩ := hηb hdζ
      set θ' := Complex.arg (ζ / ζ₁)
      have hzθ : ζ₁ * Complex.exp (θ' * Complex.I) = ζ := by
        have h := Complex.norm_mul_exp_arg_mul_I (ζ / ζ₁)
        rw [norm_div, hζ1, hζ₁, div_one, Complex.ofReal_one, one_mul] at h
        rw [h]; field_simp
      set q' : (ℝ × ℝ) × ℂ := ((aCoord H y, θ'), 0)
      have hq'd : dist q' q₀ < r' := hball _ _ _ hy3.2.1 harg' (by simpa using hr')
      have hq'δ : q' ∈ ball q₀ δ := lt_of_lt_of_le hq'd (min_le_right _ _)
      have hΦq' : Φ q' = y := by
        rw [hΦdef, c3n_Phi_zero hH hmaps ζ₁ hζ₁ hρd, hzθ, hζy]
        exact ((hrep y hy0).2).symm
      have := (hΨ q' hq'δ).1
      rw [hΦq'] at this
      show (Ψ y).2 = 0
      rw [this]
  · -- realness on the disk
    rintro y hy ⟨ζ, hζb, rfl⟩
    have hy3 := hη₃b hy.2
    have hdζ := hη'b ζ hζb hy3.2.2
    obtain ⟨hlg, harg', hζ0⟩ := hηb hdζ
    set θ' := Complex.arg (ζ / ζ₁)
    set s' := Real.log ‖ζ‖
    have hζn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
    have hzθ : c3nZ ζ₁ ((0, θ'), (s' : ℂ)) = ζ := by
      simp only [c3nZ, Complex.ofReal_re]
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hζn]
      have h := Complex.norm_mul_exp_arg_mul_I (ζ / ζ₁)
      rw [norm_div, hζ₁, div_one] at h
      rw [h]; field_simp
    set q' : (ℝ × ℝ) × ℂ := ((0, θ'), (s' : ℂ))
    have hq'd : dist q' q₀ < r' := hball _ _ _ (by simpa using hr') harg' (by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hlg)
    have hq'δ : q' ∈ ball q₀ δ := lt_of_lt_of_le hq'd (min_le_right _ _)
    have hζρ : ζ ∈ ball (0 : ℂ) ρd :=
      closedBall_subset_ball hρd hζb
    have hΦq' : Φ q' = e ζ := by
      simp only [hΦdef, c3nPhi, q', hzθ, Complex.ofReal_im, zero_smul, add_zero, mul_zero,
        Real.exp_zero, one_smul]
      exact c3n_proj_mem hH (hmaps hζρ)
    have := (hΨ q' hq'δ).1
    rw [hΦq'] at this
    show (Ψ (e ζ)).2.im = 0
    rw [this]; simp [q']
  · -- the estimate
    intro y hy v
    obtain ⟨q, hq, hqy, hΨy, hqd⟩ := hWpt y hy
    have hqr : q ∈ ball (((0 : ℝ), (0 : ℝ)), (0 : ℂ)) r := lt_of_lt_of_le hqd (min_le_left _ _)
    have hb := hM q hqr
    have hGq : G q = F y := by simp [G, hqy]
    have hNy : N y = q.2 := by simp [hNdef, hΨy]
    rw [← hFapply, hNy]
    calc ‖F y v‖ ≤ ‖F y‖ * ‖v‖ := (F y).le_opNorm v
      _ ≤ M * ‖q.2‖ * ‖v‖ := by
        rw [← hGq]; exact mul_le_mul_of_nonneg_right hb (norm_nonneg v)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped ContDiff

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀) (p : V 1) (hp : p ∈ Set.range P.x) :
    ∃ (W : Set (V 1)) (N : V 1 → ℂ) (M : ℝ), IsOpen W ∧ p ∈ W ∧ ContDiffOn ℝ ∞ N W ∧
      (∀ y ∈ W, y ≠ 0 ∧ (N y = 0 ↔ proj H y ∈ Set.range P.x)) ∧
      (∀ y ∈ W, y ∈ e '' closedBall 0 1 → (N y).im = 0) ∧
      ∀ y ∈ W, ∀ v : V 1,
        ‖fderiv ℝ N y v + Complex.I * fderiv ℝ N y (Jtilde H J y v)‖ ≤ M * ‖N y‖ * ‖v‖ :=
  exists_normalCoord_of_mem_range_aux H hH J hJ P hP e z₀ he p hp
