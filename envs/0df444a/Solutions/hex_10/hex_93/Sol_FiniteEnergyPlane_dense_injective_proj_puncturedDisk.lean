-- Prove2me | solution 1 for FiniteEnergyPlane.dense_injective_proj_puncturedDisk
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-13T22:02:15.312674+00:00
-- url     : https://prove2.me/submissions/e0e6d9c7-d1fe-4ffa-b1de-bc2551eef2ac

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Definitions.hex_98.hex_ce.Def_FiniteEnergyPlane_Asymptotics
import Definitions.hex_7f.hex_5e.Def_FiniteEnergyPlane_Fredholm
import Theorems.hex_1c.hex_58.Thm_FiniteEnergyPlane_rescale_isFiniteEnergyCurve
import Theorems.hex_37.hex_c1.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.hex_b0.hex_23.Thm_FiniteEnergyPlane_eventually_dlambdaDensity_ne_zero_of_isPreconnected
import Theorems.hex_44.hex_d1.Thm_FiniteEnergyPlane_exists_continuousOn_partner_of_forall_exists
import Theorems.hex_6c.hex_da.Thm_FiniteEnergyPlane_exists_tendsto_eq_of_continuousOn_ball
import Theorems.hex_9a.hex_2c.Thm_FiniteEnergyPlane_exists_notMem_range_of_injective_fderiv
import Theorems.hex_48.hex_ef.Thm_FiniteEnergyPlane_forall_exists_eq_shiftA_of_isOpen_puncturedDisk
import Theorems.hex_af.hex_a0.Thm_FiniteEnergyPlane_false_of_forall_exists_eq_shiftA_puncturedDisk
import Theorems.hex_73.hex_87.Thm_FiniteEnergyPlane_exists_holomorphic_eqOn_of_accPt_intersection
import Theorems.hex_4c.hex_64.Thm_FiniteEnergyPlane_injOn_ball_of_hasStrictFDerivAt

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

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff Real

/-- Away from `0`, the symplectization coordinates `aCoord H` and `proj H` are smooth. -/
theorem contDiffAt_aCoord_proj_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (y : V n) (hy : y ≠ 0) : ContDiffAt ℝ ∞ (aCoord H) y ∧ ContDiffAt ℝ ∞ (proj H) y := by
  have hr := (ka_scale_spec H hH y hy).1
  have hd : ContDiffAt ℝ ∞ (scaleToS H) y := ka_scale_contDiffAt H hH y hy
  constructor
  · have : aCoord H = fun y => (-1 / 2 : ℝ) * Real.log (scaleToS H y) := by
      funext y; unfold aCoord; ring
    rw [this]
    exact contDiffAt_const.mul (hd.log hr.ne')
  · have : proj H = fun y => scaleToS H y • y := rfl
    rw [this]
    exact hd.smul contDiffAt_id

theorem emb_exp_aCoord_smul_proj {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (y : V n) (hy : y ≠ 0) : Real.exp (2 * aCoord H y) • proj H y = y := by
  have hr := (ka_scale_spec H hH y hy).1
  have e : Real.exp (2 * aCoord H y) = (scaleToS H y)⁻¹ := by
    unfold aCoord
    rw [show 2 * (-Real.log (scaleToS H y) / 2) = -Real.log (scaleToS H y) by ring,
      Real.exp_neg, Real.exp_log hr]
  rw [e]
  unfold proj
  rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- If `u : E → V n` is differentiable at `z`, `u z ≠ 0`, then the derivative of `u` at `z` is
injective if and only if the derivative at `z` of the symplectization coordinates
`w ↦ (aCoord H (u w), proj H (u w))` is. -/
theorem injective_fderiv_aCoord_proj_comp_iff_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (u : E → V n) (z : E)
    (hu : DifferentiableAt ℝ u z) (h0 : u z ≠ 0) :
    Function.Injective (fderiv ℝ (fun w => (aCoord H (u w), proj H (u w))) z) ↔
      Function.Injective (fderiv ℝ u z) := by
  obtain ⟨ha, hp⟩ := contDiffAt_aCoord_proj_aux H hH (u z) h0
  have hda : DifferentiableAt ℝ (aCoord H) (u z) := ha.differentiableAt (by simp)
  have hdp : DifferentiableAt ℝ (proj H) (u z) := hp.differentiableAt (by simp)
  have hA : HasFDerivAt (fun w => aCoord H (u w)) ((fderiv ℝ (aCoord H) (u z)).comp (fderiv ℝ u z)) z :=
    hda.hasFDerivAt.comp z hu.hasFDerivAt
  have hB : HasFDerivAt (fun w => proj H (u w)) ((fderiv ℝ (proj H) (u z)).comp (fderiv ℝ u z)) z :=
    hdp.hasFDerivAt.comp z hu.hasFDerivAt
  have hG := hA.prodMk hB
  rw [hG.fderiv]
  -- the formula expressing `u` through its coordinates
  have hev : (fun w => Real.exp (2 * aCoord H (u w)) • proj H (u w)) =ᶠ[𝓝 z] u := by
    filter_upwards [hu.continuousAt.eventually_ne h0] with w hw
    exact emb_exp_aCoord_smul_proj H hH (u w) hw
  have hexp := (hA.const_mul 2).exp
  have hsm := (hexp.smul hB).congr_of_eventuallyEq hev.symm
  have hdu := hsm.unique hu.hasFDerivAt
  constructor
  · intro hinj
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply (injective_iff_map_eq_zero _).1 hinj
    simp [hv]
  · intro hinj
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply (injective_iff_map_eq_zero _).1 hinj
    have hv1 : ((fderiv ℝ (aCoord H) (u z)).comp (fderiv ℝ u z)) v = 0 := congrArg Prod.fst hv
    have hv2 : ((fderiv ℝ (proj H) (u z)).comp (fderiv ℝ u z)) v = 0 := congrArg Prod.snd hv
    rw [← hdu]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.mul_apply']
    simp [hv1, hv2]

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Radial scaling in the symplectization: `proj` is invariant and `a` shifts by `log c / 2`. -/
theorem ff_proj_aCoord_smul {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (c : ℝ) (hc : 0 < c) (y : V n) (hy : y ≠ 0) :
    proj H (c • y) = proj H y ∧ aCoord H (c • y) = aCoord H y + Real.log c / 2 := by
  obtain ⟨r, ⟨hr0, hr1⟩, hru⟩ := hH.2.1 y hy
  have e1 : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := ⟨r, hr0, hr1⟩
  have e2 : ∃ r : ℝ, 0 < r ∧ H (r • (c • y)) = 1 :=
    ⟨r / c, div_pos hr0 hc, by rw [smul_smul, div_mul_cancel₀ _ hc.ne']; exact hr1⟩
  have h1 : scaleToS H y = r := by
    unfold scaleToS
    rw [dif_pos e1]
    exact hru _ (Classical.choose_spec e1)
  have h2 : scaleToS H (c • y) = r / c := by
    unfold scaleToS
    rw [dif_pos e2]
    have hs2 := Classical.choose_spec e2
    have := hru (Classical.choose e2 * c) ⟨mul_pos hs2.1 hc, by rw [← smul_smul]; exact hs2.2⟩
    rw [← this, mul_div_cancel_right₀ _ hc.ne']
  refine ⟨?_, ?_⟩
  · unfold proj
    rw [h1, h2, smul_smul, div_mul_cancel₀ _ hc.ne']
  · unfold aCoord
    rw [h1, h2, Real.log_div hr0.ne' hc.ne']
    ring

theorem isNondegenerateEnd_shiftA_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (u : ℂ → V n) (hu : ∀ z, u z ≠ 0) (e : ℝ → ℝ → ℂ) (P : ReebOrbit H) (ε : ℝ)
    (h : IsNondegenerateEnd H u e P ε) (c : ℝ) :
    IsNondegenerateEnd H (shiftA c u) e P ε := by
  obtain ⟨d, c', b, hb, h1, h2⟩ := h
  have hexp := Real.exp_pos (2 * c)
  have hs : ∀ z, proj H (shiftA c u z) = proj H (u z) ∧
      aCoord H (shiftA c u z) = aCoord H (u z) + c := by
    intro z
    have := ff_proj_aCoord_smul H hH _ hexp (u z) (hu z)
    refine ⟨this.1, ?_⟩
    have h3 := this.2
    rw [Real.log_exp] at h3
    simpa [shiftA, mul_div_assoc] using h3
  refine ⟨d + c, c', b, hb, ?_, ?_⟩
  · convert h1 using 2 with p
    simp only [endA, (hs _).2]
    ring
  · convert h2 using 3 with p
    simp only [endW, (hs _).1]

theorem isFastPlane_shiftA_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1)
    (hu : IsFastPlane H J u) (c : ℝ) : IsFastPlane H J (shiftA c u) := by
  obtain ⟨hfe, ⟨P, hP, hnd⟩, hwind⟩ := hu
  have hexp := Real.exp_pos (2 * c)
  have h0 : ∀ z, u z ≠ 0 := fun z => hfe.2.1 z (Set.mem_univ z)
  refine ⟨?_, ⟨P, hP, isNondegenerateEnd_shiftA_aux H hH u h0 cylInf P 1 hnd c⟩, ?_⟩
  · have := (rescale_isFiniteEnergyCurve H hH J hJ Set.univ isOpen_univ u hfe 0 1 one_pos _ hexp).1
    have e : shiftA c u = fun w => Real.exp (2 * c) • u w := rfl
    rw [e]
    simpa using this
  · have hpi : piDs H (shiftA c u) = piDs H u := by
      have hw : (fun z => proj H (shiftA c u z)) = fun z => proj H (u z) := by
        funext z
        exact (ff_proj_aCoord_smul H hH _ hexp (u z) (h0 z)).1
      funext z
      have hw' : proj H (shiftA c u z) = proj H (u z) := congrFun hw z
      simp only [piDs, hw, hw']
    simpa only [HasWindPi, hpi] using hwind

end FiniteEnergyPlane

/-! Helpers for HWZ III Thm 1.14 (dense injective points of the projection). -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

lemma t114_isOpen_D (Γ : Finset ℂ) : IsOpen (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) :=
  isOpen_ball.sdiff Γ.finite_toSet.isClosed

lemma t114_isPathConnected_ball_diff (Γ : Set ℂ) (hΓ : Γ.Countable) :
    IsPathConnected (ball (0 : ℂ) 1 \ Γ) := by
  set h := (Homeomorph.unitBall : ℂ ≃ₜ ball (0 : ℂ) 1) with hh
  set ψ : ℂ → ℂ := fun x => (h x : ℂ) with hψ
  have hψc : Continuous ψ := continuous_subtype_val.comp h.continuous
  have hψinj : Function.Injective ψ := fun x y hxy => h.injective (Subtype.ext hxy)
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  have hG := (hΓ.preimage hψinj).isPathConnected_compl_of_one_lt_rank hrank
  have himg : ψ '' (ψ ⁻¹' Γ)ᶜ = ball (0 : ℂ) 1 \ Γ := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨(h x).2, hx⟩
    · rintro ⟨hy, hyΓ⟩
      refine ⟨h.symm ⟨y, hy⟩, ?_, ?_⟩
      · show ψ (h.symm ⟨y, hy⟩) ∉ Γ
        simp only [hψ, Homeomorph.apply_symm_apply]; exact hyΓ
      · simp only [hψ, Homeomorph.apply_symm_apply]
  rw [← himg]
  exact hG.image hψc

lemma t114_isPreconnected_D (Γ : Finset ℂ) : IsPreconnected (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) :=
  (t114_isPathConnected_ball_diff _ Γ.finite_toSet.countable).isConnected.isPreconnected

lemma t114_D_subset (Γ : Finset ℂ) : ball (0 : ℂ) 1 \ (Γ : Set ℂ) ⊆ closedBall 0 1 \ Γ :=
  Set.diff_subset_diff_left ball_subset_closedBall

lemma t114_isFEC {H : V 1 → ℝ} {J : V 1 → V 1 →L[ℝ] V 1} {e : ℂ → V 1} {z₀ : ℂ} {A : Set ℂ}
    {Γ : Finset ℂ} {u : ℂ → V 1} (hu : IsDiskCurve H J e z₀ A Γ u) :
    IsFiniteEnergyCurve H J (ball 0 1 \ Γ) u :=
  ⟨hu.2.1.mono (t114_D_subset Γ), fun z hz => hu.2.2.1 z (t114_D_subset Γ hz), hu.2.2.2.1,
    hu.2.2.2.2.1⟩

lemma t114_shiftA_eq (u : ℂ → V 1) (τ : ℝ) :
    shiftA τ u = fun w => Real.exp (2 * τ) • u ((0 : ℂ) + (1 : ℝ) • w) := by
  funext w; simp [shiftA]

lemma t114_isFEC_shiftA (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (U : Set ℂ) (hU : IsOpen U)
    (u : ℂ → V 1) (hu : IsFiniteEnergyCurve H J U u) (τ : ℝ) :
    IsFiniteEnergyCurve H J U (shiftA τ u) := by
  have h := (rescale_isFiniteEnergyCurve H hH J hJ U hU u hu 0 1 one_pos (Real.exp (2 * τ))
    (Real.exp_pos _)).1
  have hset : {w : ℂ | (0 : ℂ) + (1 : ℝ) • w ∈ U} = U := by ext w; simp
  rw [hset] at h
  rw [t114_shiftA_eq]; exact h

lemma t114_fderiv_inj {Γ : Finset ℂ} {u : ℂ → V 1} (hemb : IsEmbeddedOnDisk Γ u) :
    ∀ z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), Function.Injective (fderiv ℝ u z) := by
  intro z hz
  have h := hemb.2 z (t114_D_subset Γ hz)
  rwa [fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hz.1)] at h

lemma t114_fderiv_shiftA_inj (U : Set ℂ) (hU : IsOpen U) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u U) (hi : ∀ z ∈ U, Function.Injective (fderiv ℝ u z)) (τ : ℝ) :
    ∀ z ∈ U, Function.Injective (fderiv ℝ (shiftA τ u) z) := by
  intro z hz
  have e : shiftA τ u = Real.exp (2 * τ) • u := rfl
  have hd : DifferentiableAt ℝ u z :=
    (hu.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  rw [e, fderiv_const_smul hd]
  intro a b hab
  simp only [ContinuousLinearMap.smul_apply] at hab
  exact hi z hz ((smul_right_injective _ (Real.exp_pos _).ne') hab)

lemma t114_shift_rel (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V 1) (τ : ℝ)
    (z w : ℂ) (hw : u w ≠ 0) (h : u z = shiftA τ u w) :
    proj H (u z) = proj H (u w) ∧ aCoord H (u z) = aCoord H (u w) + τ := by
  have h' : u z = Real.exp (2 * τ) • u w := h
  obtain ⟨h1, h2⟩ := ff_proj_aCoord_smul H hH (Real.exp (2 * τ)) (Real.exp_pos _) (u w) hw
  rw [h', h1, h2, Real.log_exp]
  exact ⟨rfl, by ring⟩

lemma t114_eq_shiftA_of_proj_eq (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V 1)
    (z w : ℂ) (hz : u z ≠ 0) (hw : u w ≠ 0) (hp : proj H (u z) = proj H (u w)) :
    u z = shiftA (aCoord H (u z) - aCoord H (u w)) u w := by
  have ez := emb_exp_aCoord_smul_proj H hH (u z) hz
  have ew := emb_exp_aCoord_smul_proj H hH (u w) hw
  show u z = Real.exp (2 * (aCoord H (u z) - aCoord H (u w))) • u w
  have h1 : Real.exp (2 * (aCoord H (u z) - aCoord H (u w))) • u w =
      Real.exp (2 * (aCoord H (u z) - aCoord H (u w))) •
        (Real.exp (2 * aCoord H (u w)) • proj H (u w)) := by rw [ew]
  rw [h1, smul_smul, ← Real.exp_add, ← hp,
    show 2 * (aCoord H (u z) - aCoord H (u w)) + 2 * aCoord H (u w) = 2 * aCoord H (u z) by
      ring, ez]

lemma t114_shiftA_ne_self (u : ℂ → V 1) (τ : ℝ) (hτ : τ ≠ 0) (z : ℂ) (hz : u z ≠ 0) :
    u z ≠ shiftA τ u z := by
  intro h
  have h' : u z = Real.exp (2 * τ) • u z := h
  have h1 : (Real.exp (2 * τ) - 1) • u z = 0 := by rw [sub_smul, one_smul, ← h', sub_self]
  rcases smul_eq_zero.1 h1 with h2 | h2
  · have : Real.exp (2 * τ) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    have := Real.exp_injective this
    exact hτ (by linarith)
  · exact hz h2

lemma t114_aCoord_eq_zero_of_mem (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V 1)
    (hx : H x = 1) : aCoord H x = 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := hH.2.2 0 hx
    simp at this
  have e := emb_exp_aCoord_smul_proj H hH x hx0
  have hp : proj H x = x := by
    have h1 : proj H x = scaleToS H x • x := rfl
    have hspec := ka_scale_spec H hH x hx0
    have h1' : scaleToS H x = 1 :=
      (hH.2.1 x hx0).unique hspec ⟨one_pos, by simpa using hx⟩
    rw [h1, h1', one_smul]
  rw [hp] at e
  have h3 : (Real.exp (2 * aCoord H x) - 1) • x = 0 := by rw [sub_smul, one_smul, e, sub_self]
  rcases smul_eq_zero.1 h3 with h4 | h4
  · have : Real.exp (2 * aCoord H x) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    have := Real.exp_injective this
    linarith
  · exact absurd h4 hx0

end FiniteEnergyPlane

/-! Glue for HWZ III Thm 1.14 (dense injective points of the projection). -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology TopologicalSpace
open scoped ContDiff ENNReal Real

section omega

variable {n : ℕ}

/-- partner index -/
def t114mPt (k : Fin (2 * (n + 1))) : Fin (2 * (n + 1)) :=
  if h : (k : ℕ) % 2 = 0 then ⟨k + 1, by have := k.2; omega⟩ else ⟨k - 1, by have := k.2; omega⟩

lemma t114m_j0_smul (c : ℝ) (u : V n) : j0 (c • u) = c • j0 u := by
  funext k; simp only [j0, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

lemma t114m_dot_j0_anti (u v : V n) : dot (j0 u) v = - dot (j0 v) u := by
  rw [eq_neg_iff_add_eq_zero, dot, dot, ← Finset.sum_add_distrib]
  refine Finset.sum_involution (fun k _ => t114mPt k) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro k _
    simp only [t114mPt, j0]
    by_cases hk : (k : ℕ) % 2 = 0
    · have h1 : ((k : ℕ) + 1) % 2 ≠ 0 := by omega
      simp only [hk, h1, ↓reduceIte, ↓reduceDIte]
      have : (⟨(k:ℕ) + 1 - 1, by have := k.2; omega⟩ : Fin (2 * (n + 1))) = k := by
        ext; simp
      rw [this]; ring
    · have h1 : ((k : ℕ) - 1) % 2 = 0 := by omega
      simp only [hk, h1, ↓reduceIte, ↓reduceDIte]
      have : (⟨(k:ℕ) - 1 + 1, by have := k.2; omega⟩ : Fin (2 * (n + 1))) = k := by
        ext; simp; omega
      rw [this]; ring
  · intro k _ _ h
    simp only [t114mPt] at h; split_ifs at h with hk <;> simp only [Fin.ext_iff] at h <;> omega
  · intro k _
    by_cases hk : (k : ℕ) % 2 = 0
    · have h1 : ((k : ℕ) + 1) % 2 ≠ 0 := by omega
      simp only [t114mPt, hk, h1, ↓reduceDIte, Fin.ext_iff]; omega
    · have h1 : ((k : ℕ) - 1) % 2 = 0 := by omega
      simp only [t114mPt, hk, h1, ↓reduceDIte, Fin.ext_iff]; omega

lemma t114m_omega0_self (u : V n) : omega0 u u = 0 := by
  have := t114m_dot_j0_anti u u
  unfold omega0; linarith

lemma t114m_omega0_smul_left (c : ℝ) (u v : V n) : omega0 (c • u) v = c * omega0 u v := by
  simp [omega0, dot, t114m_j0_smul, Finset.mul_sum, mul_assoc]

lemma t114m_omega0_zero_right (u : V n) : omega0 u 0 = 0 := by
  simp [omega0, dot]

lemma t114m_continuousOn_omega0 {s : Set ℂ} {A B : ℂ → V n} (hA : ContinuousOn A s)
    (hB : ContinuousOn B s) : ContinuousOn (fun z => omega0 (A z) (B z)) s := by
  unfold omega0 dot
  refine continuousOn_finset_sum _ fun k _ => ?_
  refine ContinuousOn.mul ?_ ((continuous_apply k).comp_continuousOn hB)
  unfold j0
  split_ifs
  · exact ((continuous_apply _).comp_continuousOn hA).neg
  · exact (continuous_apply _).comp_continuousOn hA

end omega

/-- A set each of whose points has a neighbourhood meeting it in at most one point is countable. -/
lemma t114m_countable_of_subsingleton (S : Set ℂ)
    (h : ∀ z ∈ S, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ (S ∩ U).Subsingleton) : S.Countable := by
  classical
  choose! U hUo hzU hsub using h
  obtain ⟨T, hTS, hTc, hTcov⟩ := isOpen_biUnion_countable S U fun z hz => hUo z hz
  have hcov : S ⊆ ⋃ t ∈ T, S ∩ U t := by
    intro z hz
    have : z ∈ ⋃ t ∈ S, U t := Set.mem_biUnion hz (hzU z hz)
    rw [← hTcov] at this
    obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.1 this
    exact Set.mem_biUnion ht ⟨hz, hzt⟩
  exact (hTc.biUnion fun t ht => (hsub t (hTS ht)).countable).mono hcov

lemma t114m_injective_of_omega0_ne (D' : ℂ →L[ℝ] V 1) (h : omega0 (D' 1) (D' Complex.I) ≠ 0) :
    Function.Injective D' := by
  refine (injective_iff_map_eq_zero D').2 ?_
  intro v hv'
  have hdec : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  rw [hdec, map_add, map_smul, map_smul] at hv'
  by_contra hne
  by_cases hp : v.re = 0
  · have hq : v.im ≠ 0 := by
      intro hq; apply hne; apply Complex.ext <;> simp [hp, hq]
    rw [hp, zero_smul, zero_add] at hv'
    have hI : D' Complex.I = 0 := (smul_eq_zero.1 hv').resolve_left hq
    apply h; rw [hI]; exact t114m_omega0_zero_right _
  · have h0 : v.re • D' 1 = -(v.im • D' Complex.I) := eq_neg_of_add_eq_zero_left hv'
    have h1 : D' 1 = (-(v.re⁻¹ * v.im)) • D' Complex.I := by
      calc D' 1 = v.re⁻¹ • (v.re • D' 1) := (inv_smul_smul₀ hp _).symm
        _ = (-(v.re⁻¹ * v.im)) • D' Complex.I := by
          rw [h0, smul_neg, smul_smul, neg_smul]
    apply h; rw [h1, t114m_omega0_smul_left, t114m_omega0_self, mul_zero]

theorem dense_injective_proj_puncturedDisk_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (e : ℂ → V 1) (ρ : ℝ)
    (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (Γ : Finset ℂ) (u : ℂ → V 1)
    (hu : IsDiskCurve H J e z₀ (ball 0 ρ) Γ u) (hemb : IsEmbeddedOnDisk Γ u)
    (hpos : 0 < dlambdaEnergy H (ball 0 1 \ Γ) u)
    (hend : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.IsNondegenerate ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) :
    ball (0 : ℂ) 1 \ (Γ : Set ℂ) ⊆
      closure {z | z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ) ∧ dlambdaDensity H u z ≠ 0 ∧
        ∀ z' ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), proj H (u z') = proj H (u z) → z' = z} := by
  classical
  have hDo : IsOpen (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) := t114_isOpen_D Γ
  have hDsub : ball (0 : ℂ) 1 \ (Γ : Set ℂ) ⊆ closedBall 0 1 \ (Γ : Set ℂ) := t114_D_subset Γ
  have hDc : IsPreconnected (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) := t114_isPreconnected_D Γ
  have hfec : IsFiniteEnergyCurve H J (ball 0 1 \ Γ) u := t114_isFEC hu
  have hu0 : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), u z ≠ 0 := hfec.2.1
  have hinj : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), Function.Injective (fderiv ℝ u z) :=
    t114_fderiv_inj hemb
  set D : Set ℂ := ball (0 : ℂ) 1 \ (Γ : Set ℂ) with hD
  have hA : ∀ z ∈ D, ∀ᶠ y in 𝓝[≠] z, dlambdaDensity H u y ≠ 0 := fun z hz =>
    eventually_dlambdaDensity_ne_zero_of_isPreconnected H hH J hJ D hDo hDc u hfec.1 hu0
      hfec.2.2.1 hpos z hz
  set w : ℂ → V 1 := fun z => proj H (u z) with hw
  have hwc : ContDiffOn ℝ ∞ w D := fun x hx =>
    ((contDiffAt_aCoord_proj H hH (u x) (hu0 x hx)).2.comp x
      (hfec.1.contDiffAt (hDo.mem_nhds hx))).contDiffWithinAt
  have hwcont : ContinuousOn w D := hwc.continuousOn
  have hfd : ContinuousOn (fderiv ℝ w) D := hwc.continuousOn_fderiv_of_isOpen hDo (by simp)
  have hdc : ContinuousOn (dlambdaDensity H u) D := by
    have := t114m_continuousOn_omega0 (A := fun x => fderiv ℝ w x 1)
      (B := fun x => fderiv ℝ w x Complex.I)
      (hfd.clm_apply continuousOn_const) (hfd.clm_apply continuousOn_const)
    exact this
  have hac : ContinuousOn (fun z => aCoord H (u z)) D := fun x hx =>
    ((contDiffAt_aCoord_proj H hH (u x) (hu0 x hx)).1.continuousAt).comp_continuousWithinAt
      (hfec.1.continuousOn x hx)
  set Dreg : Set ℂ := {z | z ∈ D ∧ dlambdaDensity H u z ≠ 0} with hDreg
  have hDrego : IsOpen Dreg := by
    have := hdc.isOpen_inter_preimage hDo (isOpen_compl_singleton (x := (0 : ℝ)))
    exact this
  have hwinj : ∀ z ∈ Dreg, Function.Injective (fderiv ℝ w z) := fun z hz =>
    t114m_injective_of_omega0_ne _ hz.2
  have hwstrict : ∀ z ∈ D, HasStrictFDerivAt w (fderiv ℝ w z) z := fun z hz =>
    (hwc.contDiffAt (hDo.mem_nhds hz)).hasStrictFDerivAt (by simp)
  have hloc : ∀ ζ ∈ Dreg, ∃ δ > (0 : ℝ), Set.InjOn w (ball ζ δ) := fun ζ hζ =>
    injOn_ball_of_hasStrictFDerivAt (hwstrict ζ hζ.1) (hwinj ζ hζ)
  -- the boundary loop
  set γ : ℝ → V 1 := fun t => u (ccwLoop 1 t) with hγ
  have hloopC : ∀ t, ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ) := by
    intro t
    have hn : ‖ccwLoop 1 t‖ = 1 := by
      unfold ccwLoop; rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; simp
    refine ⟨by rw [mem_closedBall_zero_iff, hn], fun h => ?_⟩
    have := mem_ball_zero_iff.1 (hu.1 h)
    rw [hn] at this; exact lt_irrefl _ this
  have hloopc : ContDiff ℝ ∞ (ccwLoop 1) := by
    unfold ccwLoop
    exact contDiff_const.mul (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const))
  have hγc : ContDiff ℝ 1 γ := (hu.2.1.comp_contDiff hloopc hloopC).of_le (by simp)
  have hloopper : Function.Periodic (ccwLoop 1) 1 := by
    intro t
    unfold ccwLoop
    rw [show ((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hγper : Function.Periodic γ 1 := fun t => by simp only [hγ, hloopper t]
  have hγcl : IsClosed (Set.range γ) :=
    (hγper.compact_of_continuous one_ne_zero hγc.continuous).isClosed
  have hsph : ∀ z' ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), z' ∉ ball (0 : ℂ) 1 →
      w z' ∈ Set.range γ := by
    intro z' hz' hzb
    have hz1 : ‖z'‖ = 1 := by
      have := mem_closedBall_zero_iff.1 hz'.1
      rw [mem_ball_zero_iff, not_lt] at hzb; linarith
    have hloop : ccwLoop 1 (Complex.arg z' / (2 * π)) = z' := by
      unfold ccwLoop
      have : ((2 * π * (Complex.arg z' / (2 * π)) : ℝ) : ℂ) = (Complex.arg z' : ℂ) := by
        congr 1; field_simp
      rw [this]
      have h := Complex.norm_mul_exp_arg_mul_I z'
      rw [hz1] at h
      simpa using h
    obtain ⟨cc, hcc, -⟩ := hu.2.2.2.2.2
    obtain ⟨hcA, hue⟩ := hcc (Complex.arg z' / (2 * π))
    rw [hloop] at hue
    have hS : H (u z') = 1 := by rw [hue]; exact he.2.2.1 hcA
    have hx0 : u z' ≠ 0 := hu.2.2.1 z' hz'
    have h0 := t114_aCoord_eq_zero_of_mem H hH _ hS
    have h1 := emb_exp_aCoord_smul_proj H hH (u z') hx0
    rw [h0, mul_zero, Real.exp_zero, one_smul] at h1
    refine ⟨Complex.arg z' / (2 * π), ?_⟩
    show u (ccwLoop 1 (Complex.arg z' / (2 * π))) = proj H (u z')
    rw [hloop, h1]
  -- the closure statement
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_contra hno
  push_neg at hno
  set B0 : Set ℂ := ball x ε ∩ D with hB0
  have hB0o : IsOpen B0 := isOpen_ball.inter hDo
  set B1 : Set ℂ := B0 ∩ Dreg with hB1
  have hB1o : IsOpen B1 := hB0o.inter hDrego
  have hB1ne : B1.Nonempty := by
    have hB0x : ∀ᶠ y in 𝓝[≠] x, y ∈ B0 :=
      nhdsWithin_le_nhds (hB0o.mem_nhds ⟨mem_ball_self hε, hx⟩)
    obtain ⟨y, hyB, hyd⟩ := (hB0x.and (hA x hx)).exists
    exact ⟨y, hyB, hyB.2, hyd⟩
  obtain ⟨y1, hy1⟩ := hB1ne
  obtain ⟨y2, hy2B, hy2γ⟩ := exists_notMem_range_of_injective_fderiv w γ hγc y1
    ((hwc.contDiffAt (hDo.mem_nhds hy1.1.2)).of_le (by simp)) (hwinj y1 hy1.2) B1
    (hB1o.mem_nhds hy1)
  set B2 : Set ℂ := {z | z ∈ B1 ∧ w z ∉ Set.range γ} with hB2
  have hB2o : IsOpen B2 := by
    have := (hwcont.mono fun z hz => hz.1.2).isOpen_inter_preimage hB1o hγcl.isOpen_compl
    exact this
  -- the countable exceptional set
  set N : Set ℂ := {z | z ∈ D ∧ dlambdaDensity H u z = 0} with hN
  have hNc : N.Countable := by
    apply t114m_countable_of_subsingleton
    intro z hz
    obtain ⟨U, hUo, hzU, hUs⟩ := mem_nhdsWithin.1 (hA z hz.1)
    refine ⟨U, hUo, hzU, ?_⟩
    have key : ∀ a ∈ N ∩ U, a = z := by
      intro a ha
      by_contra hne
      exact hUs ⟨ha.2, hne⟩ ha.1.2
    intro a ha b hb
    rw [key a ha, key b hb]
  have hfib : ∀ y : V 1, {z | z ∈ Dreg ∧ w z = y}.Countable := by
    intro y
    apply t114m_countable_of_subsingleton
    intro z hz
    obtain ⟨δ, hδ, hδi⟩ := hloc z hz.1
    refine ⟨ball z δ, isOpen_ball, mem_ball_self hδ, ?_⟩
    intro a ha b hb
    exact hδi ha.2 hb.2 (ha.1.2.trans hb.1.2.symm)
  set E : Set ℂ := {z | z ∈ B2 ∧ ∃ z' ∈ N, w z' = w z} with hE
  have hEc : E.Countable := by
    refine (hNc.biUnion fun z' _ => hfib (w z')).mono ?_
    rintro z ⟨hzB, z', hz'N, hzw⟩
    exact Set.mem_biUnion hz'N ⟨hzB.1.2, hzw.symm⟩
  have hpart : ∀ z ∈ B2 \ E, ∃ z' ∈ Dreg, z' ≠ z ∧ w z' = w z := by
    rintro z ⟨hzB, hzE⟩
    have hzD : z ∈ D := hzB.1.1.2
    have hnot := hno z
    have hbad : ¬ ∀ z' ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), proj H (u z') = proj H (u z) →
        z' = z := by
      intro hall
      have := hnot ⟨hzD, hzB.1.2.2, hall⟩
      have hzb : dist x z < ε := by rw [dist_comm]; exact hzB.1.1.1
      linarith
    push_neg at hbad
    obtain ⟨z', hz', hzw, hne⟩ := hbad
    have hz'b : z' ∈ ball (0 : ℂ) 1 := by
      by_contra hb
      exact hzB.2 (by have := hsph z' hz' hb; rwa [show w z' = w z from hzw] at this)
    have hz'D : z' ∈ D := ⟨hz'b, hz'.2⟩
    refine ⟨z', ⟨hz'D, ?_⟩, hne, hzw⟩
    intro h0
    exact hzE ⟨hzB, z', ⟨hz'D, h0⟩, hzw⟩
  obtain ⟨z₁, r, hr, g, hballW, hgc, hgV, hg1, hgw⟩ :=
    exists_continuousOn_partner_of_forall_exists w B2 Dreg hB2o ⟨y2, hy2B, hy2γ⟩ hDrego
      (hwcont.mono fun z hz => hz.1.1.2) (hwcont.mono fun z hz => hz.1) hloc E hEc hpart
  -- shrink so that `g` has no fixed point
  have hgne : ∀ᶠ y in 𝓝 z₁, g y - y ≠ 0 :=
    ((hgc.continuousAt (ball_mem_nhds z₁ hr)).sub continuousAt_id).eventually_ne
      (sub_ne_zero.2 hg1)
  obtain ⟨r', hr', hr'p⟩ := Metric.eventually_nhds_iff_ball.1 hgne
  set r2 := min r r' with hr2
  have hr2p : 0 < r2 := lt_min hr hr'
  have hsub2 : ball z₁ r2 ⊆ ball z₁ r := ball_subset_ball (min_le_left _ _)
  have hB2D : ∀ y ∈ ball z₁ r2, y ∈ D := fun y hy => (hballW (hsub2 hy)).1.1.2
  have hgD : ∀ y ∈ ball z₁ r2, g y ∈ D := fun y hy => (hgV (hsub2 hy)).1
  have hgfix : ∀ y ∈ ball z₁ r2, g y ≠ y := fun y hy =>
    sub_ne_zero.1 (hr'p y (ball_subset_ball (min_le_right _ _) hy))
  set c : ℂ → ℝ := fun y => aCoord H (u (g y)) - aCoord H (u y) with hc
  have hcc : ContinuousOn c (ball z₁ r2) := by
    have h1 := hac.comp (hgc.mono hsub2) (fun y hy => hgD y hy)
    have h2 := hac.mono (fun y hy => hB2D y hy)
    exact h1.sub h2
  have hrel : ∀ y ∈ ball z₁ r2, u (g y) = shiftA (c y) u y := fun y hy =>
    t114_eq_shiftA_of_proj_eq H hH u (g y) y (hu0 _ (hgD y hy)) (hu0 y (hB2D y hy))
      (hgw y (hsub2 hy))
  obtain ⟨zs, hzs, s, hs, hsk⟩ := exists_tendsto_eq_of_continuousOn_ball c z₁ r2 hr2p hcc
  have hτ0 : c zs ≠ 0 := by
    intro h0
    have h1 := hrel zs hzs
    rw [h0] at h1
    have h2 : u (g zs) = u zs := by
      have : u (g zs) = Real.exp (2 * 0) • u zs := h1
      rw [this, mul_zero, Real.exp_zero, one_smul]
    exact hgfix zs hzs (hemb.1 (hDsub (hgD zs hzs)) (hDsub (hB2D zs hzs)) h2)
  have hgcz : ContinuousAt g zs := hgc.continuousAt (isOpen_ball.mem_nhds (hsub2 hzs))
  obtain ⟨ε', hε', φ, hφd, hφ0, hφd0, hφm, hφeq⟩ :=
    exists_holomorphic_eqOn_of_accPt_intersection H hH J hJ D D hDo hDo (shiftA (c zs) u) u
      (t114_isFEC_shiftA H hH J hJ D hDo u hfec (c zs)) hfec
      (t114_fderiv_shiftA_inj D hDo u hfec.1 hinj (c zs)) hinj zs (g zs) (hB2D zs hzs)
      (hgD zs hzs) s (fun k => g (s k)) hs (hgcz.tendsto.comp hs)
      (fun k h => (hsk k).2.1 (congrArg Prod.fst h))
      (fun k => by
        have h1 := hrel (s k) (hsk k).1
        rw [(hsk k).2.2] at h1
        exact h1.symm)
  obtain ⟨δ0, hδ0, hδ0D⟩ := Metric.isOpen_iff.1 hDo zs (hB2D zs hzs)
  set δ := min ε' δ0 with hδ
  have hδp : 0 < δ := lt_min hε' hδ0
  have hδε : ball zs δ ⊆ ball zs ε' := ball_subset_ball (min_le_left _ _)
  have hδD : ball zs δ ⊆ D := (ball_subset_ball (min_le_right _ _)).trans hδ0D
  rcases lt_or_gt_of_ne hτ0 with hneg | hposτ
  · have hall := forall_exists_eq_shiftA_of_isOpen_puncturedDisk H hH J hJ e ρ he z₀ Γ u hu hemb
      hend (c zs) hneg (ball zs δ) isOpen_ball ⟨zs, mem_ball_self hδp⟩ hδD
      (fun z hz => ⟨φ z, hφm (hδε hz), (hφeq (hδε hz)).symm⟩)
    exact false_of_forall_exists_eq_shiftA_puncturedDisk H hH J hJ e ρ he z₀ Γ u hu hemb hpos hend
      (c zs) hneg hall
  · have hstrict : HasStrictDerivAt φ (deriv φ zs) zs :=
      (hφd.analyticAt (ball_mem_nhds zs hε')).hasStrictDerivAt
    have hmap := hstrict.map_nhds_eq hφd0
    have himg : φ '' ball zs δ ∈ 𝓝 (φ zs) := by
      rw [← hmap]; exact Filter.image_mem_map (ball_mem_nhds zs hδp)
    have hneg : -(c zs) < 0 := neg_neg_of_pos hposτ
    have hall := forall_exists_eq_shiftA_of_isOpen_puncturedDisk H hH J hJ e ρ he z₀ Γ u hu hemb
      hend (-(c zs)) hneg (interior (φ '' ball zs δ)) isOpen_interior
      ⟨φ zs, mem_interior_iff_mem_nhds.2 himg⟩
      (fun z hz => by
        obtain ⟨y, hy, rfl⟩ := interior_subset hz
        exact hφm (hδε hy))
      (fun z hz => by
        obtain ⟨y, hy, rfl⟩ := interior_subset hz
        refine ⟨y, hδD hy, ?_⟩
        have h1 : Real.exp (2 * c zs) • u y = u (φ y) := hφeq (hδε hy)
        show u y = Real.exp (2 * -(c zs)) • u (φ y)
        rw [← h1, smul_smul, ← Real.exp_add, show 2 * -(c zs) + 2 * c zs = 0 by ring,
          Real.exp_zero, one_smul])
    exact false_of_forall_exists_eq_shiftA_puncturedDisk H hH J hJ e ρ he z₀ Γ u hu hemb hpos hend
      (-(c zs)) hneg hall

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (e : ℂ → V 1) (ρ : ℝ)
    (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (Γ : Finset ℂ) (u : ℂ → V 1)
    (hu : IsDiskCurve H J e z₀ (ball 0 ρ) Γ u) (hemb : IsEmbeddedOnDisk Γ u)
    (hpos : 0 < dlambdaEnergy H (ball 0 1 \ Γ) u)
    (hend : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.IsNondegenerate ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) :
    ball (0 : ℂ) 1 \ (Γ : Set ℂ) ⊆
      closure {z | z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ) ∧ dlambdaDensity H u z ≠ 0 ∧
        ∀ z' ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), proj H (u z') = proj H (u z) → z' = z} :=
  dense_injective_proj_puncturedDisk_aux H hH J hJ e ρ he z₀ Γ u hu hemb hpos hend
