-- Prove2me | solution 1 for GlobalTheory.InterpLimit.tendstoUniformlyOn_iteratedFDeriv_interp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:31:33.35939+00:00
-- url     : https://prove2.me/submissions/aded921c-c48b-448e-939f-6e80e3df2149

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_1f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFderivParametricUniformBoundStatement
import Definitions.hex_e4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffInterpolationUniformLimit
import Theorems.hex_7f.hex_dc.Thm_GlobalTheory_InterpLimit_iteratedFDeriv_frac_mul_le
import Theorems.hex_83.hex_e3.Thm_GlobalTheory_InterpLimit_nonneg_of_powComparable
import Theorems.hex_39.hex_20.Thm_GlobalTheory_HermFrame_IsHermFrame_sub
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_HermFrame_IsPosFrame_sub
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_IsPshC2On_add
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpLimit
namespace GlobalTheory.InterpLimit
theorem _root_.solution {ι n : Type} [Fintype ι] [Fintype n]
    [DecidableEq n] {Cμ κ : ℝ} {χ : ℝ → ℝ} (hχ : IsCutoff χ) (hκ : 2 * Cμ + 2 < κ)
    {U : Set (ι → ℂ)} {H₀ H : (ι → ℂ) → Matrix n n ℂ} {r : (ι → ℂ) → ℝ}
    (h₀ : IsPosFrame U H₀) (h₁ : IsPosFrame U H) (hr : ContDiffOn ℝ ∞ r U)
    (hre : ∀ z ∈ U, Real.exp 1 ≤ r z) (hc : PowComparable U r Cμ H₀ H)
    (K : Set (ι → ℂ)) (hK : IsCompact K) (hKU : K ⊆ U) (k : ℕ) (a b : n) :
    TendstoUniformlyOn
      (fun (R : ℝ) z => iteratedFDeriv ℝ k (fun x => interp H₀ H (cutWeight χ κ R r) x a b) z)
      (iteratedFDeriv ℝ k fun x => H x a b) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact tendstoUniformlyOn_empty
  have hC : 0 ≤ Cμ := nonneg_of_powComparable h₀ hre hc (hKU hz₀) a
  have hκ0 : 0 < κ := by linarith
  have hr1 : ∀ x ∈ U, 1 ≤ r x := fun x hx =>
    le_trans (by have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith) (hre x hx)
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open h₀.isOpen hKU
  obtain ⟨B, hB⟩ := hK.cthickening.exists_bound_of_continuousOn (hr.continuousOn.mono hδU)
  set W := Metric.thickening δ K with hWdef
  have hWo : IsOpen W := Metric.isOpen_thickening
  have hKW : K ⊆ W := Metric.self_subset_thickening hδ K
  have hWU : W ⊆ U := (Metric.thickening_subset_cthickening δ K).trans hδU
  have hrB : ∀ x ∈ W, r x ≤ B := fun x hx =>
    (le_abs_self _).trans (by simpa using hB x (Metric.thickening_subset_cthickening δ K hx))
  set w : (ι → ℂ) → ℝ := fun x => r x ^ κ with hwdef
  set g : (ι → ℂ) → ℂ := fun x => H₀ x a b - H x a b with hgdef
  have hw : ContDiffOn ℝ ∞ w W :=
    (hr.mono hWU).rpow_const_of_ne fun x hx => by linarith [hr1 x (hWU hx)]
  have hw0 : ∀ x ∈ W, 0 ≤ w x := fun x hx => Real.rpow_nonneg (by linarith [hr1 x (hWU hx)]) _
  have hg : ContDiffOn ℝ ∞ g W := ((h₀.smooth a b).sub (h₁.smooth a b)).mono hWU
  obtain ⟨M, hM⟩ := iteratedFDeriv_frac_mul_le hWo hK hKW hw hw0 hg k
  have key : ∀ R : ℝ, 2 ≤ R → B ≤ R ^ 2 → ∀ x ∈ W,
      interp H₀ H (cutWeight χ κ R r) x a b =
        H x a b + ((R ^ (-κ) * w x / (1 + R ^ (-κ) * w x) : ℝ) : ℂ) * g x := by
    intro R hR hRB x hx
    have hrx : 1 ≤ r x := hr1 x (hWU hx)
    have hR0 : 0 < R := by linarith
    have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
    have hχ1 : χ (Real.log (r x) / Real.log R) = 1 := by
      apply hχ.eq_one
      constructor
      · exact div_nonneg (Real.log_nonneg hrx) hlogR.le
      · rw [div_le_iff₀ hlogR]
        have h2 : r x ≤ R ^ 2 := (hrB x hx).trans hRB
        calc Real.log (r x) ≤ Real.log (R ^ 2) := Real.log_le_log (by linarith) h2
          _ = 2 * Real.log R := by rw [Real.log_pow]; norm_num
    have hdiv : (r x / R) ^ κ = R ^ (-κ) * w x := by
      rw [Real.div_rpow (by linarith) hR0.le, Real.rpow_neg hR0.le, hwdef]
      ring
    have hu : 0 ≤ R ^ (-κ) * w x := mul_nonneg (Real.rpow_nonneg hR0.le _) (hw0 x hx)
    simp only [interp, cutWeight]
    rw [hχ1, hdiv]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hgdef]
    generalize R ^ (-κ) * w x = u at hu ⊢
    have e1 : (1 : ℝ) - 1 / (1 + u) = u / (1 + u) := by
      field_simp
      ring
    have e2 : (1 : ℝ) / (1 + u) = 1 - u / (1 + u) := by rw [← e1]; ring
    rw [e1, e2]
    push_cast
    ring
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have hε : Tendsto (fun R : ℝ => R ^ (-κ) * M) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hκ0).mul_const M
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (max B 1),
    hε.eventually (gt_mem_nhds hη)] with R hR2 hRB hRM x hx
  have hRB' : B ≤ R ^ 2 := by
    have h1 : 1 ≤ R := le_trans (le_max_right _ _) hRB
    have h2 : B ≤ R := le_trans (le_max_left _ _) hRB
    nlinarith
  have hxW := hKW hx
  have hR0 : 0 < R := by linarith
  have hat : ∀ y ∈ W, ContDiffAt ℝ k (fun y => H y a b) y := fun y hy =>
    ((h₁.smooth a b).contDiffAt (h₁.isOpen.mem_nhds (hWU hy))).of_le (by exact_mod_cast le_top)
  have hφ : ContDiffOn ℝ ∞
      (fun y => ((R ^ (-κ) * w y / (1 + R ^ (-κ) * w y) : ℝ) : ℂ) * g y) W := by
    refine (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_const.mul hw).div (contDiffOn_const.add (contDiffOn_const.mul hw))
        fun y hy => ?_)).mul hg
    have := mul_nonneg (Real.rpow_nonneg hR0.le (-κ)) (hw0 y hy)
    linarith
  have heq : (fun y => interp H₀ H (cutWeight χ κ R r) y a b) =ᶠ[𝓝 x]
      (fun y => H y a b) + fun y => ((R ^ (-κ) * w y / (1 + R ^ (-κ) * w y) : ℝ) : ℂ) * g y :=
    Filter.eventually_of_mem (hWo.mem_nhds hxW) fun y hy => key R hR2 hRB' y hy
  rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_add_apply (hat x hxW)
    ((hφ.contDiffAt (hWo.mem_nhds hxW)).of_le (by exact_mod_cast le_top)), dist_self_add_right]
  have hε01 : R ^ (-κ) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg hR0.le _, Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)⟩
  exact (hM _ hε01 x hx).trans_lt hRM
end GlobalTheory.InterpLimit
