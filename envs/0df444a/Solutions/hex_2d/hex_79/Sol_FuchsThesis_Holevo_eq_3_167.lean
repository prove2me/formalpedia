-- Prove2me | solution 1 for FuchsThesis.Holevo.eq_3_167
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T19:47:00.391616+00:00
-- url     : https://prove2.me/submissions/f660ae03-9bd4-4443-8bca-85926104094e

import Theorems.hex_64.hex_2d.Thm_FuchsThesis_Holevo_eq_3_181
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Definitions.hex_e4.hex_43.Def_FuchsThesis_Holevo_lyapInv
import Definitions.hex_8d.hex_bc.Def_FuchsThesis_Holevo_mixState
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Matrix.Order
import Definitions.hex_65.hex_e1.Def_FuchsThesis_Holevo_holevoS
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Theorems.hex_ac.hex_d1.Thm_FuchsThesis_Holevo_eq_3_155
import Theorems.hex_fa.hex_61.Thm_FuchsThesis_Holevo_eq_3_156
import Theorems.hex_f3.hex_ad.Thm_FuchsThesis_Holevo_eq_3_160
import Theorems.hex_25.hex_ca.Thm_FuchsThesis_Holevo_eq_3_183
import Theorems.hex_04.hex_f7.Thm_FuchsThesis_Holevo_eq_3_188
import Definitions.hex_22.hex_ec.Def_FuchsThesis_Holevo_IsIntermediateL
import Definitions.hex_58.hex_83.Def_FuchsThesis_Holevo_accessibleInfo

section
open Matrix FuchsThesis.Holevo
open scoped ComplexOrder MatrixOrder

private noncomputable def fisherValue {d : Type} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) (t : ℝ) : ℝ :=
  ((B - A) * lyapInv (mixState A B t) (B - A)).trace.re

private noncomputable def fisherObjective {d : Type} [Fintype d]
    (A B X : Matrix d d ℂ) (t : ℝ) : ℝ :=
  2 * ((B - A) * X).trace.re - (mixState A B t * (X * X)).trace.re

private theorem trace_quad_nonneg {d : Type} [Fintype d] [DecidableEq d]
    (R X : Matrix d d ℂ) (hR : R.PosSemidef) (hX : X.IsHermitian) :
    0 ≤ (R * (X * X)).trace.re := by
  have hh := hR.conjTranspose_mul_mul_same X
  rw [hX.eq] at hh
  rw [← Matrix.mul_assoc, trace_mul_cycle R X X]
  exact (Complex.nonneg_iff.mp hh.trace_nonneg).1

private theorem fisher_variational {d : Type} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) (hA : WildeQIT.IsDensityOperator A) (hB : WildeQIT.IsDensityOperator B)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ X : Matrix d d ℂ, X.IsHermitian → fisherObjective A B X t ≤ fisherValue A B t) ∧
    ∃ X : Matrix d d ℂ, X.IsHermitian ∧ fisherObjective A B X t = fisherValue A B t := by
  classical
  let R := mixState A B t
  let D := B - A
  let Y := lyapInv R D
  obtain ⟨_, hY, hsolve⟩ := eq_3_181 A B hA hB t ht
  change Y.IsHermitian at hY
  change (1 / 2 : ℂ) • (R * Y + Y * R) = D at hsolve
  have hR : R.PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    exact add_nonneg (smul_nonneg (sub_nonneg.mpr ht.2.le) hA.1.nonneg)
      (smul_nonneg ht.1.le hB.1.nonneg)
  have polar (X : Matrix d d ℂ) :
      2 * (D * X).trace.re = (R * (Y * X)).trace.re + (R * (X * Y)).trace.re := by
    rw [← hsolve, Matrix.smul_mul, add_mul, trace_smul, trace_add,
      ← trace_mul_cycle R X Y, Matrix.mul_assoc, Matrix.mul_assoc]
    norm_num [smul_eq_mul, Complex.mul_re, Complex.add_re]
    <;> ring
  have attained : (D * Y).trace.re = (R * (Y * Y)).trace.re := by
    linarith only [polar Y]
  constructor
  · intro X hX
    have hgap := trace_quad_nonneg R (Y - X) hR (hY.sub hX)
    simp only [sub_mul, mul_sub, trace_sub, Complex.sub_re] at hgap
    change 2 * (D * X).trace.re - (R * (X * X)).trace.re ≤ (D * Y).trace.re
    linarith only [polar X, attained, hgap]
  · refine ⟨Y, hY, ?_⟩
    change 2 * (D * Y).trace.re - (R * (Y * Y)).trace.re = (D * Y).trace.re
    linarith only [attained]

private theorem fisherValue_continuousOn {d : Type} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) (hA : WildeQIT.IsDensityOperator A) (hB : WildeQIT.IsDensityOperator B) :
    ContinuousOn (fisherValue A B) (Set.Ioo (0 : ℝ) 1) := by
  apply ConvexOn.continuousOn isOpen_Ioo
  refine ⟨convex_Ioo _ _, ?_⟩
  intro s hs t ht a b ha hb hab
  have hst := (convex_Ioo (0 : ℝ) 1 (𝕜 := ℝ)) hs ht ha hb hab
  obtain ⟨X, hX, hx⟩ := (fisher_variational A B hA hB _ hst).2
  rw [← hx]
  have hboundS := (fisher_variational A B hA hB s hs).1 X hX
  have hboundT := (fisher_variational A B hA hB t ht).1 X hX
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  calc
    _ = a * fisherObjective A B X s + b * fisherObjective A B X t := by
      simp only [fisherObjective, mixState, add_mul, Matrix.smul_mul, trace_add, trace_smul,
        Complex.add_re, Complex.smul_re, smul_eq_mul]
      linear_combination - (2 * (((B - A) * X).trace.re) - (A * (X * X)).trace.re) * hab
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hboundS ha)
      (mul_le_mul_of_nonneg_left hboundT hb)
end

section
open Matrix FuchsThesis.Holevo
open scoped ComplexOrder MatrixOrder

private theorem fisher_shift_square {d : Type} [Fintype d] [DecidableEq d]
    (R X : Matrix d d ℂ) (hR : WildeQIT.IsDensityOperator R) (hX : X.IsHermitian)
    (a b : ℝ) :
    0 ≤ a ^ 2 * (R * (X * X)).trace.re +
      2 * a * b * (R * X).trace.re + b ^ 2 := by
  have hId : (1 : Matrix d d ℂ).IsHermitian := Matrix.isHermitian_one
  have hZ := (hX.smul (IsSelfAdjoint.all a)).add (hId.smul (IsSelfAdjoint.all b))
  have h := trace_quad_nonneg R (a • X + b • 1) hR.1 hZ
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul, hR.2,
    Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.one_re] at h
  linarith only [h]

private theorem fisher_abs_bound {d : Type} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) (hA : WildeQIT.IsDensityOperator A)
    (hB : WildeQIT.IsDensityOperator B) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    |-(fisherValue A B t)| ≤ 1 / (t * (1-t)) := by
  obtain ⟨hub, X, hX, hmax⟩ := fisher_variational A B hA hB t ht
  have hnonneg := hub 0 Matrix.isHermitian_zero
  simp [fisherObjective] at hnonneg
  rw [abs_neg, abs_of_nonneg hnonneg, ← hmax]
  have hprod := mul_pos ht.1 (sub_pos.mpr ht.2)
  apply (le_div_iff₀ hprod).mpr
  have ha := mul_nonneg ht.1.le (fisher_shift_square A X hA hX (1-t) 1)
  have hb := mul_nonneg (sub_nonneg.mpr ht.2.le) (fisher_shift_square B X hB hX t (-1))
  simp only [fisherObjective, mixState, Matrix.add_mul, Matrix.smul_mul,
    Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul]
  linarith only [ha, hb]
end

section
open Set Filter MeasureTheory intervalIntegral
open scoped Topology Interval

/-- The Dirichlet solution of L''=q exists even for inverse-linear endpoint poles. -/
private theorem fuchs_dirichlet_primitive (q : ℝ → ℝ)
    (hq : ContinuousOn q (Ioo (0 : ℝ) 1))
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, |q t| ≤ 1 / (t * (1 - t))) :
    ∃ L : ℝ → ℝ, ContinuousOn L (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ L t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv L) (q t) t) ∧ L 0 = 0 ∧ L 1 = 0 := by
  let k := fun t : ℝ => 1 / (t * (1 - t))
  let H := fun t : ℝ => Real.log t - Real.log (1 - t)
  let G := fun t : ℝ => ∫ u in (1/2 : ℝ)..t, q u
  have hhalf : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hseg {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
      [[(1/2 : ℝ),x]] ⊆ Ioo (0 : ℝ) 1 := ordConnected_Ioo.uIcc_subset hhalf hx
  have hk : ContinuousOn k (Ioo (0 : ℝ) 1) := by
    apply continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
    intro x hx
    exact mul_ne_zero hx.1.ne' (sub_pos.mpr hx.2).ne'
  have hH (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt H (k x) x := by
    have h := (Real.hasDerivAt_log hx.1.ne').sub
      (((hasDerivAt_id x).const_sub 1).log (sub_pos.mpr hx.2).ne')
    convert! h using 1
    simp [k]
    field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
    ring
  have hG (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt G (q x) x :=
    intervalIntegral.integral_hasDerivAt_right ((hq.mono (hseg hx)).intervalIntegrable)
      (hq.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hq.continuousAt (isOpen_Ioo.mem_nhds hx))
  have hGc : ContinuousOn G (Ioo (0 : ℝ) 1) :=
    fun x hx => (hG x hx).continuousAt.continuousWithinAt
  have hHG (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : ‖G x‖ ≤ ‖H x‖ := by
    have hki := (hk.mono (hseg hx)).intervalIntegrable (μ := volume)
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hH u (hseg hx hu)) hki
    have hHalfZero : H (1/2) = 0 := by dsimp [H]; norm_num
    rw [hHalfZero, sub_zero] at hval
    change ‖∫ u in (1/2 : ℝ)..x, q u‖ ≤ ‖H x‖
    rw [Real.norm_eq_abs (H x), ← hval]
    apply intervalIntegral.norm_integral_le_abs_of_norm_le _ hki
    filter_upwards [ae_restrict_mem (measurableSet_uIoc)] with u hu
    exact (hb u (hseg hx (uIoc_subset_uIcc hu)))
  have hlog : IntervalIntegrable Real.log volume (0 : ℝ) 1 := intervalIntegrable_log'
  have hlog' : IntervalIntegrable (fun x : ℝ => Real.log (1-x)) volume 0 1 := by
    simpa using hlog.symm.comp_sub_left 1
  have hHi : IntervalIntegrable H volume (0 : ℝ) 1 := hlog.sub hlog'
  have hGi : IntervalIntegrable G volume (0 : ℝ) 1 := by
    apply hHi.mono_fun
    · rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hGc.aestronglyMeasurable measurableSet_Ioo
    · rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with x hx
      exact hHG x hx
  let F := fun t : ℝ => ∫ u in (0 : ℝ)..t, G u
  have hFc : ContinuousOn F (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using
      (continuousOn_primitive_interval' hGi (a := 0) left_mem_uIcc)
  have hF (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (G x) x := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact hGi.mono_set (uIcc_subset_uIcc_left <| by simpa [uIcc_of_le zero_le_one] using
        (show x ∈ Icc 0 1 from ⟨hx.1.le, hx.2.le⟩))
    · exact hGc.stronglyMeasurableAtFilter isOpen_Ioo x hx
    · exact (hG x hx).continuousAt
  let L := fun t : ℝ => F t - t * F 1
  have hL (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt L (G x - F 1) x := by
    simpa [L, Pi.sub_def] using (hF x hx).sub ((hasDerivAt_id x).mul_const (F 1))
  refine ⟨L, hFc.sub (continuousOn_id.mul continuousOn_const), fun t ht => (hL t ht).differentiableAt,
    ?_, ?_, ?_⟩
  · intro t ht
    apply ((hG t ht).sub_const (F 1)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (hL s hs).deriv
  · simp [L, F]
  · simp [L]
end

section
open Matrix Unitary FuchsThesis.Holevo
open scoped Matrix.Norms.L2Operator ComplexOrder

private theorem holevoS_continuousOn {d : Type} [Fintype d] [DecidableEq d]
    (ρ0 ρ1 : Matrix d d ℂ) (h0 : WildeQIT.IsDensityOperator ρ0)
    (h1 : WildeQIT.IsDensityOperator ρ1) :
    ContinuousOn (holevoS ρ0 ρ1) (Set.Icc 0 1) := by
  classical
  have hm (t : ℝ) : (mixState ρ0 ρ1 t).IsHermitian :=
    (h0.1.isHermitian.smul (IsSelfAdjoint.all (1 - t))).add
      (h1.1.isHermitian.smul (IsSelfAdjoint.all t))
  have hmix : Continuous (mixState ρ0 ρ1) := by unfold mixState; fun_prop
  have hc : Continuous (fun t => cfc Real.negMulLog (mixState ρ0 ρ1 t)) :=
    Continuous.cfc_of_mem_nhdsSet Real.negMulLog (s := Set.univ) (by simp) hmix
      (fun t => (hm t).isSelfAdjoint) Real.continuous_negMulLog.continuousOn
  have ht (A : Matrix d d ℂ) (hA : A.IsHermitian) :
      vnEntropy A = (cfc Real.negMulLog A).trace.re := by
    rw [hA.cfc_eq, Matrix.IsHermitian.cfc, conjStarAlgAut_apply, trace_mul_cycle,
      coe_star_mul_self, one_mul, trace_diagonal]
    simp [vnEntropy, eigval, hA, Complex.re_sum, Function.comp_def]
  have hv : Continuous (fun t => vnEntropy (mixState ρ0 ρ1 t)) := by
    simp_rw [ht _ (hm _)]
    apply Complex.continuous_re.comp
    unfold Matrix.trace
    fun_prop
  unfold holevoS
  exact ((hv.sub ((continuous_const.sub continuous_id).mul continuous_const)).sub
    (continuous_id.mul continuous_const)).continuousOn
end

section
open Matrix FuchsThesis.Holevo FuchsVdGraaf
open scoped ComplexOrder MatrixOrder

private theorem compare_by_curvature {f g : ℝ → ℝ}
    (cf : ContinuousOn f (Set.Icc 0 1)) (cg : ContinuousOn g (Set.Icc 0 1))
    (df : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ f t)
    (dg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ g t)
    (df' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv f) t)
    (dg' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv g) t)
    (hcurv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv g) t ≤ deriv (deriv f) t)
    (h0 : f 0 ≤ g 0) (h1 : f 1 ≤ g 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    f t ≤ g t := by
  have hc : ConvexOn ℝ (Set.Icc 0 1) (fun x => f x - g x) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (cf.sub cg)
      (f' := fun x => deriv f x - deriv g x)
      (f'' := fun x => deriv (deriv f) x - deriv (deriv g) x)
    · intro x hx
      rw [interior_Icc] at hx
      exact ((df x hx).hasDerivAt.sub (dg x hx).hasDerivAt).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact ((df' x hx).hasDerivAt.sub (dg' x hx).hasDerivAt).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact sub_nonneg.mpr (hcurv x hx)
  have hh := hc.le_max_of_mem_Icc (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) ht
  exact sub_nonpos.mp (hh.trans (max_le (sub_nonpos.mpr h0) (sub_nonpos.mpr h1)))

private theorem continuous_mutualInfo {d : Type} [Fintype d] {m : ℕ} (ρ0 ρ1 : Matrix d d ℂ)
    (E : Fin m → Matrix d d ℂ) : Continuous (mutualInfo ρ0 ρ1 E) := by
  classical
  unfold mutualInfo shannonNat outcomeDist mixState
  simp only [add_mul, Matrix.smul_mul, trace_add, trace_smul, Complex.add_re,
    Complex.smul_re, smul_eq_mul]
  fun_prop

private theorem holevo_comparison {d : Type} [Fintype d] [DecidableEq d]
    (ρ0 ρ1 : Matrix d d ℂ) (h0 : WildeQIT.IsDensityOperator ρ0)
    (h1 : WildeQIT.IsDensityOperator ρ1)
    (cs : ContinuousOn (holevoS ρ0 ρ1) (Set.Icc 0 1)) :
    ∀ L : ℝ → ℝ, IsIntermediateL ρ0 ρ1 L → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      accessibleInfo ρ0 ρ1 t ≤ L t ∧ L t ≤ holevoS ρ0 ρ1 t := by
  classical
  intro L hL t ht
  obtain ⟨cL, dL, ddL, L0, L1⟩ := hL
  have hddL (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) := (ddL s hs).differentiableAt
  let E1 : Fin 1 → Matrix d d ℂ := fun _ => 1
  have hE1 : IsPOVM E1 := ⟨fun _ => Matrix.PosSemidef.one, by simp [E1]⟩
  constructor
  · apply csSup_le
    · exact ⟨mutualInfo ρ0 ρ1 E1 t, 1, E1, hE1, rfl⟩
    · rintro _ ⟨m, E, hE, rfl⟩
      obtain ⟨f0, f1, _, _⟩ := eq_3_155 ρ0 ρ1 h0 h1 E hE
      have df := eq_3_156 ρ0 ρ1 h0 h1 E hE
      apply compare_by_curvature (continuous_mutualInfo ρ0 ρ1 E).continuousOn cL
        (fun s hs => (df s hs).1) dL (fun s hs => (df s hs).2.differentiableAt) hddL
        _ (by simp [f0, L0]) (by simp [f1, L1]) t ht
      intro s hs
      obtain ⟨hlow, htr, _⟩ := eq_3_183 ρ0 ρ1 h0 h1 E hE s hs
      rw [htr] at hlow
      simpa only [(ddL s hs).deriv] using hlow
  · obtain ⟨_, _, s0, s1⟩ := eq_3_155 ρ0 ρ1 h0 h1 E1 hE1
    have ds := eq_3_160 ρ0 ρ1 h0 h1
    apply compare_by_curvature cL cs dL (fun s hs => (ds s hs).1)
      hddL (fun s hs => (ds s hs).2.differentiableAt)
      _ (by simp [s0, L0]) (by simp [s1, L1]) t ht
    intro s hs
    obtain ⟨_, _, hsum⟩ := eq_3_183 ρ0 ρ1 h0 h1 E1 hE1 s hs
    rw [(ds s hs).2.deriv, (ddL s hs).deriv, hsum, Complex.ofReal_re]
    exact neg_le_neg (eq_3_188 ρ0 ρ1 h0 h1 s hs)
end

open FuchsThesis.Holevo

theorem solution {d : Type} [Fintype d] [DecidableEq d] (ρ0 ρ1 : Matrix d d ℂ)
    (h0 : WildeQIT.IsDensityOperator ρ0) (h1 : WildeQIT.IsDensityOperator ρ1) :
    (∃ L : ℝ → ℝ, IsIntermediateL ρ0 ρ1 L) ∧
      ∀ L : ℝ → ℝ, IsIntermediateL ρ0 ρ1 L → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        accessibleInfo ρ0 ρ1 t ≤ L t ∧ L t ≤ holevoS ρ0 ρ1 t := by
  constructor
  · exact fuchs_dirichlet_primitive (fun t => -(fisherValue ρ0 ρ1 t))
      (fisherValue_continuousOn ρ0 ρ1 h0 h1).neg (fisher_abs_bound ρ0 ρ1 h0 h1)
  · exact holevo_comparison ρ0 ρ1 h0 h1 (holevoS_continuousOn ρ0 ρ1 h0 h1)
