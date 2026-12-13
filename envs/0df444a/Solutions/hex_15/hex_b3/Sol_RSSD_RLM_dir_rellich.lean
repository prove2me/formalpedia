-- Prove2me | solution 1 for RSSD.RLM.dir_rellich
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T13:15:21.559962+00:00
-- url     : https://prove2.me/submissions/9f773acb-7dfb-4c48-9bf1-ee8c7a8e3563
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_02.hex_c1.Thm_RoughSurfaceScattering_divergence_halfdisc
import Theorems.hex_d4.hex_02.Thm_RoughSurfaceScattering_phi_decay
import Theorems.hex_26.hex_06.Thm_RoughSurfaceScattering_besselJ0_asymptotics
import Theorems.hex_b5.hex_5c.Thm_RoughSurfaceScattering_besselY0_asymptotics
import Theorems.hex_1f.hex_da.Thm_RoughSurfaceScattering_hankel01_outgoing
import Theorems.hex_d2.hex_d7.Thm_RoughSurfaceScattering_phi_sommerfeld
import Theorems.hex_db.hex_e4.Thm_RoughSurfaceScattering_Gimp_kernel_decay_c2
import Theorems.hex_f5.hex_d5.Thm_RoughSurfaceScattering_Gimp_helmholtz_x
import Theorems.hex_5b.hex_8d.Thm_RoughSurfaceScattering_helmholtz_descent_harmonic
import Theorems.hex_a1.hex_11.Thm_RoughSurfaceScattering_harmonic_gradient_estimate_C_R3
import Theorems.hex_98.hex_93.Thm_RoughSurfaceScattering_halfplane_dprc_of_sommerfeld
import Theorems.hex_69.hex_fc.Thm_RoughSurfaceScattering_phi_helmholtz
import Theorems.hex_31.hex_cf.Thm_RoughSurfaceScattering_uprc_rep_every_height
import Theorems.hex_7e.hex_07.Thm_RoughSurfaceScattering_Phi_vertical_difference_decay
import Theorems.hex_50.hex_c4.Thm_RoughSurfaceScattering_helmholtz_unique_continuation
import Theorems.hex_53.hex_e2.Thm_RoughSurfaceScattering_helmholtz_gradient_estimate
import Theorems.hex_ed.hex_14.Thm_RoughSurfaceScattering_dirichlet_slab_bound
import Definitions.hex_6d.hex_71.Def_RSSD_core

namespace RSSD
section

open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace RLM










lemma pt10_eq : pt 1 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [pt]

lemma pt01_eq : pt 0 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [pt]

lemma lap_eq (f : R2 → ℂ) (y : R2) :
    Laplacian.laplacian f y =
      fderiv ℝ (fderiv ℝ f) y (pt 1 0) (pt 1 0) + fderiv ℝ (fderiv ℝ f) y (pt 0 1) (pt 0 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [iteratedFDeriv_two_apply, Fin.sum_univ_two, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, pt10_eq, pt01_eq]


end RLM

namespace RLM

/-- conjugate of a Helmholtz solution -/
lemma conj_contDiffOn {U : Set R2} {v : R2 → ℂ} (hv : ContDiffOn ℝ 2 v U) :
    ContDiffOn ℝ 2 (fun y => (starRingEnd ℂ) (v y)) U :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn hv

lemma conj_helmholtz {U : Set R2} (hU : IsOpen U) {k : ℝ} {v : R2 → ℂ} (hv : ContDiffOn ℝ 2 v U)
    (hH : IsHelmholtzOn U k v) : IsHelmholtzOn U k (fun y => (starRingEnd ℂ) (v y)) := by
  intro y hy
  have hca : ContDiffAt ℝ 2 v y := hv.contDiffAt (hU.mem_nhds hy)
  have e := hca.laplacian_CLM_comp_left (l := (Complex.conjCLE : ℂ →L[ℝ] ℂ))
  have e' : Laplacian.laplacian (fun y => (starRingEnd ℂ) (v y)) y =
      (starRingEnd ℂ) (Laplacian.laplacian v y) := e
  rw [e']
  have := congrArg (starRingEnd ℂ) (hH y hy)
  simpa using this


lemma hasFDerivAt_d {U : Set R2} (hU : IsOpen U) {V : R2 → ℂ} (hV : ContDiffOn ℝ 2 V U)
    {y : R2} (hy : y ∈ U) (a : R2) :
    HasFDerivAt (fun y => fderiv ℝ V y a) ((fderiv ℝ (fderiv ℝ V) y).flip a) y := by
  have ddv : DifferentiableAt ℝ (fderiv ℝ V) y :=
    ((hV.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn (by norm_num) y hy).differentiableAt
      (hU.mem_nhds hy)
  have := ddv.hasFDerivAt.clm_apply (hasFDerivAt_const a y)
  simpa using this

lemma symm2 {U : Set R2} (hU : IsOpen U) {V : R2 → ℂ} (hV : ContDiffOn ℝ 2 V U)
    {y : R2} (hy : y ∈ U) (u a : R2) : D2 V y u a = D2 V y a u := by
  have h := (hV.contDiffAt (hU.mem_nhds hy)).isSymmSndFDerivAt (by simp)
  exact h u a

lemma d_contDiffOn {U : Set R2} (hU : IsOpen U) {V : R2 → ℂ} (hV : ContDiffOn ℝ 2 V U) (a : R2) :
    ContDiffOn ℝ 1 (fun y => fderiv ℝ V y a) U :=
  (hV.fderiv_of_isOpen hU (m := 1) (by norm_num)).clm_apply contDiffOn_const




lemma rellich_div {U : Set R2} (hU : IsOpen U) {k : ℝ} {V W : R2 → ℂ}
    (hV : ContDiffOn ℝ 2 V U) (hW : ContDiffOn ℝ 2 W U)
    (hVH : IsHelmholtzOn U k V) (hWH : IsHelmholtzOn U k W) (y : R2) (hy : y ∈ U) :
    fderiv ℝ (RP V W) y (pt 1 0) + fderiv ℝ (RQ k V W) y (pt 0 1) = 0 := by
  have hn := hU.mem_nhds hy
  have dV : DifferentiableAt ℝ V y := (hV.differentiableOn (by norm_num) y hy).differentiableAt hn
  have dW : DifferentiableAt ℝ W y := (hW.differentiableOn (by norm_num) y hy).differentiableAt hn
  have V1 := hasFDerivAt_d hU hV hy (pt 1 0)
  have V2 := hasFDerivAt_d hU hV hy (pt 0 1)
  have W1 := hasFDerivAt_d hU hW hy (pt 1 0)
  have W2 := hasFDerivAt_d hU hW hy (pt 0 1)
  have hP := (W2.mul V1).add (V2.mul W1)
  have hQ := ((W2.mul V2).sub (W1.mul V1)).add ((dW.hasFDerivAt.mul dV.hasFDerivAt).const_mul ((k:ℂ)^2))
  rw [HasFDerivAt.fderiv (f := RP V W) hP, HasFDerivAt.fderiv (f := RQ k V W) hQ]
  have hv := hVH y hy
  have hw := hWH y hy
  rw [lap_eq] at hv hw
  have sV := symm2 hU hV hy (pt 1 0) (pt 0 1)
  have sW := symm2 hU hW hy (pt 1 0) (pt 0 1)
  simp only [D2] at sV sW
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  linear_combination (fderiv ℝ W y (pt 0 1)) * hv + (fderiv ℝ V y (pt 0 1)) * hw +
    (fderiv ℝ V y (pt 1 0)) * sW + (fderiv ℝ W y (pt 1 0)) * sV

lemma green_div {U : Set R2} (hU : IsOpen U) {k : ℝ} {V W : R2 → ℂ}
    (hV : ContDiffOn ℝ 2 V U) (hW : ContDiffOn ℝ 2 W U)
    (hVH : IsHelmholtzOn U k V) (hWH : IsHelmholtzOn U k W) (y : R2) (hy : y ∈ U) :
    fderiv ℝ (GF V W (pt 1 0)) y (pt 1 0) + fderiv ℝ (GF V W (pt 0 1)) y (pt 0 1) = 0 := by
  have hn := hU.mem_nhds hy
  have dV : DifferentiableAt ℝ V y := (hV.differentiableOn (by norm_num) y hy).differentiableAt hn
  have dW : DifferentiableAt ℝ W y := (hW.differentiableOn (by norm_num) y hy).differentiableAt hn
  have h1 := (dV.hasFDerivAt.mul (hasFDerivAt_d hU hW hy (pt 1 0))).sub
    (dW.hasFDerivAt.mul (hasFDerivAt_d hU hV hy (pt 1 0)))
  have h2 := (dV.hasFDerivAt.mul (hasFDerivAt_d hU hW hy (pt 0 1))).sub
    (dW.hasFDerivAt.mul (hasFDerivAt_d hU hV hy (pt 0 1)))
  rw [HasFDerivAt.fderiv (f := GF V W (pt 1 0)) h1, HasFDerivAt.fderiv (f := GF V W (pt 0 1)) h2]
  have hv := hVH y hy
  have hw := hWH y hy
  rw [lap_eq] at hv hw
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  linear_combination (V y) * hw - (W y) * hv

lemma RP_cd {U : Set R2} (hU : IsOpen U) {V W : R2 → ℂ}
    (hV : ContDiffOn ℝ 2 V U) (hW : ContDiffOn ℝ 2 W U) : ContDiffOn ℝ 1 (RP V W) U :=
  ((d_contDiffOn hU hW _).mul (d_contDiffOn hU hV _)).add ((d_contDiffOn hU hV _).mul (d_contDiffOn hU hW _))

lemma RQ_cd {U : Set R2} (hU : IsOpen U) (k : ℝ) {V W : R2 → ℂ}
    (hV : ContDiffOn ℝ 2 V U) (hW : ContDiffOn ℝ 2 W U) : ContDiffOn ℝ 1 (RQ k V W) U :=
  (((d_contDiffOn hU hW _).mul (d_contDiffOn hU hV _)).sub ((d_contDiffOn hU hW _).mul
    (d_contDiffOn hU hV _))).add (contDiffOn_const.mul ((hW.of_le (by norm_num)).mul (hV.of_le (by norm_num))))

lemma GF_cd {U : Set R2} (hU : IsOpen U) {V W : R2 → ℂ}
    (hV : ContDiffOn ℝ 2 V U) (hW : ContDiffOn ℝ 2 W U) (u : R2) : ContDiffOn ℝ 1 (GF V W u) U :=
  ((hV.of_le (by norm_num)).mul (d_contDiffOn hU hW _)).sub ((hW.of_le (by norm_num)).mul (d_contDiffOn hU hV _))

end RLM

end

section

open ComplexConjugate

namespace RLM





open MeasureTheory Filter Topology
open RoughSurfaceScattering










lemma fderiv_conj {v : R2 → ℂ} {y : R2} (hd : DifferentiableAt ℝ v y) (u : R2) :
    fderiv ℝ (fun y => conj (v y)) y u = conj (fderiv ℝ v y u) := by
  have := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp y hd.hasFDerivAt).fderiv
  have e : (fun y => conj (v y)) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ v := rfl
  rw [e, this]; rfl



variable {k : ℝ} {H : ℝ} {U : Set R2} {v : R2 → ℂ} {C : ℝ}





end RLM

end






section

open MeasureTheory Filter Topology
open RoughSurfaceScattering

attribute [local instance] instNACG_CLM2R

attribute [local instance] instBS2R

namespace RLM












lemma line_cont' (h : ℝ) : Continuous fun t : ℝ => (pt t h : R2) := by
  have : (fun t : ℝ => (pt t h : R2)) = fun t => t • pt 1 0 + h • pt 0 1 := by
    funext t; ext i; fin_cases i <;> simp [pt]
  rw [this]; fun_prop











end RLM

end

section

open MeasureTheory Filter Topology
open RoughSurfaceScattering ComplexConjugate

attribute [local instance] instNACG_CLM2R5

namespace RLM






lemma norm_pt_le (a b : ℝ) : ‖(pt a b : R2)‖ ≤ |a| + |b| := by
  have : (pt a b : R2) = a • pt 1 0 + b • pt 0 1 := by ext i; fin_cases i <;> simp [pt]
  rw [this]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h1 : ‖(pt 1 0 : R2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [pt, Fin.sum_univ_two]
  have h2 : ‖(pt 0 1 : R2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [pt, Fin.sum_univ_two]
  rw [h1, h2]; simp













lemma unit_e (a b : ℝ) (ha : |a| + |b| ≤ 1) : ‖(pt a b : R2)‖ ≤ 1 := (norm_pt_le a b).trans ha


end RLM

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM

/-- Divergence theorem on a rectangle `[a,b] × [0,1]` using only the two partial derivatives. -/
lemma rect_div (a b : ℝ) (hab : a ≤ b) (Gs Gt ds dt : ℝ → ℝ → ℂ)
    (h1 : ∀ s ∈ Icc a b, ∀ τ ∈ Icc (0:ℝ) 1, HasDerivAt (fun s => Gs s τ) (ds s τ) s)
    (h2 : ∀ s ∈ Icc a b, ∀ τ ∈ Icc (0:ℝ) 1, HasDerivAt (fun τ => Gt s τ) (dt s τ) τ)
    (c1 : ContinuousOn (Function.uncurry ds) (Icc a b ×ˢ Icc 0 1))
    (c2 : ContinuousOn (Function.uncurry dt) (Icc a b ×ˢ Icc 0 1))
    (h0 : ∀ s ∈ Icc a b, ∀ τ ∈ Icc (0:ℝ) 1, ds s τ + dt s τ = 0) :
    (∫ τ in (0:ℝ)..1, (Gs b τ - Gs a τ)) + ∫ s in a..b, (Gt s 1 - Gt s 0) = 0 := by
  have u01 : uIcc (0:ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have uab : uIcc a b = Icc a b := uIcc_of_le hab
  have cs : ∀ τ ∈ Icc (0:ℝ) 1, ContinuousOn (fun s => ds s τ) (Icc a b) := fun τ hτ =>
    c1.comp ((continuous_id.prodMk continuous_const).continuousOn) (fun s hs => ⟨hs, hτ⟩)
  have ct : ∀ s ∈ Icc a b, ContinuousOn (fun τ => dt s τ) (Icc 0 1) := fun s hs =>
    c2.comp ((continuous_const.prodMk continuous_id).continuousOn) (fun τ hτ => ⟨hs, hτ⟩)
  have e1 : ∀ τ ∈ uIcc (0:ℝ) 1, Gs b τ - Gs a τ = ∫ s in a..b, ds s τ := by
    intro τ hτ; rw [u01] at hτ
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => h1 s (uab ▸ hs) τ hτ)
      ((cs τ hτ).intervalIntegrable_of_Icc hab)).symm
  have e2 : ∀ s ∈ uIcc a b, Gt s 1 - Gt s 0 = -∫ τ in (0:ℝ)..1, ds s τ := by
    intro s hs; rw [uab] at hs
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ => h2 s hs τ (u01 ▸ hτ))
      ((ct s hs).intervalIntegrable_of_Icc zero_le_one), ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun τ hτ => ?_)
    have := h0 s hs τ (u01 ▸ hτ); linear_combination this
  rw [intervalIntegral.integral_congr e1, intervalIntegral.integral_congr e2,
    intervalIntegral.integral_neg, MeasureTheory.intervalIntegral_intervalIntegral_swap]
  · ring
  · have c1' : ContinuousOn (Function.uncurry fun τ s => ds s τ) (Icc 0 1 ×ˢ Icc a b) :=
      c1.comp continuous_swap.continuousOn (fun p hp => ⟨hp.2, hp.1⟩)
    refine (c1'.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
    rw [uIoc_of_le hab, uIoc_of_le zero_le_one]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

lemma pt_dec (x y : ℝ) : (pt x y : R2) = x • pt 1 0 + y • pt 0 1 := by
  ext i; fin_cases i <;> simp [pt]

lemma clm_pt (L : R2 →L[ℝ] ℂ) (x y : ℝ) :
    L (pt x y) = (x : ℂ) * L (pt 1 0) + (y : ℂ) * L (pt 0 1) := by
  rw [pt_dec, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

lemma hasDerivAt_pt (x y : ℝ → ℝ) (x' y' t : ℝ) (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun t => (pt (x t) (y t) : R2)) (pt x' y') t := by
  have e : (fun t => (pt (x t) (y t) : R2)) = fun t => x t • pt 1 0 + y t • pt 0 1 := by
    funext t; exact pt_dec _ _
  rw [e, pt_dec x' y']; exact (hx.smul_const (pt 1 0 : R2)).add (hy.smul_const (pt 0 1 : R2))

lemma tau_sub (F : ℝ → ℂ) (c d : ℝ) :
    ∫ τ in (0:ℝ)..1, ((c : ℝ) : ℂ) * F (d + c * τ) = ∫ y in d..d + c, F y := by
  have := intervalIntegral.smul_integral_comp_add_mul (f := F) (a := (0:ℝ)) (b := 1) c d
  rw [mul_zero, add_zero, mul_one] at this
  rw [← this, intervalIntegral.integral_const_mul, Complex.real_smul]

/-- Divergence theorem (zero flux) for a divergence-free C¹ field on the region between the
graph of a C¹ function `g` and the line `x₂ = H`, over `a ≤ x₁ ≤ b`. -/
theorem graph_div (g g' : ℝ → ℝ) (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : Continuous g')
    (a b H : ℝ) (hab : a ≤ b) (hgH : ∀ s ∈ Icc a b, g s ≤ H) (U : Set R2) (hU : IsOpen U)
    (hK : ∀ s ∈ Icc a b, ∀ y, g s ≤ y → y ≤ H → (pt s y : R2) ∈ U)
    (P Q : R2 → ℂ) (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
    (hdiv : ∀ x ∈ U, fderiv ℝ P x (pt 1 0) + fderiv ℝ Q x (pt 0 1) = 0) :
    (∫ y in g b..H, P (pt b y)) - (∫ y in g a..H, P (pt a y)) + (∫ s in a..b, Q (pt s H)) -
      ∫ s in a..b, (Q (pt s (g s)) - (g' s : ℂ) * P (pt s (g s))) = 0 := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s => (hg s).continuousAt
  set T : ℝ → ℝ → R2 := fun s τ => pt s (g s + (H - g s) * τ) with hT
  set R := Icc a b ×ˢ Icc (0:ℝ) 1
  have TU : ∀ s ∈ Icc a b, ∀ τ ∈ Icc (0:ℝ) 1, T s τ ∈ U := by
    intro s hs τ hτ
    have h0 : 0 ≤ H - g s := by linarith [hgH s hs]
    exact hK s hs _ (by nlinarith [mul_nonneg h0 hτ.1]) (by nlinarith [mul_nonneg h0 (sub_nonneg.2 hτ.2)])
  have TUR : MapsTo (fun p : ℝ × ℝ => T p.1 p.2) R U := fun p hp => TU p.1 hp.1 p.2 hp.2
  have Tc : Continuous fun p : ℝ × ℝ => T p.1 p.2 := by
    have e : (fun p : ℝ × ℝ => T p.1 p.2) =
        fun p => p.1 • (pt 1 0 : R2) + (g p.1 + (H - g p.1) * p.2) • (pt 0 1 : R2) :=
      funext fun p => pt_dec _ _
    rw [e]; fun_prop
  have dP : ∀ x ∈ U, HasFDerivAt P (fderiv ℝ P x) x := fun x hx =>
    ((hP.differentiableOn one_ne_zero) x hx).differentiableAt (hU.mem_nhds hx) |>.hasFDerivAt
  have dQ : ∀ x ∈ U, HasFDerivAt Q (fderiv ℝ Q x) x := fun x hx =>
    ((hQ.differentiableOn one_ne_zero) x hx).differentiableAt (hU.mem_nhds hx) |>.hasFDerivAt
  have cP : ContinuousOn (fun p : ℝ × ℝ => P (T p.1 p.2)) R := hP.continuousOn.comp Tc.continuousOn TUR
  have cQ : ContinuousOn (fun p : ℝ × ℝ => Q (T p.1 p.2)) R := hQ.continuousOn.comp Tc.continuousOn TUR
  have cDP : ∀ e : R2, ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ P (T p.1 p.2) e) R := fun e =>
    ((hP.continuousOn_fderiv_of_isOpen hU le_rfl).comp Tc.continuousOn TUR).clm_apply continuousOn_const
  have cDQ : ∀ e : R2, ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ Q (T p.1 p.2) e) R := fun e =>
    ((hQ.continuousOn_fderiv_of_isOpen hU le_rfl).comp Tc.continuousOn TUR).clm_apply continuousOn_const
  have cR : ∀ F : ℝ × ℝ → ℝ, Continuous F → ContinuousOn (fun p => ((F p : ℝ) : ℂ)) R := fun F hF =>
    (Complex.continuous_ofReal.comp hF).continuousOn
  set Gs : ℝ → ℝ → ℂ := fun s τ => ((H - g s : ℝ) : ℂ) * P (T s τ)
  set Gt : ℝ → ℝ → ℂ := fun s τ => Q (T s τ) - ((g' s * (1 - τ) : ℝ) : ℂ) * P (T s τ)
  set ds : ℝ → ℝ → ℂ := fun s τ => ((-g' s : ℝ) : ℂ) * P (T s τ) + ((H - g s : ℝ) : ℂ) *
    (fderiv ℝ P (T s τ) (pt 1 0) + ((g' s * (1 - τ) : ℝ) : ℂ) * fderiv ℝ P (T s τ) (pt 0 1))
  set dt : ℝ → ℝ → ℂ := fun s τ => ((H - g s : ℝ) : ℂ) * fderiv ℝ Q (T s τ) (pt 0 1) -
    ((-g' s : ℝ) : ℂ) * P (T s τ) -
    ((g' s * (1 - τ) : ℝ) : ℂ) * (((H - g s : ℝ) : ℂ) * fderiv ℝ P (T s τ) (pt 0 1))
  have key := rect_div a b hab Gs Gt ds dt ?_ ?_ ?_ ?_ ?_
  · have bI : b ∈ Icc a b := ⟨hab, le_rfl⟩
    have aI : a ∈ Icc a b := ⟨le_rfl, hab⟩
    have iτ : ∀ c ∈ Icc a b, IntervalIntegrable (fun τ => Gs c τ) volume 0 1 := fun c hc =>
      (continuousOn_const.mul (cP.comp ((continuous_const.prodMk continuous_id).continuousOn)
        (fun τ hτ => ⟨hc, hτ⟩))).intervalIntegrable_of_Icc zero_le_one
    have gc : Continuous fun s => (pt s (g s) : R2) := by
      have e : (fun s => (pt s (g s) : R2)) = fun s => s • (pt 1 0 : R2) + g s • (pt 0 1 : R2) :=
        funext fun s => pt_dec _ _
      rw [e]; fun_prop
    have iQ : IntervalIntegrable (fun s => Q (pt s H)) volume a b :=
      (hQ.continuousOn.comp (line_cont' H).continuousOn
        (fun s hs => hK s hs H (hgH s hs) le_rfl)).intervalIntegrable_of_Icc hab
    have gU : MapsTo (fun s => (pt s (g s) : R2)) (Icc a b) U := fun s hs =>
      hK s hs (g s) le_rfl (hgH s hs)
    have iB : IntervalIntegrable (fun s => Q (pt s (g s)) - (g' s : ℂ) * P (pt s (g s))) volume a b :=
      ((hQ.continuousOn.comp gc.continuousOn gU).sub
        ((Complex.continuous_ofReal.comp hg').continuousOn.mul
          (hP.continuousOn.comp gc.continuousOn gU))).intervalIntegrable_of_Icc hab
    have eG1 : ∀ s, Gt s 1 = Q (pt s H) := fun s => by
      simp only [Gt, T]; rw [show g s + (H - g s) * 1 = H by ring]; simp
    have eG0 : ∀ s, Gt s 0 = Q (pt s (g s)) - (g' s : ℂ) * P (pt s (g s)) := fun s => by
      simp only [Gt, T, mul_zero, add_zero, sub_zero, mul_one]
    have A : ∀ c, ∫ τ in (0:ℝ)..1, Gs c τ = ∫ y in g c..H, P (pt c y) := fun c => by
      have := tau_sub (fun y => P (pt c y)) (H - g c) (g c)
      rw [show g c + (H - g c) = H by ring] at this; exact this
    simp_rw [eG1, eG0] at key
    rw [intervalIntegral.integral_sub (iτ b bI) (iτ a aI), intervalIntegral.integral_sub iQ iB,
      A, A] at key
    linear_combination key
  · intro s hs τ hτ
    have hTd : HasDerivAt (fun s => T s τ) (pt 1 (g' s * (1 - τ))) s := by
      refine hasDerivAt_pt (fun s => s) (fun s => g s + (H - g s) * τ) 1 _ s (hasDerivAt_id s) ?_
      exact ((hg s).add (((hasDerivAt_const s H).sub (hg s)).mul_const τ)).congr_deriv (by ring)
    have h1 := (dP _ (TU s hs τ hτ)).comp_hasDerivAt s hTd
    have h2 := (((hasDerivAt_const s H).sub (hg s)).ofReal_comp).mul h1
    refine h2.congr_deriv ?_
    simp only [ds, Function.comp_apply, clm_pt _ 1 (g' s * (1 - τ)), Pi.sub_apply]; push_cast; ring
  · intro s hs τ hτ
    have hTd : HasDerivAt (fun τ => T s τ) (pt 0 (H - g s)) τ := by
      refine hasDerivAt_pt (fun _ => s) (fun τ => g s + (H - g s) * τ) 0 _ τ (hasDerivAt_const τ s) ?_
      exact (((hasDerivAt_id τ).const_mul (H - g s)).const_add (g s)).congr_deriv (by ring)
    have h1 := (dQ _ (TU s hs τ hτ)).comp_hasDerivAt τ hTd
    have h2 := (dP _ (TU s hs τ hτ)).comp_hasDerivAt τ hTd
    have h3 := ((((hasDerivAt_const τ (1:ℝ)).sub (hasDerivAt_id τ)).const_mul (g' s)).ofReal_comp).mul h2
    refine (h1.sub h3).congr_deriv ?_
    simp only [dt, Function.comp_apply, clm_pt _ 0 (H - g s), Pi.sub_apply, id]; push_cast; ring
  · exact ((cR (fun p => -g' p.1) (by fun_prop)).mul cP).add
      ((cR (fun p => H - g p.1) (by fun_prop)).mul ((cDP _).add
        ((cR (fun p => g' p.1 * (1 - p.2)) (by fun_prop)).mul (cDP _))))
  · exact (((cR (fun p => H - g p.1) (by fun_prop)).mul (cDQ _)).sub
      ((cR (fun p => -g' p.1) (by fun_prop)).mul cP)).sub
      ((cR (fun p => g' p.1 * (1 - p.2)) (by fun_prop)).mul
        ((cR (fun p => H - g p.1) (by fun_prop)).mul (cDP _)))
  · intro s hs τ hτ
    have := hdiv _ (TU s hs τ hτ)
    simp only [ds, dt]
    linear_combination ((H - g s : ℝ) : ℂ) * this




end RLM

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM

lemma f_le_fsup (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (s : ℝ) : f s ≤ fsup f := by
  obtain ⟨C, hC⟩ := hf.2.2.1
  exact le_ciSup ⟨C, by rintro _ ⟨t, rfl⟩; exact (le_abs_self _).trans (hC t)⟩ s

lemma f_cont (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) : Continuous f := hf.1.continuous

lemma pt0 (s y : ℝ) : (pt s y : R2) 0 = s := by simp [pt]
lemma pt1 (s y : ℝ) : (pt s y : R2) 1 = y := by simp [pt]

lemma open_band (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (h : ℝ) :
    IsOpen {x : R2 | f (x 0) < x 1 ∧ x 1 < h} := by
  have c0 : Continuous fun x : R2 => x 0 := by fun_prop
  have c1 : Continuous fun x : R2 => x 1 := by fun_prop
  exact (isOpen_lt ((f_cont f hf).comp c0) c1).inter (isOpen_lt c1 continuous_const)

lemma band_sub (f : ℝ → ℝ) (h : ℝ) :
    {x : R2 | f (x 0) < x 1 ∧ x 1 < h} ⊆ stripPlus f h := fun x hx =>
  ⟨subset_closure (show x ∈ Dplus f from hx.1), fun hu => by
    simp only [Uplus, mem_setOf_eq] at hu; linarith [hx.2]⟩

lemma mem_int (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (h s y : ℝ) (h1 : f s < y) (h2 : y < h) :
    (pt s y : R2) ∈ interior (stripPlus f h) :=
  interior_maximal (band_sub f h) (open_band f hf h) ⟨by rw [pt0, pt1]; exact h1, by rw [pt1]; exact h2⟩

lemma path_tendsto (f : ℝ → ℝ) (s : ℝ) :
    Tendsto (fun ε : ℝ => (pt s (f s + ε) : R2)) (𝓝[>] 0) (𝓝 (gpt f s)) := by
  have c : Continuous fun ε : ℝ => (pt s (f s + ε) : R2) := by
    have e : (fun ε : ℝ => (pt s (f s + ε) : R2)) = fun ε => s • (pt 1 0 : R2) + (f s + ε) • (pt 0 1 : R2) :=
      funext fun ε => pt_dec _ _
    rw [e]; fun_prop
  have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa [gpt] using this

lemma ev_band (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (h : ℝ) (hh : fsup f < h) (s : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), f s < f s + ε ∧ f s + ε < h := by
  have hs := f_le_fsup f hf s
  have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < h - f s :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  filter_upwards [this, self_mem_nhdsWithin] with ε h1 h2
  exact ⟨by linarith [show (0:ℝ) < ε from h2], by linarith⟩

lemma gpt_strip (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (h : ℝ) (hh : fsup f < h) (s : ℝ) :
    gpt f s ∈ stripPlus f h := by
  refine ⟨mem_closure_of_tendsto (path_tendsto f s) ?_, fun hu => ?_⟩
  · filter_upwards [ev_band f hf h hh s] with ε hε
    show f ((pt s (f s + ε) : R2) 0) < (pt s (f s + ε) : R2) 1
    rw [pt0, pt1]; exact hε.1
  · simp only [Uplus, mem_setOf_eq, gpt, pt1] at hu; linarith [f_le_fsup f hf s]

lemma lim_bdry {E : Type*} [TopologicalSpace E] (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (h : ℝ)
    (hh : fsup f < h) (F : R2 → E) (hF : ContinuousOn F (stripPlus f h)) (s : ℝ) :
    Tendsto (fun ε : ℝ => F (pt s (f s + ε))) (𝓝[>] 0) (𝓝 (F (gpt f s))) := by
  refine (hF _ (gpt_strip f hf h hh s)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨path_tendsto f s, ?_⟩)
  filter_upwards [ev_band f hf h hh s] with ε hε
  exact band_sub f h ⟨by rw [pt0, pt1]; exact hε.1, by rw [pt1]; exact hε.2⟩


lemma ev_unif (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (h : ℝ) (hh : fsup f < h) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s, f s < f s + ε ∧ f s + ε < h := by
  have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < h - fsup f :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  filter_upwards [this, self_mem_nhdsWithin] with ε h1 h2 s
  have := f_le_fsup f hf s
  exact ⟨by linarith [show (0:ℝ) < ε from h2], by linarith⟩

lemma path_cont (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (ε : ℝ) :
    Continuous fun s : ℝ => (pt s (f s + ε) : R2) := by
  have := f_cont f hf
  have e : (fun s : ℝ => (pt s (f s + ε) : R2)) = fun s => s • (pt 1 0 : R2) + (f s + ε) • (pt 0 1 : R2) :=
    funext fun s => pt_dec _ _
  rw [e]; fun_prop

lemma gpt_cont (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) : Continuous (gpt f) := by
  have := path_cont f hf 0; simp only [add_zero] at this; exact this

lemma bdry_dct (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (h : ℝ) (hh : fsup f < h) (K : ℝ → R2 → ℂ)
    (hK : ContinuousOn (fun p : ℝ × R2 => K p.1 p.2) (univ ×ˢ stripPlus f h)) (bd : ℝ → ℝ)
    (hbd : Continuous bd) (hB : ∀ s, ∀ x ∈ stripPlus f h, ‖K s x‖ ≤ bd s) (a b : ℝ) :
    Tendsto (fun ε => ∫ s in a..b, K s (pt s (f s + ε))) (𝓝[>] 0)
      (𝓝 (∫ s in a..b, K s (gpt f s))) := by
  have inS : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s, (pt s (f s + ε) : R2) ∈ stripPlus f h := by
    filter_upwards [ev_unif f hf h hh] with ε hε s
    exact band_sub f h ⟨by rw [pt0, pt1]; exact (hε s).1, by rw [pt1]; exact (hε s).2⟩
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bd ?_ ?_
    (hbd.intervalIntegrable _ _) ?_
  · filter_upwards [inS] with ε hε
    exact (hK.comp_continuous (continuous_id.prodMk (path_cont f hf ε))
      (fun s => ⟨mem_univ _, hε s⟩)).aestronglyMeasurable
  · filter_upwards [inS] with ε hε
    exact Eventually.of_forall fun s _ => hB _ _ (hε s)
  · refine Eventually.of_forall fun s _ => lim_bdry f hf h hh (K s) ?_ s
    exact hK.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨mem_univ _, hx⟩)

/-- On `Γ` where `w = 0`, the tangential derivative of `w` vanishes. -/
theorem tang (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (h : ℝ) (hh : fsup f < h) (w : R2 → ℂ)
    (Dw : R2 → (R2 →L[ℝ] ℂ)) (hb : IsBC1On (stripPlus f h) w Dw) (hw : ∀ s, w (gpt f s) = 0)
    (s : ℝ) : Dw (gpt f s) (pt 1 (deriv f s)) = 0 := by
  obtain ⟨⟨cw, cD, dw⟩, C, hC⟩ := hb
  have hd' : Continuous (deriv f) := hf.2.1
  set K : ℝ → R2 → ℂ := fun s x => Dw x (pt 1 (deriv f s))
  have vc : Continuous fun s : ℝ => (pt 1 (deriv f s) : R2) := by
    have e : (fun s : ℝ => (pt 1 (deriv f s) : R2)) = fun s => (1:ℝ) • (pt 1 0 : R2) + deriv f s • (pt 0 1 : R2) :=
      funext fun s => pt_dec _ _
    rw [e]; fun_prop
  have hK : ContinuousOn (fun p : ℝ × R2 => K p.1 p.2) (univ ×ˢ stripPlus f h) :=
    (cD.comp continuousOn_snd (fun p hp => hp.2)).clm_apply (vc.comp continuous_fst).continuousOn
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC _ (gpt_strip f hf h hh 0)).1
  have hB : ∀ s, ∀ x ∈ stripPlus f h, ‖K s x‖ ≤ C * (1 + |deriv f s|) := fun s x hx =>
    ((Dw x).le_opNorm _).trans (mul_le_mul (hC x hx).2
      ((norm_pt_le 1 _).trans (by norm_num)) (norm_nonneg _) C0)
  set φ : ℝ → ℂ := fun s => K s (gpt f s)
  have hφc : Continuous φ := hK.comp_continuous (continuous_id.prodMk (gpt_cont f hf))
    (fun s => ⟨mem_univ _, gpt_strip f hf h hh s⟩)
  have hint : ∀ s1 s2 : ℝ, ∫ s in s1..s2, φ s = 0 := by
    intro s1 s2
    have lim1 := bdry_dct f hf h hh K hK _ (continuous_const.mul (continuous_const.add hd'.abs)) hB s1 s2
    have lim2 := ((lim_bdry f hf h hh w cw s2).sub (lim_bdry f hf h hh w cw s1))
    rw [hw, hw, sub_zero] at lim2
    have eq : ∀ᶠ ε in 𝓝[>] (0:ℝ), w (pt s2 (f s2 + ε)) - w (pt s1 (f s1 + ε)) =
        ∫ s in s1..s2, K s (pt s (f s + ε)) := by
      filter_upwards [ev_unif f hf h hh] with ε hε
      have inS : ∀ s, (pt s (f s + ε) : R2) ∈ stripPlus f h := fun s =>
        band_sub f h ⟨by rw [pt0, pt1]; exact (hε s).1, by rw [pt1]; exact (hε s).2⟩
      have ic : Continuous fun s => K s (pt s (f s + ε)) :=
        hK.comp_continuous (continuous_id.prodMk (path_cont f hf ε)) (fun s => ⟨mem_univ _, inS s⟩)
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => w (pt s (f s + ε))) (fun s _ => ?_) (ic.intervalIntegrable _ _)).symm
      have hp : HasDerivAt (fun s => (pt s (f s + ε) : R2)) (pt 1 (deriv f s)) s :=
        hasDerivAt_pt (fun s => s) (fun s => f s + ε) 1 (deriv f s) s (hasDerivAt_id s)
          ((hf.1 s).hasDerivAt.add_const ε)
      exact (dw _ (mem_int f hf h s _ (hε s).1 (hε s).2)).comp_hasDerivAt s hp
    exact tendsto_nhds_unique lim1 (lim2.congr' eq)
  have hd := intervalIntegral.integral_hasDerivAt_right (hφc.intervalIntegrable 0 s)
    hφc.aestronglyMeasurable.stronglyMeasurableAtFilter hφc.continuousAt
  have h0 : (fun u => ∫ t in (0:ℝ)..u, φ t) = fun _ => 0 := funext fun u => hint 0 u
  rw [h0] at hd
  exact (hd.unique (hasDerivAt_const s (0:ℂ)))


lemma side_lim (G : ℝ → ℂ) (c H h0 B : ℝ) (hcH : c < H) (hch : c < h0)
    (hG : ContinuousOn G (Ioc c H)) (hB : ∀ y ∈ Ioo c h0, ‖G y‖ ≤ B) :
    IntervalIntegrable G volume c H ∧
    Tendsto (fun ε => ∫ y in c + ε..H, G y) (𝓝[>] 0) (𝓝 (∫ y in c..H, G y)) := by
  set m := min ((c + h0) / 2) H
  have cm : c < m := lt_min (by linarith) hcH
  have mh : m < h0 := (min_le_left _ _).trans_lt (by linarith)
  have mH : m ≤ H := min_le_right _ _
  have i1 : IntervalIntegrable G volume c m := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le cm.le]
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      ((hG.mono (Ioc_subset_Ioc_right mH)).aestronglyMeasurable measurableSet_Ioc) B ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun y hy =>
      hB y ⟨hy.1, hy.2.trans_lt mh⟩)
  have i2 : IntervalIntegrable G volume m H :=
    (hG.mono (Icc_subset_Ioc_iff mH |>.2 ⟨cm, le_rfl⟩)).intervalIntegrable_of_Icc mH
  have iT := i1.trans i2
  refine ⟨iT, ?_⟩
  have ev : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∫ y in c + ε..H, G y =
      (∫ y in c..H, G y) - ∫ y in c..c + ε, G y := by
    have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < m - c := nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
    filter_upwards [this, self_mem_nhdsWithin] with ε h1 h2
    have h2' : (0:ℝ) < ε := h2
    rw [intervalIntegral.integral_interval_sub_left iT
      (i1.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le cm.le]; exact Icc_subset_Icc le_rfl (by linarith)))]
  refine Tendsto.congr' (EventuallyEq.symm ev) ?_
  suffices hz : Tendsto (fun ε => ∫ y in c..c + ε, G y) (𝓝[>] 0) (𝓝 0) by
    have := (tendsto_const_nhds (x := ∫ y in c..H, G y)).sub hz
    rwa [sub_zero] at this
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hb : ∀ᶠ ε in 𝓝[>] (0:ℝ), ‖∫ y in c..c + ε, G y‖ ≤ B * ε := by
    have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < m - c := nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
    filter_upwards [this, self_mem_nhdsWithin] with ε h1 h2
    have h2' : (0:ℝ) < ε := h2
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := c + ε) (C := B) (f := G)
      (fun y hy => by
        rw [uIoc_of_le (by linarith)] at hy
        exact hB y ⟨hy.1, by linarith [hy.2]⟩)
    rwa [show c + ε - c = ε by ring, abs_of_pos h2'] at this
  have t0 : Tendsto (fun ε : ℝ => B * ε) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_mul_left B).tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb t0


lemma open_Dplus (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) : IsOpen (Dplus f) := by
  have c0 : Continuous fun x : R2 => x 0 := by fun_prop
  have c1 : Continuous fun x : R2 => x 1 := by fun_prop
  exact isOpen_lt ((f_cont f hf).comp c0) c1

lemma vline_cont (b : ℝ) : Continuous fun y : ℝ => (pt b y : R2) := by
  have e : (fun y : ℝ => (pt b y : R2)) = fun y => b • (pt 1 0 : R2) + y • (pt 0 1 : R2) :=
    funext fun y => pt_dec _ _
  rw [e]; fun_prop

/-- Zero-flux identity on the region between `Γ` and `Γ_H`, `a ≤ x₁ ≤ b`, obtained as the limit
of `graph_div` on the shifted graphs `f + ε`; the bottom flux is expressed through traces. -/
theorem graph_lim (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (h : ℝ) (hh : fsup f < h)
    (P Q Pt Qt : R2 → ℂ) (hP : ContDiffOn ℝ 1 P (Dplus f)) (hQ : ContDiffOn ℝ 1 Q (Dplus f))
    (hdiv : ∀ x ∈ Dplus f, fderiv ℝ P x (pt 1 0) + fderiv ℝ Q x (pt 0 1) = 0)
    (hPt : ContinuousOn Pt (stripPlus f h)) (hQt : ContinuousOn Qt (stripPlus f h)) (B : ℝ)
    (hPB : ∀ x ∈ stripPlus f h, ‖Pt x‖ ≤ B) (hQB : ∀ x ∈ stripPlus f h, ‖Qt x‖ ≤ B)
    (hPe : ∀ s y, f s < y → y < h → P (pt s y) = Pt (pt s y))
    (hQe : ∀ s y, f s < y → y < h → Q (pt s y) = Qt (pt s y))
    (a b H : ℝ) (hab : a ≤ b) (hHf : fsup f < H) :
    (∫ y in f b..H, P (pt b y)) - (∫ y in f a..H, P (pt a y)) + (∫ s in a..b, Q (pt s H)) -
      ∫ s in a..b, (Qt (gpt f s) - ((deriv f s : ℝ) : ℂ) * Pt (gpt f s)) = 0 := by
  have hU := open_Dplus f hf
  have hd' : Continuous (deriv f) := hf.2.1
  have fs : ∀ s, f s < H := fun s => (f_le_fsup f hf s).trans_lt hHf
  have fh : ∀ s, f s < h := fun s => (f_le_fsup f hf s).trans_lt hh
  -- identity for each small ε
  have evH : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < H - fsup f := nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  have idε : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (∫ y in f b + ε..H, P (pt b y)) - (∫ y in f a + ε..H, P (pt a y)) + (∫ s in a..b, Q (pt s H)) -
        ∫ s in a..b, (Qt (pt s (f s + ε)) - ((deriv f s : ℝ) : ℂ) * Pt (pt s (f s + ε))) = 0 := by
    filter_upwards [evH, self_mem_nhdsWithin, ev_unif f hf h hh] with ε h1 h2 h3
    have h2' : (0:ℝ) < ε := h2
    have := graph_div (fun s => f s + ε) (deriv f) (fun s => (hf.1 s).hasDerivAt.add_const ε) hd'
      a b H hab (fun s _ => by linarith [f_le_fsup f hf s]) (Dplus f) hU
      (fun s _ y hy _ => by show f ((pt s y : R2) 0) < (pt s y : R2) 1; rw [pt0, pt1]; linarith)
      P Q hP hQ hdiv
    rw [← this]; congr 1
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    rw [hPe s _ (h3 s).1 (h3 s).2, hQe s _ (h3 s).1 (h3 s).2]
  -- limits
  have side : ∀ c : ℝ, Tendsto (fun ε => ∫ y in f c + ε..H, P (pt c y)) (𝓝[>] 0)
      (𝓝 (∫ y in f c..H, P (pt c y))) := fun c =>
    (side_lim (fun y => P (pt c y)) (f c) H h B (fs c) (fh c)
      (hP.continuousOn.comp (vline_cont c).continuousOn (fun y hy => by
        show f ((pt c y : R2) 0) < (pt c y : R2) 1; rw [pt0, pt1]; exact hy.1))
      (fun y hy => by rw [hPe c y hy.1 hy.2]; exact hPB _ (band_sub f h
        ⟨by rw [pt0, pt1]; exact hy.1, by rw [pt1]; exact hy.2⟩))).2
  have bot := bdry_dct f hf h hh (fun s x => Qt x - ((deriv f s : ℝ) : ℂ) * Pt x)
    ((hQt.comp continuousOn_snd (fun p hp => hp.2)).sub
      ((Complex.continuous_ofReal.comp (hd'.comp continuous_fst)).continuousOn.mul
        (hPt.comp continuousOn_snd (fun p hp => hp.2))))
    (fun s => B + |deriv f s| * B) (continuous_const.add (hd'.abs.mul continuous_const))
    (fun s x hx => by
      refine (norm_sub_le _ _).trans (add_le_add (hQB x hx) ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hPB x hx) (abs_nonneg _)) a b
  have lim := (((side b).sub (side a)).add (tendsto_const_nhds (x := ∫ s in a..b, Q (pt s H)))).sub bot
  exact tendsto_nhds_unique (lim.congr' idε) tendsto_const_nhds





section dir
variable (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (w : R2 → ℂ) (h : ℝ) (hh : fsup f < h)
  (Dw : R2 → (R2 →L[ℝ] ℂ)) (hc : ContDiffOn ℝ 2 w (Dplus f)) (hb : IsBC1On (stripPlus f h) w Dw)
  (hH : IsHelmholtzOn (Dplus f) k w)

include hf hb in
lemma eqs (s y : ℝ) (h1 : f s < y) (h2 : y < h) :
    RP (fun y => conj (w y)) w (pt s y) = RPt Dw (pt s y) ∧
    RQ k (fun y => conj (w y)) w (pt s y) = RQt k w Dw (pt s y) ∧
    ∀ u, GF (fun y => conj (w y)) w u (pt s y) = GFt w Dw u (pt s y) := by
  have hd := hb.1.2.2 _ (mem_int f hf h s y h1 h2)
  have e1 := hd.fderiv
  have e2 := fderiv_conj hd.differentiableAt
  refine ⟨?_, ?_, fun u => ?_⟩
  · simp only [RP, RPt, e1, e2]
  · simp only [RQ, RQt, e1, e2]
  · simp only [GF, GFt, e1, e2]

include hb in
lemma bnds : ∃ C, 0 ≤ C ∧ ∀ x ∈ stripPlus f h, ‖w x‖ ≤ C ∧ ‖Dw x (pt 1 0)‖ ≤ C ∧
    ‖Dw x (pt 0 1)‖ ≤ C ∧ ∀ u : R2, ‖u‖ ≤ 1 → ‖Dw x u‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb.2
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have du : ∀ u : R2, ‖u‖ ≤ 1 → ‖Dw x u‖ ≤ max C 0 := fun u hu =>
    ((Dw x).le_opNorm u).trans ((mul_le_of_le_one_right (norm_nonneg _) hu).trans
      ((hC x hx).2.trans (le_max_left _ _)))
  exact ⟨(hC x hx).1.trans (le_max_left _ _), du _ (unit_e 1 0 (by norm_num)),
    du _ (unit_e 0 1 (by norm_num)), du⟩

lemma nb1 (a b : ℂ) (C : ℝ) (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) :
    ‖b * conj a + conj b * a‖ ≤ (2 + k ^ 2) * C ^ 2 := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans ha
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  nlinarith [mul_le_mul hb ha (norm_nonneg _) C0, mul_le_mul hb ha (norm_nonneg _) C0, sq_nonneg k,
    mul_nonneg (sq_nonneg k) (sq_nonneg C)]

lemma nb2 (a b c : ℂ) (C : ℝ) (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) (hc : ‖c‖ ≤ C) :
    ‖b * conj b - a * conj a + (k : ℂ) ^ 2 * (c * conj c)‖ ≤ (2 + k ^ 2) * C ^ 2 := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans ha
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le (b * conj b) (a * conj a)) le_rfl).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, Complex.norm_conj,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  nlinarith [mul_le_mul hb hb (norm_nonneg _) C0, mul_le_mul ha ha (norm_nonneg _) C0,
    mul_le_mul_of_nonneg_left (mul_le_mul hc hc (norm_nonneg _) C0) (sq_nonneg k)]

lemma nb3 (a c : ℂ) (C : ℝ) (ha : ‖a‖ ≤ C) (hc : ‖c‖ ≤ C) :
    ‖conj c * a - c * conj a‖ ≤ (2 + k ^ 2) * C ^ 2 := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans ha
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  nlinarith [mul_le_mul hc ha (norm_nonneg _) C0, mul_le_mul hc ha (norm_nonneg _) C0,
    mul_nonneg (sq_nonneg k) (sq_nonneg C)]

include hf hh hc hb hH in
lemma dir_common (a b H : ℝ) (hab : a ≤ b) (hHf : fsup f < H) :
    ((∫ y in f b..H, RP (fun y => conj (w y)) w (pt b y)) -
      (∫ y in f a..H, RP (fun y => conj (w y)) w (pt a y)) +
      (∫ s in a..b, RQ k (fun y => conj (w y)) w (pt s H)) -
      ∫ s in a..b, (RQt k w Dw (gpt f s) - ((deriv f s : ℝ) : ℂ) * RPt Dw (gpt f s)) = 0) ∧
    ((∫ y in f b..H, GF (fun y => conj (w y)) w (pt 1 0) (pt b y)) -
      (∫ y in f a..H, GF (fun y => conj (w y)) w (pt 1 0) (pt a y)) +
      (∫ s in a..b, GF (fun y => conj (w y)) w (pt 0 1) (pt s H)) -
      ∫ s in a..b, (GFt w Dw (pt 0 1) (gpt f s) - ((deriv f s : ℝ) : ℂ) * GFt w Dw (pt 1 0) (gpt f s))
      = 0) := by
  have hU := open_Dplus f hf
  have hV := conj_contDiffOn hc
  have hVH := conj_helmholtz hU hc hH
  obtain ⟨C, C0, hC⟩ := bnds f w h Dw hb
  obtain ⟨⟨cw, cD, -⟩, -⟩ := id hb
  have c1 : ContinuousOn (fun x => Dw x (pt 1 0)) (stripPlus f h) := cD.clm_apply continuousOn_const
  have c2 : ContinuousOn (fun x => Dw x (pt 0 1)) (stripPlus f h) := cD.clm_apply continuousOn_const
  have cc : ∀ {F : R2 → ℂ}, ContinuousOn F (stripPlus f h) →
      ContinuousOn (fun x => conj (F x)) (stripPlus f h) := fun hF =>
    Complex.continuous_conj.comp_continuousOn hF
  constructor
  · refine graph_lim f hf h hh _ _ (RPt Dw) (RQt k w Dw) (RP_cd hU hV hc) (RQ_cd hU k hV hc)
      (fun x hx => rellich_div hU hV hc hVH hH x hx)
      ((c2.mul (cc c1)).add ((cc c2).mul c1))
      (((c2.mul (cc c2)).sub (c1.mul (cc c1))).add (continuousOn_const.mul (cw.mul (cc cw))))
      ((2 + k ^ 2) * C ^ 2)
      (fun x hx => nb1 k _ _ C (hC x hx).2.1 (hC x hx).2.2.1)
      (fun x hx => nb2 k _ _ _ C (hC x hx).2.1 (hC x hx).2.2.1 (hC x hx).1)
      (fun s y h1 h2 => (eqs f hf k w h Dw hb s y h1 h2).1)
      (fun s y h1 h2 => (eqs f hf k w h Dw hb s y h1 h2).2.1) a b H hab hHf
  · refine graph_lim f hf h hh _ _ (GFt w Dw (pt 1 0)) (GFt w Dw (pt 0 1)) (GF_cd hU hV hc _)
      (GF_cd hU hV hc _) (fun x hx => green_div hU hV hc hVH hH x hx)
      (((cc cw).mul c1).sub (cw.mul (cc c1))) (((cc cw).mul c2).sub (cw.mul (cc c2)))
      ((2 + k ^ 2) * C ^ 2)
      (fun x hx => nb3 k _ _ C (hC x hx).2.1 (hC x hx).1)
      (fun x hx => nb3 k _ _ C (hC x hx).2.2.1 (hC x hx).1)
      (fun s y h1 h2 => (eqs f hf k w h Dw hb s y h1 h2).2.2 _)
      (fun s y h1 h2 => (eqs f hf k w h Dw hb s y h1 h2).2.2 _) a b H hab hHf

include hf hh hc hb hH in
/-- Rellich identity for the Dirichlet problem: with `N = ∂₂w` on `Γ`,
`∫_a^b (1+f'²)|N|² = (side terms) + ∫_a^b (|∂₂w|² - |∂₁w|² + k²|w|²)` on `Γ_H`. -/
theorem dir_rellich (hw : ∀ s, w (gpt f s) = 0) (a b H : ℝ) (hab : a ≤ b) (hHf : fsup f < H) :
    ∫ s in a..b, ((1 + deriv f s ^ 2 : ℝ) : ℂ) * (Dw (gpt f s) (pt 0 1) * conj (Dw (gpt f s) (pt 0 1))) =
      (∫ y in f b..H, RP (fun y => conj (w y)) w (pt b y)) -
      (∫ y in f a..H, RP (fun y => conj (w y)) w (pt a y)) +
      ∫ s in a..b, RQ k (fun y => conj (w y)) w (pt s H) := by
  have := (dir_common f hf k w h hh Dw hc hb hH a b H hab hHf).1
  have e : ∀ s, RQt k w Dw (gpt f s) - ((deriv f s : ℝ) : ℂ) * RPt Dw (gpt f s) =
      ((1 + deriv f s ^ 2 : ℝ) : ℂ) * (Dw (gpt f s) (pt 0 1) * conj (Dw (gpt f s) (pt 0 1))) := by
    intro s
    have t := tang f hf h hh w Dw hb hw s
    rw [clm_pt] at t
    simp only [RQt, RPt, hw s, map_zero, mul_zero]
    push_cast
    push_cast at t
    linear_combination (-((conj (Dw (gpt f s) (pt 1 0))) + ((deriv f s : ℝ) : ℂ) * conj (Dw (gpt f s) (pt 0 1)))) * t
  rw [intervalIntegral.integral_congr (fun s _ => e s)] at this; linear_combination -this


end dir

end RLM

end

































end RSSD

open RSSD in
theorem solution : type_of% @RSSD.RLM.dir_rellich := @RSSD.RLM.dir_rellich
