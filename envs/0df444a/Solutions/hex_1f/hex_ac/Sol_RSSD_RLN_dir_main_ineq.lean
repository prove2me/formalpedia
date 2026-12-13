-- Prove2me | solution 1 for RSSD.RLN.dir_main_ineq
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T13:15:09.835483+00:00
-- url     : https://prove2.me/submissions/b9cdfe42-16cd-4fb3-830e-3e66b2ef3176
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
import Theorems.hex_15.hex_b3.Thm_RSSD_RLM_dir_rellich
import Theorems.hex_2d.hex_95.Thm_RSSD_RLM_dir_green
import Theorems.hex_30.hex_34.Thm_RSSD_RLM_w_bdry_rep
import Theorems.hex_91.hex_c9.Thm_RSSD_RLN_V_cd
import Theorems.hex_21.hex_5d.Thm_RSSD_RLN_V_helm
import Theorems.hex_a3.hex_97.Thm_RSSD_RLN_V_ptb
import Theorems.hex_0e.hex_bc.Thm_RSSD_RLN_V_somm
import Theorems.hex_e5.hex_7f.Thm_RSSD_RLN_V_line
import Theorems.hex_b8.hex_72.Thm_RSSD_RLN_V_sub
import Theorems.hex_bf.hex_19.Thm_RSSD_RLN_V_lc
import Theorems.hex_eb.hex_1c.Thm_RSSD_RLN_V_da

namespace RSSD
section

open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace RLM



lemma sig_pt (t h : ℝ) : sig (pt t h) = pt t (-h) := by simp [sig, pt]




lemma sI_apply (x : R2) : sI x = sig x := rfl

lemma sig_sub (x y : R2) : sig x - sig y = sig (x - y) := by
  rw [← sI_apply, ← sI_apply, ← sI_apply, map_sub]

lemma fderiv_sig (f : R2 → ℂ) (x : R2) (hf : DifferentiableAt ℝ f (sig x)) :
    fderiv ℝ (fun x => f (sig x)) x = (fderiv ℝ f (sig x)).comp
      (sI.toContinuousLinearEquiv : R2 →L[ℝ] R2) := by
  have := hf.hasFDerivAt.comp x (sI.toContinuousLinearEquiv : R2 →L[ℝ] R2).hasFDerivAt
  exact this.fderiv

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

/-- divergence theorem on the upper half disc for divergence-free fields -/
theorem div_upper (H R : ℝ) (hR : 0 < R) (U : Set R2) (hU : IsOpen U)
    (hsub : {y : R2 | ‖y - pt 0 H‖ ≤ R ∧ H ≤ y 1} ⊆ U)
    (P Q : R2 → ℂ) (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
    (hdiv : ∀ y ∈ U, fderiv ℝ P y (pt 1 0) + fderiv ℝ Q y (pt 0 1) = 0) :
    (∫ t in (-R)..R, Q (pt t H)) =
      ∫ ψ in (0:ℝ)..Real.pi, (Real.cos ψ • P (pt (R * Real.cos ψ) (H + R * Real.sin ψ)) +
          Real.sin ψ • Q (pt (R * Real.cos ψ) (H + R * Real.sin ψ))) * R := by
  set L : R2 →L[ℝ] R2 := (sI.toContinuousLinearEquiv : R2 →L[ℝ] R2) with hL
  have hLx : ∀ x, L x = sig x := fun x => rfl
  have hLf : (⇑L) = sig := funext hLx
  have U'o : IsOpen (sig ⁻¹' U) := hU.preimage (hLf ▸ L.continuous)
  have hsub' : {y : R2 | ‖y - pt 0 (-H)‖ ≤ R ∧ y 1 ≤ -H} ⊆ sig ⁻¹' U := by
    intro y ⟨h1, h2⟩
    apply hsub
    refine ⟨?_, ?_⟩
    · have : sig y - pt 0 H = sig (y - pt 0 (-H)) := by
        rw [← sig_sub, sig_pt, neg_neg]
      rw [this, norm_sig]; exact h1
    · simp [sig, pt]; linarith
  have hmaps : Set.MapsTo sig (sig ⁻¹' U) U := fun y hy => hy
  have Lcd : ContDiff ℝ 1 (fun y => sig y) := hLf ▸ L.contDiff
  have hP' : ContDiffOn ℝ 1 (fun y => P (sig y)) (sig ⁻¹' U) := hP.comp Lcd.contDiffOn hmaps
  have hQ' : ContDiffOn ℝ 1 (fun y => -Q (sig y)) (sig ⁻¹' U) := (hQ.comp Lcd.contDiffOn hmaps).neg
  have key := RoughSurfaceScattering.divergence_halfdisc (-H) R hR (sig ⁻¹' U) U'o hsub'
    (fun y => P (sig y)) (fun y => -Q (sig y)) hP' hQ'
  have harea : (∫ y in {y : R2 | ‖y - pt 0 (-H)‖ < R ∧ y 1 < -H},
        (fderiv ℝ (fun y => P (sig y)) y (pt 1 0) + fderiv ℝ (fun y => -Q (sig y)) y (pt 0 1))) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y ⟨h1, h2⟩
    have hy : y ∈ sig ⁻¹' U := hsub' ⟨h1.le, h2.le⟩
    have hn : U ∈ 𝓝 (sig y) := hU.mem_nhds hy
    have dP : DifferentiableAt ℝ P (sig y) :=
      (hP.differentiableOn (by norm_num) _ hy).differentiableAt hn
    have dQ : DifferentiableAt ℝ Q (sig y) :=
      (hQ.differentiableOn (by norm_num) _ hy).differentiableAt hn
    have e1 := fderiv_sig P y dP
    have e2 : fderiv ℝ (fun y => -Q (sig y)) y = -((fderiv ℝ Q (sig y)).comp L) := by
      exact (dQ.hasFDerivAt.comp y L.hasFDerivAt).neg.fderiv
    rw [e1, e2]
    have := hdiv (sig y) hy
    have s1 : L (pt 1 0) = pt 1 0 := by ext i; fin_cases i <;> simp [hLx, sig, pt]
    have s2 : L (pt 0 1) = -pt 0 1 := by ext i; fin_cases i <;> simp [hLx, sig, pt]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply]
    rw [← hL, s1, s2, map_neg, neg_neg]; exact this
  rw [harea] at key
  have hflat : (∫ t in (-R)..R, -Q (sig (pt t (-H)))) = -∫ t in (-R)..R, Q (pt t H) := by
    rw [intervalIntegral.integral_neg]; simp [sig_pt]
  rw [hflat] at key
  have harc : (∫ φ in (-Real.pi)..0,
        (Real.cos φ • P (sig (pt (R * Real.cos φ) (-H + R * Real.sin φ))) +
          Real.sin φ • -Q (sig (pt (R * Real.cos φ) (-H + R * Real.sin φ)))) * R) =
      ∫ ψ in (0:ℝ)..Real.pi, (Real.cos ψ • P (pt (R * Real.cos ψ) (H + R * Real.sin ψ)) +
          Real.sin ψ • Q (pt (R * Real.cos ψ) (H + R * Real.sin ψ))) * R := by
    rw [← neg_neg (0:ℝ), ← intervalIntegral.integral_comp_neg]
    simp only [neg_zero, neg_neg]
    apply intervalIntegral.integral_congr
    intro φ _
    simp only [Real.cos_neg, Real.sin_neg, sig_pt]
    congr 2
    · congr 2; ring_nf
    · rw [neg_smul, smul_neg]; congr 3; ring_nf
  rw [harc] at key
  linear_combination -key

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

lemma prodd (x y x0 y0 : ℂ) :
    ‖x * y - x0 * y0‖ ≤ ‖x0‖ * ‖y - y0‖ + ‖x - x0‖ * ‖y0‖ + ‖x - x0‖ * ‖y - y0‖ := by
  have e : x * y - x0 * y0 = x0 * (y - y0) + (x - x0) * y0 + (x - x0) * (y - y0) := by ring
  rw [e]
  refine (norm_add₃_le).trans ?_
  simp only [norm_mul, le_refl]

lemma green_alg (k c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (a e1 e2 : ℂ) :
    let d1 := Complex.I * k * c * a + e1
    let d2 := Complex.I * k * s * a + e2
    (c : ℂ) * (a * conj d1 - conj a * d1) + (s : ℂ) * (a * conj d2 - conj a * d2) =
      -2 * Complex.I * k * (a * conj a) + (a * conj (c * e1 + s * e2) - conj a * (c * e1 + s * e2)) := by
  intro d1 d2
  have hcs' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  simp only [d1, d2, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  linear_combination (-2 * Complex.I * k * (a * conj a)) * hcs'

lemma rellich_alg (k c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (a e1 e2 : ℂ) :
    let m1 := Complex.I * k * c * a
    let m2 := Complex.I * k * s * a
    let d1 := m1 + e1
    let d2 := m2 + e2
    (c : ℂ) * (conj d2 * d1 + d2 * conj d1) + (s : ℂ) * (conj d2 * d2 - conj d1 * d1 + (k:ℂ) ^ 2 * (conj a * a)) =
      2 * (k:ℂ) ^ 2 * s * (a * conj a) +
      ((c : ℂ) * ((conj d2 * d1 - conj m2 * m1) + (d2 * conj d1 - m2 * conj m1)) +
        (s : ℂ) * ((conj d2 * d2 - conj m2 * m2) - (conj d1 * d1 - conj m1 * m1))) := by
  intro m1 m2 d1 d2
  have hcs' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  simp only [m1, m2, d1, d2, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  linear_combination ((k:ℂ)^2 * s * (a * conj a)) * hcs' + (-(k:ℂ)^2 * s * (conj a * a) * ((c:ℂ)^2 + s^2)) * Complex.I_sq


open MeasureTheory Filter Topology
open RoughSurfaceScattering

lemma conj_norm (z : ℂ) : ‖conj z‖ = ‖z‖ := Complex.norm_conj z

lemma green_err (c s : ℝ) (hc : |c| ≤ 1) (hs : |s| ≤ 1) (a e1 e2 : ℂ) (B ε : ℝ)
    (ha : ‖a‖ ≤ B) (h1 : ‖e1‖ ≤ ε) (h2 : ‖e2‖ ≤ ε) :
    ‖a * conj ((c:ℂ) * e1 + s * e2) - conj a * (c * e1 + s * e2)‖ ≤ 4 * (B * ε) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans h1
  have hB : 0 ≤ B := (norm_nonneg _).trans ha
  have hce : ‖(c:ℂ) * e1 + s * e2‖ ≤ 2 * ε := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg c, abs_nonneg s, norm_nonneg e1, norm_nonneg e2]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, conj_norm, conj_norm]
  nlinarith [norm_nonneg a, norm_nonneg ((c:ℂ) * e1 + s * e2)]

lemma rellich_err (k : ℝ) (hk : 0 ≤ k) (c s : ℝ) (hc : |c| ≤ 1) (hs : |s| ≤ 1) (a e1 e2 : ℂ) (B ε : ℝ)
    (ha : ‖a‖ ≤ B) (h1 : ‖e1‖ ≤ ε) (h2 : ‖e2‖ ≤ ε) :
    let m1 := Complex.I * k * c * a
    let m2 := Complex.I * k * s * a
    let d1 := m1 + e1
    let d2 := m2 + e2
    ‖(c : ℂ) * ((conj d2 * d1 - conj m2 * m1) + (d2 * conj d1 - m2 * conj m1)) +
        (s : ℂ) * ((conj d2 * d2 - conj m2 * m2) - (conj d1 * d1 - conj m1 * m1))‖ ≤
      4 * (2 * k * B * ε + ε ^ 2) := by
  intro m1 m2 d1 d2
  have hε : 0 ≤ ε := (norm_nonneg _).trans h1
  have hB : 0 ≤ B := (norm_nonneg _).trans ha
  have nm : ∀ c' : ℝ, |c'| ≤ 1 → ‖Complex.I * k * c' * a‖ ≤ k * B := by
    intro c' hc'
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hk]
    nlinarith [abs_nonneg c', norm_nonneg a, mul_le_mul hc' ha (norm_nonneg a) zero_le_one]
  have n1 := nm c hc
  have n2 := nm s hs
  have T : ∀ x0 y0 ex ey : ℂ, ‖x0‖ ≤ k * B → ‖y0‖ ≤ k * B → ‖ex‖ ≤ ε → ‖ey‖ ≤ ε →
      ‖(x0 + ex) * (y0 + ey) - x0 * y0‖ ≤ 2 * k * B * ε + ε ^ 2 := by
    intro x0 y0 ex ey hx hy hex hey
    refine (prodd _ _ _ _).trans ?_
    simp only [add_sub_cancel_left]
    nlinarith [norm_nonneg x0, norm_nonneg y0, norm_nonneg ex, norm_nonneg ey,
      mul_le_mul hx hey (norm_nonneg _) (by positivity), mul_le_mul hex hy (norm_nonneg _) hε,
      mul_le_mul hex hey (norm_nonneg _) hε]
  have cm1 : ‖conj m1‖ ≤ k * B := by rw [conj_norm]; exact n1
  have cm2 : ‖conj m2‖ ≤ k * B := by rw [conj_norm]; exact n2
  have ce1 : ‖conj e1‖ ≤ ε := by rw [conj_norm]; exact h1
  have ce2 : ‖conj e2‖ ≤ ε := by rw [conj_norm]; exact h2
  have P1 : ‖conj d2 * d1 - conj m2 * m1‖ ≤ 2 * k * B * ε + ε ^ 2 := by
    have := T (conj m2) m1 (conj e2) e1 cm2 n1 ce2 h1
    simpa [d1, d2, map_add] using this
  have P2 : ‖d2 * conj d1 - m2 * conj m1‖ ≤ 2 * k * B * ε + ε ^ 2 := by
    have := T m2 (conj m1) e2 (conj e1) n2 cm1 h2 ce1
    simpa [d1, d2, map_add] using this
  have P3 : ‖conj d2 * d2 - conj m2 * m2‖ ≤ 2 * k * B * ε + ε ^ 2 := by
    have := T (conj m2) m2 (conj e2) e2 cm2 n2 ce2 h2
    simpa [d1, d2, map_add] using this
  have P4 : ‖conj d1 * d1 - conj m1 * m1‖ ≤ 2 * k * B * ε + ε ^ 2 := by
    have := T (conj m1) m1 (conj e1) e1 cm1 n1 ce1 h1
    simpa [d1, d2, map_add] using this
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have q1 := (norm_add_le (conj d2 * d1 - conj m2 * m1) (d2 * conj d1 - m2 * conj m1))
  have q2 := (norm_sub_le (conj d2 * d2 - conj m2 * m2) (conj d1 * d1 - conj m1 * m1))
  have T0 : 0 ≤ 2 * k * B * ε + ε ^ 2 := by positivity
  nlinarith [mul_le_mul hc (q1.trans (add_le_add P1 P2)) (norm_nonneg _) zero_le_one,
    mul_le_mul hs (q2.trans (add_le_add P3 P4)) (norm_nonneg _) zero_le_one]



lemma arc_cont (H R : ℝ) : Continuous (arc H R) := by
  have : arc H R = fun ψ => (R * Real.cos ψ) • pt 1 0 + (H + R * Real.sin ψ) • pt 0 1 := by
    funext ψ; ext i; fin_cases i <;> simp [arc, pt]
  rw [this]; fun_prop

lemma arc0 (H R ψ : ℝ) : arc H R ψ 0 = R * Real.cos ψ := by simp [arc, pt]
lemma arc1 (H R ψ : ℝ) : arc H R ψ 1 = H + R * Real.sin ψ := by simp [arc, pt]

lemma arc_norm (H R ψ : ℝ) (hR : 0 ≤ R) : ‖arc H R ψ - pt 0 H‖ = R := by
  have e : arc H R ψ - pt 0 H = R • pt (Real.cos ψ) (Real.sin ψ) := by
    ext i; fin_cases i <;> simp [arc, pt]
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR, EuclideanSpace.norm_eq]
  simp [pt, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

lemma arc_up (H R ψ : ℝ) (hR : 0 ≤ R) (hψ : ψ ∈ Set.Icc 0 Real.pi) : H ≤ arc H R ψ 1 := by
  rw [arc1]; have := Real.sin_nonneg_of_nonneg_of_le_pi hψ.1 hψ.2; nlinarith

lemma fderiv_conj {v : R2 → ℂ} {y : R2} (hd : DifferentiableAt ℝ v y) (u : R2) :
    fderiv ℝ (fun y => conj (v y)) y u = conj (fderiv ℝ v y u) := by
  have := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp y hd.hasFDerivAt).fderiv
  have e : (fun y => conj (v y)) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ v := rfl
  rw [e, this]; rfl


lemma rp_facts (R : ℝ) (hR : 1 ≤ R) :
    R ^ (-(1/2:ℝ)) * R ^ (-(3/2:ℝ)) = 1 / R ^ 2 ∧ R ^ (-(3/2:ℝ)) * R ^ (-(3/2:ℝ)) ≤ 1 / R ^ 2 ∧
      0 ≤ R ^ (-(1/2:ℝ)) ∧ 0 ≤ R ^ (-(3/2:ℝ)) := by
  have R0 : 0 < R := by linarith
  have e2 : R ^ (-(2:ℝ)) = 1 / R ^ 2 := by
    rw [Real.rpow_neg R0.le, one_div]; norm_cast
  refine ⟨?_, ?_, by positivity, by positivity⟩
  · rw [← Real.rpow_add R0]; norm_num
  · rw [← Real.rpow_add R0, ← e2]
    exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)

variable {k : ℝ} {H : ℝ} {U : Set R2} {v : R2 → ℂ} {C : ℝ}

lemma pt_est (hk : 0 < k) (hU : IsOpen U) (hsub : {y : R2 | H ≤ y 1} ⊆ U)
    (hv : ContDiffOn ℝ 2 v U) (hC : 0 ≤ C)
    (hS : ∀ x : R2, H ≤ x 1 → 1 ≤ ‖x - pt 0 H‖ →
      ‖v x‖ ≤ C * ‖x - pt 0 H‖ ^ (-(1/2:ℝ)) ∧
      ‖fderiv ℝ v x (pt 1 0) - Complex.I * k * ((x 0 / ‖x - pt 0 H‖ : ℝ) : ℂ) * v x‖ ≤
        C * ‖x - pt 0 H‖ ^ (-(3/2:ℝ)) ∧
      ‖fderiv ℝ v x (pt 0 1) - Complex.I * k * (((x 1 - H) / ‖x - pt 0 H‖ : ℝ) : ℂ) * v x‖ ≤
        C * ‖x - pt 0 H‖ ^ (-(3/2:ℝ)))
    (R : ℝ) (hR : 1 ≤ R) (ψ : ℝ) (hψ : ψ ∈ Set.Icc 0 Real.pi) :
    ‖(Real.cos ψ • GF v (fun y => conj (v y)) (pt 1 0) (arc H R ψ) +
        Real.sin ψ • GF v (fun y => conj (v y)) (pt 0 1) (arc H R ψ)) * R -
      -2 * Complex.I * k * ((‖v (arc H R ψ)‖ ^ 2 * R : ℝ) : ℂ)‖ ≤ 4 * C ^ 2 / R ∧
    ‖(Real.cos ψ • RP v (fun y => conj (v y)) (arc H R ψ) +
        Real.sin ψ • RQ k v (fun y => conj (v y)) (arc H R ψ)) * R -
      ((2 * k ^ 2 * Real.sin ψ * ‖v (arc H R ψ)‖ ^ 2 * R : ℝ) : ℂ)‖ ≤ 4 * (2 * k + 1) * C ^ 2 / R := by
  have R0 : 0 < R := by linarith
  set x := arc H R ψ with hx
  have hxU : x ∈ U := hsub (arc_up H R ψ R0.le hψ)
  have dv : DifferentiableAt ℝ v x :=
    (hv.differentiableOn (by norm_num) x hxU).differentiableAt (hU.mem_nhds hxU)
  have hn := arc_norm H R ψ R0.le
  obtain ⟨S0, S1, S2⟩ := hS x (arc_up H R ψ R0.le hψ) (by rw [hn]; exact hR)
  rw [hn] at S0 S1 S2
  have c0 : x 0 / R = Real.cos ψ := by rw [hx, arc0]; field_simp
  have c1 : (x 1 - H) / R = Real.sin ψ := by rw [hx, arc1]; field_simp; ring
  rw [c0] at S1; rw [c1] at S2
  obtain ⟨pq, qq, p0, q0⟩ := rp_facts R hR
  set a := v x
  set d1 := fderiv ℝ v x (pt 1 0)
  set d2 := fderiv ℝ v x (pt 0 1)
  set e1 := d1 - Complex.I * k * (Real.cos ψ : ℂ) * a with he1
  set e2 := d2 - Complex.I * k * (Real.sin ψ : ℂ) * a with he2
  have hd1 : d1 = Complex.I * k * (Real.cos ψ : ℂ) * a + e1 := by rw [he1]; ring
  have hd2 : d2 = Complex.I * k * (Real.sin ψ : ℂ) * a + e2 := by rw [he2]; ring
  have hcs : Real.cos ψ ^ 2 + Real.sin ψ ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
  have hc1 : |Real.cos ψ| ≤ 1 := Real.abs_cos_le_one ψ
  have hs1 : |Real.sin ψ| ≤ 1 := Real.abs_sin_le_one ψ
  have hGF : ∀ u, GF v (fun y => conj (v y)) u x = a * conj (fderiv ℝ v x u) - conj a * fderiv ℝ v x u := by
    intro u; simp only [GF]; rw [fderiv_conj dv]
  have haa : a * conj a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj']; push_cast; ring
  have haa' : conj a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm]; exact haa
  constructor
  · rw [hGF, hGF]
    simp only [Complex.real_smul]
    rw [show fderiv ℝ v x (pt 1 0) = _ from hd1, show fderiv ℝ v x (pt 0 1) = _ from hd2]
    have hg := green_alg k (Real.cos ψ) (Real.sin ψ) hcs a e1 e2
    simp only at hg
    rw [hg, haa]
    have he := green_err (Real.cos ψ) (Real.sin ψ) hc1 hs1 a e1 e2 _ _ S0 S1 S2
    have : (-2 * Complex.I * k * ((‖a‖ ^ 2 : ℝ) : ℂ) +
        (a * conj ((Real.cos ψ : ℂ) * e1 + (Real.sin ψ : ℂ) * e2) -
          conj a * ((Real.cos ψ : ℂ) * e1 + (Real.sin ψ : ℂ) * e2))) * (R : ℂ) -
        -2 * Complex.I * k * ((‖a‖ ^ 2 * R : ℝ) : ℂ) =
        (a * conj ((Real.cos ψ : ℂ) * e1 + (Real.sin ψ : ℂ) * e2) -
          conj a * ((Real.cos ψ : ℂ) * e1 + (Real.sin ψ : ℂ) * e2)) * (R : ℂ) := by push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos R0]
    calc _ ≤ 4 * (C * R ^ (-(1/2:ℝ)) * (C * R ^ (-(3/2:ℝ)))) * R := by gcongr
      _ = 4 * C ^ 2 / R := by
        rw [show C * R ^ (-(1/2:ℝ)) * (C * R ^ (-(3/2:ℝ))) = C ^ 2 * (R ^ (-(1/2:ℝ)) * R ^ (-(3/2:ℝ))) by ring,
          pq]; field_simp
  · simp only [RP, RQ, Complex.real_smul]
    rw [fderiv_conj dv, fderiv_conj dv, show fderiv ℝ v x (pt 1 0) = _ from hd1, show fderiv ℝ v x (pt 0 1) = _ from hd2]
    have hr := rellich_alg k (Real.cos ψ) (Real.sin ψ) hcs a e1 e2
    simp only at hr
    rw [hr, haa]
    have he := rellich_err k hk.le (Real.cos ψ) (Real.sin ψ) hc1 hs1 a e1 e2 _ _ S0 S1 S2
    simp only at he
    set D := (Real.cos ψ : ℂ) * ((conj (Complex.I * k * (Real.sin ψ : ℂ) * a + e2) *
        (Complex.I * k * (Real.cos ψ : ℂ) * a + e1) -
        conj (Complex.I * k * (Real.sin ψ : ℂ) * a) * (Complex.I * k * (Real.cos ψ : ℂ) * a)) +
        ((Complex.I * k * (Real.sin ψ : ℂ) * a + e2) * conj (Complex.I * k * (Real.cos ψ : ℂ) * a + e1) -
        (Complex.I * k * (Real.sin ψ : ℂ) * a) * conj (Complex.I * k * (Real.cos ψ : ℂ) * a))) +
      (Real.sin ψ : ℂ) * ((conj (Complex.I * k * (Real.sin ψ : ℂ) * a + e2) * (Complex.I * k * (Real.sin ψ : ℂ) * a + e2) -
        conj (Complex.I * k * (Real.sin ψ : ℂ) * a) * (Complex.I * k * (Real.sin ψ : ℂ) * a)) -
        (conj (Complex.I * k * (Real.cos ψ : ℂ) * a + e1) * (Complex.I * k * (Real.cos ψ : ℂ) * a + e1) -
        conj (Complex.I * k * (Real.cos ψ : ℂ) * a) * (Complex.I * k * (Real.cos ψ : ℂ) * a))) with hD
    have : (2 * (k:ℂ) ^ 2 * (Real.sin ψ : ℂ) * ((‖a‖ ^ 2 : ℝ) : ℂ) + D) * (R : ℂ) -
        ((2 * k ^ 2 * Real.sin ψ * ‖a‖ ^ 2 * R : ℝ) : ℂ) = D * (R : ℂ) := by push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos R0]
    calc _ ≤ 4 * (2 * k * (C * R ^ (-(1/2:ℝ))) * (C * R ^ (-(3/2:ℝ))) + (C * R ^ (-(3/2:ℝ))) ^ 2) * R := by
          gcongr
      _ = 4 * (2 * k * C ^ 2 * (R ^ (-(1/2:ℝ)) * R ^ (-(3/2:ℝ))) +
            C ^ 2 * (R ^ (-(3/2:ℝ)) * R ^ (-(3/2:ℝ)))) * R := by ring
      _ ≤ 4 * (2 * k * C ^ 2 * (1 / R ^ 2) + C ^ 2 * (1 / R ^ 2)) * R := by
          rw [pq]; gcongr
      _ = 4 * (2 * k + 1) * C ^ 2 / R := by field_simp


lemma conj_mul_self (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul']; push_cast; ring

set_option maxHeartbeats 1000000 in
/-- Lemma 3.1 (Fourier-free form): radiating fields above a line. -/
theorem lemma31 (hk : 0 < k) (hU : IsOpen U) (hsub : {y : R2 | H ≤ y 1} ⊆ U)
    (hv : ContDiffOn ℝ 2 v U) (hH : IsHelmholtzOn U k v) (hC : 0 ≤ C)
    (hS : ∀ x : R2, H ≤ x 1 → 1 ≤ ‖x - pt 0 H‖ →
      ‖v x‖ ≤ C * ‖x - pt 0 H‖ ^ (-(1/2:ℝ)) ∧
      ‖fderiv ℝ v x (pt 1 0) - Complex.I * k * ((x 0 / ‖x - pt 0 H‖ : ℝ) : ℂ) * v x‖ ≤
        C * ‖x - pt 0 H‖ ^ (-(3/2:ℝ)) ∧
      ‖fderiv ℝ v x (pt 0 1) - Complex.I * k * (((x 1 - H) / ‖x - pt 0 H‖ : ℝ) : ℂ) * v x‖ ≤
        C * ‖x - pt 0 H‖ ^ (-(3/2:ℝ)))
    (hI1 : Integrable fun t : ℝ => conj (v (pt t H)) * fderiv ℝ v (pt t H) (pt 0 1))
    (hI2 : Integrable fun t : ℝ => ‖fderiv ℝ v (pt t H) (pt 0 1)‖ ^ 2 -
      ‖fderiv ℝ v (pt t H) (pt 1 0)‖ ^ 2 + k ^ 2 * ‖v (pt t H)‖ ^ 2) :
    0 ≤ (∫ t, conj (v (pt t H)) * fderiv ℝ v (pt t H) (pt 0 1)).im ∧
    (∫ t, (‖fderiv ℝ v (pt t H) (pt 0 1)‖ ^ 2 - ‖fderiv ℝ v (pt t H) (pt 1 0)‖ ^ 2 +
      k ^ 2 * ‖v (pt t H)‖ ^ 2)) ≤
      2 * k * (∫ t, conj (v (pt t H)) * fderiv ℝ v (pt t H) (pt 0 1)).im := by
  set W : R2 → ℂ := fun y => conj (v y) with hWdef
  have hW : ContDiffOn ℝ 2 W U := conj_contDiffOn hv
  have hWH : IsHelmholtzOn U k W := conj_helmholtz hU hv hH
  have hline : ∀ t : ℝ, pt t H ∈ U := fun t => hsub (by simp [pt])
  have dvl : ∀ t : ℝ, DifferentiableAt ℝ v (pt t H) := fun t =>
    (hv.differentiableOn (by norm_num) _ (hline t)).differentiableAt (hU.mem_nhds (hline t))
  have mapsArc : ∀ R, 0 ≤ R → Set.MapsTo (arc H R) (Set.uIcc 0 Real.pi) U := by
    intro R hR ψ hψ
    rw [Set.uIcc_of_le Real.pi_pos.le] at hψ
    exact hsub (arc_up H R ψ hR hψ)
  have cOn : ∀ (F : R2 → ℂ), ContinuousOn F U → ∀ R, 0 ≤ R →
      IntervalIntegrable (fun ψ => F (arc H R ψ)) volume 0 Real.pi := fun F hF R hR =>
    (hF.comp (arc_cont H R).continuousOn (mapsArc R hR)).intervalIntegrable
  have vc : ContinuousOn v U := hv.continuousOn
  -- the arc mass
  set A : ℝ → ℝ := fun R => ∫ ψ in (0:ℝ)..Real.pi, ‖v (arc H R ψ)‖ ^ 2 * R with hA
  have A0 : ∀ R, 0 ≤ R → 0 ≤ A R := fun R hR =>
    intervalIntegral.integral_nonneg Real.pi_pos.le fun ψ _ => by positivity
  have nC : ∀ R, 0 ≤ R → ContinuousOn (fun ψ => ‖v (arc H R ψ)‖) (Set.uIcc 0 Real.pi) := fun R hR =>
    continuous_norm.comp_continuousOn (vc.comp (arc_cont H R).continuousOn (mapsArc R hR))
  have vsqCont : ∀ R, 0 ≤ R → ContinuousOn (fun ψ => ‖v (arc H R ψ)‖ ^ 2 * R) (Set.uIcc 0 Real.pi) :=
    fun R hR => ((nC R hR).pow 2).mul continuousOn_const
  have vsqInt : ∀ R, 0 ≤ R → IntervalIntegrable (fun ψ => ‖v (arc H R ψ)‖ ^ 2 * R) volume 0 Real.pi :=
    fun R hR => (vsqCont R hR).intervalIntegrable
  set fG : ℝ → ℂ := fun R => ∫ t in (-R)..R, GF v W (pt 0 1) (pt t H) with hfG
  set fR : ℝ → ℂ := fun R => ∫ t in (-R)..R, RQ k v W (pt t H) with hfR
  -- Green estimate
  have estG : ∀ R, 1 ≤ R → ‖fG R - (-2 * Complex.I * k * ((A R : ℝ) : ℂ))‖ ≤ Real.pi * (4 * C ^ 2 / R) := by
    intro R hR
    have R0 : 0 < R := by linarith
    have e := div_upper H R R0 U hU (fun y hy => hsub hy.2) (GF v W (pt 1 0)) (GF v W (pt 0 1))
      (GF_cd hU hv hW _) (GF_cd hU hv hW _) (fun y hy => green_div hU hv hW hH hWH y hy)
    have e' : fG R = ∫ ψ in (0:ℝ)..Real.pi, (Real.cos ψ • GF v W (pt 1 0) (arc H R ψ) +
        Real.sin ψ • GF v W (pt 0 1) (arc H R ψ)) * R := e
    have em : (-2 * Complex.I * k * ((A R : ℝ) : ℂ)) =
        ∫ ψ in (0:ℝ)..Real.pi, -2 * Complex.I * k * ((‖v (arc H R ψ)‖ ^ 2 * R : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    have i1 : IntervalIntegrable (fun ψ => (Real.cos ψ • GF v W (pt 1 0) (arc H R ψ) +
        Real.sin ψ • GF v W (pt 0 1) (arc H R ψ)) * R) volume 0 Real.pi := by
      have h1 := (GF_cd hU hv hW (pt 1 0)).continuousOn
      have h2 := (GF_cd hU hv hW (pt 0 1)).continuousOn
      refine ContinuousOn.intervalIntegrable ?_
      have c1 := h1.comp (arc_cont H R).continuousOn (mapsArc R R0.le)
      have c2 := h2.comp (arc_cont H R).continuousOn (mapsArc R R0.le)
      exact (((Real.continuous_cos.continuousOn.smul c1).add (Real.continuous_sin.continuousOn.smul c2)).mul
        continuousOn_const)
    have i2 : IntervalIntegrable (fun ψ => -2 * Complex.I * k * ((‖v (arc H R ψ)‖ ^ 2 * R : ℝ) : ℂ))
        volume 0 Real.pi := by
      exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (vsqCont R R0.le))).intervalIntegrable
    rw [e', em, ← intervalIntegral.integral_sub i1 i2]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi)
      (C := 4 * C ^ 2 / R) (f := fun ψ => (Real.cos ψ • GF v W (pt 1 0) (arc H R ψ) +
        Real.sin ψ • GF v W (pt 0 1) (arc H R ψ)) * R -
          -2 * Complex.I * k * ((‖v (arc H R ψ)‖ ^ 2 * R : ℝ) : ℂ)) (fun ψ hψ => by
        rw [Set.uIoc_of_le Real.pi_pos.le] at hψ
        exact (pt_est hk hU hsub hv hC hS R hR ψ ⟨hψ.1.le, hψ.2⟩).1)
    rw [sub_zero, abs_of_pos Real.pi_pos] at this
    refine this.trans (le_of_eq ?_); ring
  -- Rellich estimate
  have estR : ∀ R, 1 ≤ R → (fR R).re ≤ 2 * k ^ 2 * A R + Real.pi * (4 * (2 * k + 1) * C ^ 2 / R) := by
    intro R hR
    have R0 : 0 < R := by linarith
    have e := div_upper H R R0 U hU (fun y hy => hsub hy.2) (RP v W) (RQ k v W)
      (RP_cd hU hv hW) (RQ_cd hU k hv hW) (fun y hy => rellich_div hU hv hW hH hWH y hy)
    have e' : fR R = ∫ ψ in (0:ℝ)..Real.pi, (Real.cos ψ • RP v W (arc H R ψ) +
        Real.sin ψ • RQ k v W (arc H R ψ)) * R := e
    set J := ∫ ψ in (0:ℝ)..Real.pi, 2 * k ^ 2 * Real.sin ψ * ‖v (arc H R ψ)‖ ^ 2 * R with hJ
    have sCont : ContinuousOn (fun ψ => 2 * k ^ 2 * Real.sin ψ * ‖v (arc H R ψ)‖ ^ 2 * R) (Set.uIcc 0 Real.pi) :=
      ((continuousOn_const.mul Real.continuous_sin.continuousOn).mul ((nC R R0.le).pow 2)).mul continuousOn_const
    have sInt := sCont.intervalIntegrable (μ := volume)
    have i1 : IntervalIntegrable (fun ψ => (Real.cos ψ • RP v W (arc H R ψ) +
        Real.sin ψ • RQ k v W (arc H R ψ)) * R) volume 0 Real.pi := by
      have h1 := (RP_cd hU hv hW).continuousOn
      have h2 := (RQ_cd hU k hv hW).continuousOn
      refine ContinuousOn.intervalIntegrable ?_
      have c1 := h1.comp (arc_cont H R).continuousOn (mapsArc R R0.le)
      have c2 := h2.comp (arc_cont H R).continuousOn (mapsArc R R0.le)
      exact (((Real.continuous_cos.continuousOn.smul c1).add (Real.continuous_sin.continuousOn.smul c2)).mul
        continuousOn_const)
    have i2 : IntervalIntegrable (fun ψ => ((2 * k ^ 2 * Real.sin ψ * ‖v (arc H R ψ)‖ ^ 2 * R : ℝ) : ℂ))
        volume 0 Real.pi := (Complex.continuous_ofReal.comp_continuousOn sCont).intervalIntegrable
    have hdiff : ‖fR R - (J : ℂ)‖ ≤ Real.pi * (4 * (2 * k + 1) * C ^ 2 / R) := by
      rw [e', hJ, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_sub i1 i2]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi)
        (C := 4 * (2 * k + 1) * C ^ 2 / R) (f := fun ψ => (Real.cos ψ • RP v W (arc H R ψ) +
          Real.sin ψ • RQ k v W (arc H R ψ)) * R -
            ((2 * k ^ 2 * Real.sin ψ * ‖v (arc H R ψ)‖ ^ 2 * R : ℝ) : ℂ)) (fun ψ hψ => by
          rw [Set.uIoc_of_le Real.pi_pos.le] at hψ
          exact (pt_est hk hU hsub hv hC hS R hR ψ ⟨hψ.1.le, hψ.2⟩).2)
      rw [sub_zero, abs_of_pos Real.pi_pos] at this
      refine this.trans (le_of_eq ?_); ring
    have hJA : J ≤ 2 * k ^ 2 * A R := by
      rw [hJ, hA, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on Real.pi_pos.le sInt ((vsqInt R R0.le).const_mul _)
      intro ψ _
      have hs := Real.sin_le_one ψ
      have : 0 ≤ ‖v (arc H R ψ)‖ ^ 2 * R := by positivity
      calc 2 * k ^ 2 * Real.sin ψ * ‖v (arc H R ψ)‖ ^ 2 * R
          = 2 * k ^ 2 * (Real.sin ψ * (‖v (arc H R ψ)‖ ^ 2 * R)) := by ring
        _ ≤ 2 * k ^ 2 * (1 * (‖v (arc H R ψ)‖ ^ 2 * R)) := by gcongr
        _ = 2 * k ^ 2 * (‖v (arc H R ψ)‖ ^ 2 * R) := by ring
    have hre : (fR R).re ≤ J + ‖fR R - (J : ℂ)‖ := by
      have := Complex.re_le_norm (fR R - (J : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re] at this
      linarith
    linarith
  -- limits of the flat integrals
  set Z := ∫ t, conj (v (pt t H)) * fderiv ℝ v (pt t H) (pt 0 1) with hZ
  have GFline : ∀ t : ℝ, GF v W (pt 0 1) (pt t H) =
      conj (conj (v (pt t H)) * fderiv ℝ v (pt t H) (pt 0 1)) -
        conj (v (pt t H)) * fderiv ℝ v (pt t H) (pt 0 1) := by
    intro t; simp only [GF, hWdef]; rw [fderiv_conj (dvl t)]; simp [map_mul]
  have hI1c : Integrable fun t : ℝ => conj (conj (v (pt t H)) * fderiv ℝ v (pt t H) (pt 0 1)) :=
    (Complex.conjCLE.toContinuousLinearMap).integrable_comp hI1
  have limG : Tendsto fG atTop (𝓝 (conj Z - Z)) := by
    have hint : Integrable fun t : ℝ => GF v W (pt 0 1) (pt t H) := by
      simp_rw [GFline]; exact hI1c.sub hI1
    have := intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
    have e : (∫ t, GF v W (pt 0 1) (pt t H)) = conj Z - Z := by
      simp_rw [GFline]; rw [integral_sub hI1c hI1, integral_conj]
    rw [e] at this; exact this
  set q : ℝ → ℝ := fun t => ‖fderiv ℝ v (pt t H) (pt 0 1)‖ ^ 2 -
      ‖fderiv ℝ v (pt t H) (pt 1 0)‖ ^ 2 + k ^ 2 * ‖v (pt t H)‖ ^ 2 with hq
  have RQline : ∀ t : ℝ, RQ k v W (pt t H) = ((q t : ℝ) : ℂ) := by
    intro t; simp only [RQ, hWdef, hq]; rw [fderiv_conj (dvl t), fderiv_conj (dvl t),
      conj_mul_self, conj_mul_self, conj_mul_self]; push_cast; ring
  have limR : Tendsto fR atTop (𝓝 ((∫ t, q t : ℝ) : ℂ)) := by
    have hint : Integrable fun t : ℝ => RQ k v W (pt t H) := by
      simp_rw [RQline]; exact hI2.ofReal
    have := intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
    have e : (∫ t, RQ k v W (pt t H)) = ((∫ t, q t : ℝ) : ℂ) := by
      simp_rw [RQline]; exact integral_ofReal
    rw [e] at this; exact this
  -- error tends to zero
  have err0 : Tendsto (fun R => fG R - (-2 * Complex.I * k * ((A R : ℝ) : ℂ))) atTop (𝓝 0) := by
    have hb : Tendsto (fun R : ℝ => Real.pi * (4 * C ^ 2 / R)) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := 4 * C ^ 2)).div_atTop tendsto_id
      simpa using this.const_mul Real.pi
    exact squeeze_zero_norm' (eventually_atTop.2 ⟨1, fun R hR => estG R hR⟩) hb
  have limA : Tendsto A atTop (𝓝 (Z.im / k)) := by
    have h1 := (Complex.continuous_im.tendsto _).comp (err0.sub limG)
    have h2 := h1.div_const (2 * k)
    have e : (Complex.im (0 - (conj Z - Z))) / (2 * k) = Z.im / k := by
      simp [Complex.conj_im]; field_simp; ring
    rw [e] at h2
    refine h2.congr' (Eventually.of_forall fun R => ?_)
    simp only [Function.comp, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    simp
    field_simp
  refine ⟨?_, ?_⟩
  · have : 0 ≤ Z.im / k := ge_of_tendsto limA (eventually_atTop.2 ⟨0, fun R hR => A0 R hR⟩)
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => by linarith [h.2])
  · have hl := (Complex.continuous_re.tendsto _).comp limR
    simp only [Complex.ofReal_re] at hl
    have hr : Tendsto (fun R => 2 * k ^ 2 * A R + Real.pi * (4 * (2 * k + 1) * C ^ 2 / R)) atTop
        (𝓝 (2 * k ^ 2 * (Z.im / k) + 0)) := by
      refine (limA.const_mul _).add ?_
      have := (tendsto_const_nhds (x := 4 * (2 * k + 1) * C ^ 2)).div_atTop tendsto_id
      simpa using this.const_mul Real.pi
    have := le_of_tendsto_of_tendsto hl hr (eventually_atTop.2 ⟨1, fun R hR => estR R hR⟩)
    have e : 2 * k ^ 2 * (Z.im / k) + 0 = 2 * k * Z.im := by rw [add_zero]; field_simp
    rw [e] at this; exact this

end RLM

end





section

open MeasureTheory
open RoughSurfaceScattering
open scoped ContDiff

attribute [local instance] instNACG_CLM2'

namespace LPG

attribute [local instance] instBS2



variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]






lemma integrable_wt (s : ℝ) : Integrable (wt s) volume := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2)
    (by simp; norm_num)
  have h2 := h.comp_sub_right s
  refine h2.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [wt, Real.norm_eq_abs, abs_sub_comm t s]







end LPG

end

section

open MeasureTheory Filter Topology
open RoughSurfaceScattering

attribute [local instance] instNACG_CLM2R

attribute [local instance] instBS2R

namespace RLM







lemma inner_pt (z : R2) (a b : ℝ) : inner ℝ z (pt a b) = z 0 * a + z 1 * b := by
  simp [pt, PiLp.inner_apply, Fin.sum_univ_two]; ring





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

lemma ind_int (A : ℝ) : Integrable ((Set.Icc (-A) A).indicator (fun _ => (1:ℝ))) volume :=
  (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc

lemma ind_integral (A : ℝ) (hA : 0 ≤ A) :
    ∫ t, (Set.Icc (-A) A).indicator (fun _ => (1:ℝ)) t = 2 * A := by
  rw [integral_indicator measurableSet_Icc]
  simp; rw [max_eq_left (by linarith)]; ring




lemma norm_pt_le (a b : ℝ) : ‖(pt a b : R2)‖ ≤ |a| + |b| := by
  have : (pt a b : R2) = a • pt 1 0 + b • pt 0 1 := by ext i; fin_cases i <;> simp [pt]
  rw [this]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h1 : ‖(pt 1 0 : R2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [pt, Fin.sum_univ_two]
  have h2 : ‖(pt 0 1 : R2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [pt, Fin.sum_univ_two]
  rw [h1, h2]; simp











lemma int_decay (g : ℝ → ℂ) (hg : Continuous g) (c : ℝ)
    (hb : ∀ t, ‖g t‖ ≤ c * (1 + |t|) ^ (-(3/2:ℝ))) : Integrable g := by
  refine Integrable.mono' ((LPG.integrable_wt 0).const_mul c) hg.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  have : LPG.wt 0 t = (1 + |t|) ^ (-(3/2:ℝ)) := by simp [LPG.wt, abs_neg]
  rw [this]; exact hb t

lemma w_le (t : ℝ) : (1 + |t|) ^ (-(3/2:ℝ)) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t]) (by norm_num)

lemma unit_e (a b : ℝ) (ha : |a| + |b| ≤ 1) : ‖(pt a b : R2)‖ ≤ 1 := (norm_pt_le a b).trans ha


end RLM

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM


lemma pt_dec (x y : ℝ) : (pt x y : R2) = x • pt 1 0 + y • pt 0 1 := by
  ext i; fin_cases i <;> simp [pt]








end RLM

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM

lemma f_le_fsup (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (s : ℝ) : f s ≤ fsup f := by
  obtain ⟨C, hC⟩ := hf.2.2.1
  exact le_ciSup ⟨C, by rintro _ ⟨t, rfl⟩; exact (le_abs_self _).trans (hC t)⟩ s


lemma pt0 (s y : ℝ) : (pt s y : R2) 0 = s := by simp [pt]
lemma pt1 (s y : ℝ) : (pt s y : R2) 1 = y := by simp [pt]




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



















end RLM

end







section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM

lemma phi_shift (k : ℝ) (y x : R2) : Phi k y x = Phi k (y - x) 0 := by unfold Phi; simp







end RLM

end



section

open MeasureTheory Filter Topology Set ENNReal

namespace RLG


lemma kp_nonneg (u : ℝ) : 0 ≤ kp u := by unfold kp; positivity
lemma rh_nonneg (u : ℝ) : 0 ≤ rh u := by unfold rh; positivity
lemma kp_neg (u : ℝ) : kp (-u) = kp u := by simp [kp]
lemma Ke_neg (u : ℝ) : Ke (-u) = Ke u := by simp [Ke, kp_neg]

lemma kp_cont : Continuous kp :=
  (continuous_const.add continuous_abs).rpow_const fun x =>
    Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (abs_nonneg x)))
lemma Ke_meas : Measurable Ke := ENNReal.measurable_ofReal.comp kp_cont.measurable




/-- `∫_d^∞ (1+u)^{-3/2} du = 2 (1+d)^{-1/2}` -/
lemma tail_real (d : ℝ) (hd : 0 ≤ d) :
    IntegrableOn kp (Ioi d) ∧ ∫ u in Ioi d, kp u = 2 * rh d := by
  set g : ℝ → ℝ := fun u => -2 * (1 + u) ^ (-(1/2:ℝ))
  have hder : ∀ x ∈ Ici d, HasDerivAt g (kp x) x := fun x hx => by
    have hx0 : 0 ≤ x := le_trans hd hx
    have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 x := (hasDerivAt_id x).const_add 1
    have h2 := (h1.rpow_const (p := -(1/2:ℝ)) (Or.inl (by linarith))).const_mul (-2)
    have e : kp x = -2 * (1 * -(1/2:ℝ) * (1 + x) ^ (-(1/2:ℝ) - 1)) := by
      simp only [kp, abs_of_nonneg hx0]
      rw [show -(1/2:ℝ) - 1 = -(3/2) by norm_num]; ring
    rw [e]; exact h2
  have hpos : ∀ x ∈ Ioi d, 0 ≤ kp x := fun x _ => kp_nonneg x
  have hlim : Tendsto g atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    simpa [g] using this.const_mul (-2)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hder hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hder hpos hlim]
  simp only [g, rh, abs_of_nonneg hd]; ring

lemma tail_l (d : ℝ) (hd : 0 ≤ d) : ∫⁻ u in Ici d, Ke u = ENNReal.ofReal (2 * rh d) := by
  obtain ⟨hi, he⟩ := tail_real d hd
  rw [← setLIntegral_congr Ioi_ae_eq_Ici, ← he]
  exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun u => kp_nonneg u)).symm

/-- two-sided tail -/
lemma tail2 (d : ℝ) (hd : 0 ≤ d) :
    ∫⁻ u, {u : ℝ | d ≤ |u|}.indicator Ke u ≤ ENNReal.ofReal (4 * rh d) := by
  have hpt : ∀ u, {u : ℝ | d ≤ |u|}.indicator Ke u ≤
      (Ici d).indicator Ke u + (Ici d).indicator Ke (-u) := fun u => by
    by_cases hu : d ≤ |u|
    · rw [indicator_of_mem (show u ∈ {u : ℝ | d ≤ |u|} from hu)]
      rcases le_total 0 u with h | h
      · rw [abs_of_nonneg h] at hu
        rw [indicator_of_mem (show u ∈ Ici d from hu)]; exact le_self_add
      · rw [abs_of_nonpos h] at hu
        rw [indicator_of_mem (show -u ∈ Ici d from hu), Ke_neg]; exact le_add_self
    · rw [indicator_of_notMem (show u ∉ {u : ℝ | d ≤ |u|} from hu)]; exact bot_le
  have mi : Measurable ((Ici d).indicator Ke) := Ke_meas.indicator measurableSet_Ici
  calc _ ≤ ∫⁻ u, ((Ici d).indicator Ke u + (Ici d).indicator Ke (-u)) := lintegral_mono hpt
    _ = (∫⁻ u, (Ici d).indicator Ke u) + ∫⁻ u, (Ici d).indicator Ke (-u) := lintegral_add_left mi _
    _ = ENNReal.ofReal (2 * rh d) + ENNReal.ofReal (2 * rh d) := by
        rw [lintegral_neg_eq_self (fun u => (Ici d).indicator Ke u), lintegral_indicator measurableSet_Ici,
          tail_l d hd]
    _ = ENNReal.ofReal (4 * rh d) := by
        rw [← ENNReal.ofReal_add (by have := rh_nonneg d; positivity) (by have := rh_nonneg d; positivity)]
        ring_nf



lemma Ke_tot : ∫⁻ u, Ke u ≤ ENNReal.ofReal 4 := by
  have := tail2 0 le_rfl
  have hs : {u : ℝ | (0:ℝ) ≤ |u|} = univ := eq_univ_of_forall fun u => abs_nonneg u
  rw [hs, indicator_univ] at this
  simpa [rh] using this











end RLG

end







section

open MeasureTheory Filter Topology Set ENNReal

namespace RLG


lemma kp_int (s : ℝ) : Integrable (fun t => kp (s - t)) := by
  refine ⟨(kp_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => kp_nonneg _)]
  have : ∫⁻ t, ENNReal.ofReal (kp (s - t)) = ∫⁻ t, Ke (s - t) := rfl
  rw [this, lintegral_sub_left_eq_self (fun u => Ke u) s]
  exact lt_of_le_of_lt Ke_tot ENNReal.ofReal_lt_top



end RLG

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering

namespace RLN




lemma cont_pt2 : Continuous (fun q : ℝ × ℝ => (pt q.1 q.2 : R2)) := by
  have : (fun q : ℝ × ℝ => (pt q.1 q.2 : R2)) = fun q => q.1 • pt 1 0 + q.2 • pt 0 1 := by
    funext q; ext i; fin_cases i <;> simp [pt]
  rw [this]; fun_prop







end RLN

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering

attribute [local instance] instNACG_CLM2n

namespace RLN

attribute [local instance] instBS2n


lemma rf_eq (c0 : ℝ) (y : R2) : rf c0 y = pt (y 0) (2 * c0 - y 1) := by
  ext i; fin_cases i <;> simp [rf, pt]


lemma sub_pt (x : R2) (a b : ℝ) : x - pt a b = pt (x 0 - a) (x 1 - b) := by
  ext i; fin_cases i <;> simp [pt]







lemma kp_shift (u u' r : ℝ) (hr : 0 ≤ r) (h : |u - u'| ≤ r) :
    RLG.kp u ≤ (1 + r) ^ (3/2:ℝ) * RLG.kp u' := by
  unfold RLG.kp
  have h1 : 1 + |u'| ≤ (1 + |u|) * (1 + r) := by
    have : |u'| ≤ |u| + r := by
      have := abs_sub_abs_le_abs_sub u' u; rw [abs_sub_comm] at this; linarith
    nlinarith [abs_nonneg u]
  have hp : 0 < 1 + |u| := by positivity
  calc (1 + |u|) ^ (-(3/2:ℝ)) = (1 + r) ^ (3/2:ℝ) * ((1 + |u|) * (1 + r)) ^ (-(3/2:ℝ)) := by
        rw [Real.mul_rpow hp.le (by positivity), ← mul_assoc, mul_comm ((1 + r) ^ _), mul_assoc,
          ← Real.rpow_add (by positivity)]
        norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num))
        (by positivity)



lemma gpt_cont (f : ℝ → ℝ) (hf : Continuous f) : Continuous (gpt f) :=
  cont_pt2.comp (continuous_id.prodMk hf)

lemma rf_gpt (c0 : ℝ) (f : ℝ → ℝ) (s : ℝ) : rf c0 (gpt f s) = pt s (2 * c0 - f s) := by
  rw [rf_eq]; simp [gpt, pt]






section VF
variable (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hf : Continuous f) (lo hi c0 a b : ℝ)
  (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo) (ha : hi < a)
  (c : ℝ → ℂ) (hc : AEStronglyMeasurable c volume) (Mc : ℝ) (hMc : ∀ s, ‖c s‖ ≤ Mc)


lemma P0_phi (y x : R2) : P0 k (x - y) = Phi k x y := by
  rw [RLM.phi_shift k x y]; rfl



end VF

end RLN

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate


namespace RLN

attribute [local instance] instNACG_CLM2n3






lemma ker_line (A : ℝ) (hA : 0 ≤ A) (c : ℝ → ℂ) (M : ℝ)
    (hcs : ∀ s, ‖c s‖ ≤ M * (Icc (-A) A).indicator (fun _ => (1:ℝ)) s) (t : ℝ) :
    ∫ s, RLG.kp (t - s) * ‖c s‖ ≤ (M * (1 + A) ^ (3/2:ℝ) * (2 * A)) * (1 + |t|) ^ (-(3/2:ℝ)) := by
  have M0 : 0 ≤ M := by
    by_contra hM; push Not at hM
    have := (norm_nonneg _).trans (hcs 0)
    have : (Icc (-A) A).indicator (fun _ => (1:ℝ)) 0 = 1 := indicator_of_mem (show (0:ℝ) ∈ Icc (-A) A from ⟨by linarith, hA⟩) _
    nlinarith
  have b : ∀ s, RLG.kp (t - s) * ‖c s‖ ≤
      (M * (1 + A) ^ (3/2:ℝ) * RLG.kp t) * (Icc (-A) A).indicator (fun _ => (1:ℝ)) s := fun s => by
    by_cases hs : s ∈ Icc (-A) A
    · have k1 := kp_shift (t - s) t A hA (by rw [sub_sub_cancel_left, abs_neg, abs_le]; exact ⟨hs.1, hs.2⟩)
      have hc := hcs s; rw [indicator_of_mem hs, mul_one] at hc ⊢
      have : 0 ≤ RLG.kp (t - s) := by unfold RLG.kp; positivity
      calc _ ≤ ((1 + A) ^ (3/2:ℝ) * RLG.kp t) * M := mul_le_mul k1 hc (norm_nonneg _) (by unfold RLG.kp; positivity)
        _ = _ := by ring
    · have hc := hcs s; rw [indicator_of_notMem hs, mul_zero] at hc ⊢
      rw [norm_le_zero_iff.mp hc, norm_zero, mul_zero]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun s => by unfold RLG.kp; positivity)
    ((RLM.ind_int A).const_mul _) (Eventually.of_forall b)).trans (le_of_eq ?_)
  rw [integral_const_mul, RLM.ind_integral A hA]; unfold RLG.kp; ring


theorem V_lemma31 (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hf : Continuous f) (lo hi c0 H : ℝ)
    (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo) (ha : hi < H)
    (A : ℝ) (hA : 0 ≤ A) (φ : ℝ → ℂ) (hφ : AEStronglyMeasurable φ volume) (M : ℝ)
    (hM : ∀ s, ‖φ s‖ ≤ M) :
    let v := V k c0 f ((Icc (-A) A).indicator φ)
    0 ≤ (∫ t, conj (v (pt t H)) * fderiv ℝ v (pt t H) (pt 0 1)).im ∧
    (∫ t, (‖fderiv ℝ v (pt t H) (pt 0 1)‖ ^ 2 -
      ‖fderiv ℝ v (pt t H) (pt 1 0)‖ ^ 2 + k ^ 2 * ‖v (pt t H)‖ ^ 2)) ≤
      2 * k * (∫ t, conj (v (pt t H)) * fderiv ℝ v (pt t H) (pt 0 1)).im := by
  intro v
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set c := (Icc (-A) A).indicator φ with hcdef
  have hc : AEStronglyMeasurable c volume := hφ.indicator measurableSet_Icc
  have hMc : ∀ s, ‖c s‖ ≤ M := fun s => by
    by_cases hs : s ∈ Icc (-A) A
    · rw [hcdef, indicator_of_mem hs]; exact hM s
    · rw [hcdef, indicator_of_notMem hs, norm_zero]; exact M0
  set a := (hi + H) / 2
  set U : Set R2 := {x | a < x 1}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hsub : {y : R2 | H ≤ y 1} ⊆ U := fun y hy => by
    simp only [Set.mem_setOf_eq, U, a] at hy ⊢; linarith
  have band : ∀ x ∈ U, {y : R2 | a < y 1 ∧ y 1 < x 1 + 1} ∈ nhds x := fun x hx =>
    (IsOpen.inter (isOpen_lt continuous_const (by fun_prop : Continuous fun y : R2 => y 1))
      (isOpen_lt (by fun_prop : Continuous fun y : R2 => y 1) continuous_const)).mem_nhds
      (show x ∈ {y : R2 | a < y 1} ∩ {y : R2 | y 1 < x 1 + 1} from ⟨hx, by simp⟩)
  have hv : ContDiffOn ℝ 2 v U := fun x hx =>
    ((V_cd k hk f hf lo hi c0 a (x 1 + 1) hlo hhi hc0 (by simp only [a]; linarith) c hc M hMc).contDiffAt
      (band x hx)).contDiffWithinAt
  have hHe : IsHelmholtzOn U k v := fun x hx =>
    V_helm k hk f hf lo hi c0 a (x 1 + 1) hlo hhi hc0 (by simp only [a]; linarith) c hc M hMc x
      ⟨hx, by linarith⟩
  obtain ⟨C, hC, hS⟩ := V_somm k hk f hf lo hi c0 H hlo hhi hc0 ha A hA φ hφ M hM
  obtain ⟨D, hD, hL⟩ := V_line k hk f hf lo hi c0 H hlo hhi hc0 ha A hA φ hφ M hM
  have e10 : ‖(pt 1 0 : R2)‖ ≤ 1 := RLM.unit_e 1 0 (by norm_num)
  have e01 : ‖(pt 0 1 : R2)‖ ≤ 1 := RLM.unit_e 0 1 (by norm_num)
  have hline : ∀ t : ℝ, pt t H ∈ U := fun t => hsub (by simp [pt])
  have cv : Continuous fun t : ℝ => v (pt t H) :=
    hv.continuousOn.comp_continuous (RLM.line_cont' H) hline
  have cdv : ContinuousOn (fderiv ℝ v) U := hv.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have cd : ∀ e : R2, Continuous fun t : ℝ => fderiv ℝ v (pt t H) e := fun e =>
    (cdv.comp_continuous (RLM.line_cont' H) hline).clm_apply continuous_const
  have W0 : ∀ t : ℝ, 0 ≤ (1 + |t|) ^ (-(3/2:ℝ)) := fun t => by positivity
  have sq_b : ∀ a t : ℝ, 0 ≤ a → a ≤ D * (1 + |t|) ^ (-(3/2:ℝ)) →
      a ^ 2 ≤ D ^ 2 * (1 + |t|) ^ (-(3/2:ℝ)) := by
    intro a t ha hat
    have h1 := RLM.w_le t
    have h2 : a ^ 2 ≤ (D * (1 + |t|) ^ (-(3/2:ℝ))) ^ 2 := pow_le_pow_left₀ ha hat 2
    have h3 : (D * (1 + |t|) ^ (-(3/2:ℝ))) ^ 2 ≤ D ^ 2 * (1 + |t|) ^ (-(3/2:ℝ)) := by
      rw [mul_pow, sq ((1 + |t|) ^ (-(3/2:ℝ)))]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (W0 t) h1) (sq_nonneg _)
    linarith
  refine RLM.lemma31 hk hU hsub hv hHe hC (fun x hx hr => ?_) ?_ ?_
  · obtain ⟨b1, b2⟩ := hS x hx hr
    have i10 : (inner ℝ (‖x - pt 0 H‖⁻¹ • (x - pt 0 H)) (pt 1 0) : ℝ) = x 0 / ‖x - pt 0 H‖ := by
      rw [real_inner_smul_left, RLM.inner_pt]; simp [pt]; ring
    have i01 : (inner ℝ (‖x - pt 0 H‖⁻¹ • (x - pt 0 H)) (pt 0 1) : ℝ) =
        (x 1 - H) / ‖x - pt 0 H‖ := by
      rw [real_inner_smul_left, RLM.inner_pt]; simp [pt]; ring
    refine ⟨b1, ?_, ?_⟩
    · have := b2 _ e10; rwa [i10] at this
    · have := b2 _ e01; rwa [i01] at this
  · refine RLM.int_decay _ ((Complex.continuous_conj.comp cv).mul (cd _)) (D ^ 2) (fun t => ?_)
    obtain ⟨l1, l2⟩ := hL t
    rw [norm_mul, Complex.norm_conj]
    calc ‖v (pt t H)‖ * ‖fderiv ℝ v (pt t H) (pt 0 1)‖
        ≤ (D * (1 + |t|) ^ (-(3/2:ℝ))) * (D * 1) :=
          mul_le_mul l1 ((l2 _ e01).trans (mul_le_mul_of_nonneg_left (RLM.w_le t) hD))
            (norm_nonneg _) (mul_nonneg hD (W0 t))
      _ = D ^ 2 * (1 + |t|) ^ (-(3/2:ℝ)) := by ring
  · have cont : Continuous fun t : ℝ => ((‖fderiv ℝ v (pt t H) (pt 0 1)‖ ^ 2 -
        ‖fderiv ℝ v (pt t H) (pt 1 0)‖ ^ 2 + k ^ 2 * ‖v (pt t H)‖ ^ 2 : ℝ)) := by
      have := (cd (pt 0 1)).norm; have := (cd (pt 1 0)).norm; have := cv.norm
      fun_prop
    refine Integrable.mono' ((LPG.integrable_wt 0).const_mul ((2 + k ^ 2) * D ^ 2))
      cont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have ew : LPG.wt 0 t = (1 + |t|) ^ (-(3/2:ℝ)) := by simp [LPG.wt, abs_neg]
    obtain ⟨l1, l2⟩ := hL t
    have a1 := sq_b _ t (norm_nonneg _) (l2 _ e01)
    have a2 := sq_b _ t (norm_nonneg _) (l2 _ e10)
    have a3 := sq_b _ t (norm_nonneg _) l1
    rw [ew, Real.norm_eq_abs]
    have k2 : 0 ≤ k ^ 2 := sq_nonneg k
    rw [abs_le]; constructor <;> nlinarith [mul_le_mul_of_nonneg_left a3 k2,
      sq_nonneg ‖fderiv ℝ v (pt t H) (pt 0 1)‖, sq_nonneg ‖v (pt t H)‖,
      sq_nonneg ‖fderiv ℝ v (pt t H) (pt 1 0)‖, W0 t, sq_nonneg D]

end RLN

end

section

open MeasureTheory Set Filter ComplexConjugate

namespace RLN

lemma sq_diff (x y : ℂ) : |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ ‖x + y‖ * (‖x‖ + ‖y‖) := by
  have h1 : ‖x‖ - ‖y‖ ≤ ‖x + y‖ := by
    have := norm_sub_norm_le x (-y); rw [norm_neg, sub_neg_eq_add] at this; exact this
  have h2 : ‖y‖ - ‖x‖ ≤ ‖x + y‖ := by
    have := norm_sub_norm_le y (-x); rw [norm_neg, sub_neg_eq_add, add_comm] at this; exact this
  have : ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) := by ring
  rw [this, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖x‖ + ‖y‖)]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, h1⟩) (by positivity)

/-- pointwise comparison of the Rellich quadratic form for `w` (values `a`) and `v` (values `b`),
where `a ≈ -b` -/
lemma pw_Q (k D x y : ℝ) (hD : 0 ≤ D) (hy : 0 ≤ y) (hyx : y ≤ x) (a b : Fin 3 → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ D * x) (hb : ∀ i, ‖b i‖ ≤ D * y) (hab : ∀ i, ‖a i + b i‖ ≤ D * (x - y)) :
    |(‖a 2‖ ^ 2 - ‖a 1‖ ^ 2 + k ^ 2 * ‖a 0‖ ^ 2) - (‖b 2‖ ^ 2 - ‖b 1‖ ^ 2 + k ^ 2 * ‖b 0‖ ^ 2)| ≤
      (2 + k ^ 2) * (2 * D ^ 2) * ((x - y) * x) ∧
    |(conj (a 0) * a 2).im - (conj (b 0) * b 2).im| ≤ 2 * D ^ 2 * ((x - y) * x) := by
  have e : ∀ i, |‖a i‖ ^ 2 - ‖b i‖ ^ 2| ≤ 2 * D ^ 2 * ((x - y) * x) := fun i => by
    refine (sq_diff _ _).trans ?_
    calc ‖a i + b i‖ * (‖a i‖ + ‖b i‖) ≤ (D * (x - y)) * (D * x + D * x) :=
          mul_le_mul (hab i) (add_le_add (ha i) ((hb i).trans (by nlinarith))) (by positivity)
            (by nlinarith [norm_nonneg (a i + b i), hab i])
      _ = _ := by ring
  have k2 : 0 ≤ k ^ 2 := sq_nonneg k
  have hX : 0 ≤ 2 * D ^ 2 * ((x - y) * x) := by
    have := (abs_nonneg _).trans (e 0); exact this
  refine ⟨?_, ?_⟩
  · have e0 := e 0; have e1 := e 1; have e2 := e 2
    rw [abs_le] at e0 e1 e2 ⊢
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left e0.1 k2, mul_le_mul_of_nonneg_left e0.2 k2]
  · have alg : (conj (a 0) * a 2).im - (conj (b 0) * b 2).im =
        (conj (a 0 + b 0) * a 2 - conj (b 0) * (a 2 + b 2)).im := by
      simp only [map_add, Complex.sub_im, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.conj_re, Complex.conj_im]; ring
    rw [alg]
    refine (Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    calc ‖a 0 + b 0‖ * ‖a 2‖ + ‖b 0‖ * ‖a 2 + b 2‖ ≤ (D * (x - y)) * (D * x) + (D * x) * (D * (x - y)) :=
          add_le_add (mul_le_mul (hab 0) (ha 2) (norm_nonneg _) (by nlinarith [norm_nonneg (a 0 + b 0), hab 0]))
            (mul_le_mul ((hb 0).trans (by nlinarith)) (hab 2) (norm_nonneg _) (by nlinarith))
      _ = _ := by ring

/-- integrated core inequality on the line: Rellich form of `w` on `[-A,A]` against the flux of `w`,
plus the two error terms `T1`, `T2` of `lemma32_ginf`. -/
theorem core_ineq (k D A : ℝ) (hk : 0 < k) (hD : 0 ≤ D) (Wa Wf : ℝ → ℝ)
    (hWa : ∀ t, 0 ≤ Wa t) (hWaf : ∀ t, Wa t ≤ Wf t) (a b : ℝ → Fin 3 → ℂ)
    (ha : ∀ t i, ‖a t i‖ ≤ D * Wf t) (hb : ∀ t i, ‖b t i‖ ≤ D * Wa t)
    (hab : ∀ t i, ‖a t i + b t i‖ ≤ D * (Wf t - Wa t))
    (iQb : Integrable fun t => ‖b t 2‖ ^ 2 - ‖b t 1‖ ^ 2 + k ^ 2 * ‖b t 0‖ ^ 2)
    (iJb : Integrable fun t => conj (b t 0) * b t 2)
    (iQa : IntegrableOn (fun t => ‖a t 2‖ ^ 2 - ‖a t 1‖ ^ 2 + k ^ 2 * ‖a t 0‖ ^ 2) (Icc (-A) A))
    (iJa : IntegrableOn (fun t => conj (a t 0) * a t 2) (Icc (-A) A))
    (iT1 : IntegrableOn (fun t => Wa t ^ 2) (Icc (-A) A)ᶜ)
    (iT2 : IntegrableOn (fun t => (Wf t - Wa t) * Wf t) (Icc (-A) A))
    (hL : ∫ t, (‖b t 2‖ ^ 2 - ‖b t 1‖ ^ 2 + k ^ 2 * ‖b t 0‖ ^ 2) ≤
      2 * k * (∫ t, conj (b t 0) * b t 2).im) :
    ∫ t in Icc (-A) A, (‖a t 2‖ ^ 2 - ‖a t 1‖ ^ 2 + k ^ 2 * ‖a t 0‖ ^ 2) ≤
      2 * k * (∫ t in Icc (-A) A, conj (a t 0) * a t 2).im +
      (2 * (2 + k ^ 2 + 2 * k) * D ^ 2) * (∫ t in (Icc (-A) A)ᶜ, Wa t ^ 2) +
      (2 * (2 + k ^ 2 + 2 * k) * D ^ 2) * (∫ t in Icc (-A) A, (Wf t - Wa t) * Wf t) := by
  set S := Icc (-A) A
  set Qa := fun t => ‖a t 2‖ ^ 2 - ‖a t 1‖ ^ 2 + k ^ 2 * ‖a t 0‖ ^ 2
  set Qb := fun t => ‖b t 2‖ ^ 2 - ‖b t 1‖ ^ 2 + k ^ 2 * ‖b t 0‖ ^ 2
  set X := fun t => (Wf t - Wa t) * Wf t
  have k2 : 0 ≤ k ^ 2 := sq_nonneg k
  have pw := fun t => pw_Q k D (Wf t) (Wa t) hD (hWa t) (hWaf t) (a t) (b t) (ha t) (hb t) (hab t)
  have T1n : 0 ≤ ∫ t in Sᶜ, Wa t ^ 2 := setIntegral_nonneg_of_ae (Eventually.of_forall fun t => sq_nonneg _)
    |>.trans_eq rfl
  -- step 1
  have s1 : ∫ t in S, Qa t ≤ (∫ t in S, Qb t) + (2 + k ^ 2) * (2 * D ^ 2) * ∫ t in S, X t := by
    have := integral_mono (μ := volume.restrict S) (f := Qa)
      (g := fun t => Qb t + (2 + k ^ 2) * (2 * D ^ 2) * X t) iQa
      (by exact iQb.integrableOn.add (iT2.const_mul ((2 + k ^ 2) * (2 * D ^ 2))))
      fun t => by have := (abs_le.mp (pw t).1).2; simp only [Qa, Qb, X] at this ⊢; linarith
    rwa [integral_add iQb.integrableOn (iT2.const_mul _), integral_const_mul] at this
  -- step 2
  have s2 := integral_add_compl measurableSet_Icc iQb (s := S)
  have s3 : -∫ t in Sᶜ, Qb t ≤ (2 + k ^ 2) * D ^ 2 * ∫ t in Sᶜ, Wa t ^ 2 := by
    rw [← integral_neg, ← integral_const_mul]
    refine integral_mono iQb.integrableOn.neg (iT1.const_mul _) fun t => ?_
    have b0 := hb t 0; have b1 := hb t 1; have b2 := hb t 2
    have q1 : ‖b t 1‖ ^ 2 ≤ (D * Wa t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) b1 2
    simp only [Qb]
    nlinarith [sq_nonneg ‖b t 2‖, mul_nonneg k2 (sq_nonneg ‖b t 0‖)]
  -- step 3: flux
  have iJbr : Integrable fun t => (conj (b t 0) * b t 2).im := iJb.im
  have j1 : (∫ t, conj (b t 0) * b t 2).im = ∫ t, (conj (b t 0) * b t 2).im := (integral_im iJb).symm
  have j2 := integral_add_compl measurableSet_Icc iJbr (s := S)
  have j3 : ∫ t in Sᶜ, (conj (b t 0) * b t 2).im ≤ D ^ 2 * ∫ t in Sᶜ, Wa t ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono iJbr.integrableOn (iT1.const_mul _) fun t => ?_
    refine (Complex.im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    calc ‖b t 0‖ * ‖b t 2‖ ≤ (D * Wa t) * (D * Wa t) :=
          mul_le_mul (hb t 0) (hb t 2) (norm_nonneg _) (by have := hWa t; positivity)
      _ = _ := by ring
  have j4 : ∫ t in S, (conj (b t 0) * b t 2).im ≤
      (∫ t in S, conj (a t 0) * a t 2).im + 2 * D ^ 2 * ∫ t in S, X t := by
    have e : (∫ t in S, conj (a t 0) * a t 2).im = ∫ t in S, (conj (a t 0) * a t 2).im :=
      (integral_im iJa).symm
    rw [e]
    have iJar : IntegrableOn (fun t => (conj (a t 0) * a t 2).im) S := iJa.im
    have := integral_mono (μ := volume.restrict S) (f := fun t => (conj (b t 0) * b t 2).im)
      (g := fun t => (conj (a t 0) * a t 2).im + 2 * D ^ 2 * X t) iJbr.integrableOn
      (by exact iJar.add (iT2.const_mul (2 * D ^ 2))) fun t => by have := (abs_le.mp (pw t).2).1; simp only [X] at this ⊢; linarith
    rwa [integral_add iJar (iT2.const_mul _), integral_const_mul] at this
  have T2n : 0 ≤ ∫ t in S, X t := setIntegral_nonneg measurableSet_Icc fun t _ => by
    simp only [X]; have := hWaf t; have := hWa t; nlinarith
  have kD : 0 ≤ k * D ^ 2 := by positivity
  have kk : 0 ≤ k ^ 2 * D ^ 2 := by positivity
  rw [j1, ← j2] at hL
  simp only [Qa, Qb, X] at s1 s2 s3 hL T2n j4 ⊢
  have c0 : 0 ≤ (2 + k ^ 2 + 2 * k) * D ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left j3 hk.le, mul_le_mul_of_nonneg_left j4 hk.le,
    mul_nonneg c0 T1n]

end RLN

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLN

lemma conv_cont (g : ℝ → ℝ) (hg : AEStronglyMeasurable g volume) (M : ℝ) (hM : ∀ s, |g s| ≤ M) :
    Continuous fun t => ∫ s, RLG.kp (t - s) * g s := by
  rw [continuous_iff_continuousAt]; intro t0
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine continuousAt_of_dominated (bound := fun s => ((1 + 1) ^ (3/2:ℝ) * RLG.kp (t0 - s)) * M)
    (Eventually.of_forall fun t =>
      ((RLG.kp_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hg)) ?_
    (((RLG.kp_int t0).const_mul _).mul_const _) (ae_of_all _ fun s =>
      ((RLG.kp_cont.comp (continuous_id.sub continuous_const)).mul continuous_const).continuousAt)
  filter_upwards [Metric.ball_mem_nhds t0 one_pos] with t ht
  refine ae_of_all _ fun s => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (RLG.kp_nonneg _)]
  have hts : |(t - s) - (t0 - s)| ≤ 1 := by
    rw [sub_sub_sub_cancel_right]; exact (Metric.mem_ball.mp ht).le
  exact mul_le_mul (kp_shift _ _ 1 zero_le_one hts) (hM s) (abs_nonneg _) (by
    have := RLG.kp_nonneg (t0 - s); positivity)


/-- kernel integral of a truncated density -/
lemma ker_ind (φ : ℝ → ℂ) (A t : ℝ) :
    ∫ s, RLG.kp (t - s) * ‖(Icc (-A) A).indicator φ s‖ =
      ∫ s in Icc (-A) A, (1 + |t - s|) ^ (-(3 / 2 : ℝ)) * ‖φ s‖ := by
  rw [← integral_indicator measurableSet_Icc]
  congr 1; ext s
  by_cases hs : s ∈ Icc (-A) A
  · rw [indicator_of_mem hs, indicator_of_mem hs]; rfl
  · rw [indicator_of_notMem hs, indicator_of_notMem hs, norm_zero, mul_zero]

lemma ker_compl (φ : ℝ → ℂ) (hφ : AEStronglyMeasurable φ volume) (M : ℝ) (hM : ∀ s, ‖φ s‖ ≤ M)
    (A t : ℝ) :
    ∫ s, RLG.kp (t - s) * ‖φ s - (Icc (-A) A).indicator φ s‖ =
      (∫ s, (1 + |t - s|) ^ (-(3 / 2 : ℝ)) * ‖φ s‖) -
        ∫ s in Icc (-A) A, (1 + |t - s|) ^ (-(3 / 2 : ℝ)) * ‖φ s‖ := by
  have i1 : Integrable fun s => RLG.kp (t - s) * ‖φ s‖ :=
    (RLG.kp_int t).mul_bdd hφ.norm (c := M) (Eventually.of_forall fun s => by
      rw [norm_norm]; exact hM s)
  have i2 : Integrable fun s => RLG.kp (t - s) * ‖(Icc (-A) A).indicator φ s‖ :=
    (RLG.kp_int t).mul_bdd (hφ.indicator measurableSet_Icc).norm (c := M)
      (Eventually.of_forall fun s => by
        rw [norm_norm]; by_cases hs : s ∈ Icc (-A) A
        · rw [indicator_of_mem hs]; exact hM s
        · rw [indicator_of_notMem hs, norm_zero]; exact (norm_nonneg _).trans (hM 0))
  rw [← ker_ind, show (fun s => (1 + |t - s|) ^ (-(3 / 2 : ℝ)) * ‖φ s‖) = fun s => RLG.kp (t - s) * ‖φ s‖ from rfl, ← integral_sub i1 i2]
  congr 1; ext s
  by_cases hs : s ∈ Icc (-A) A
  · rw [indicator_of_mem hs, sub_self, norm_zero]; ring
  · rw [indicator_of_notMem hs, sub_zero, norm_zero]; ring




/-- **Main line inequality** (Dirichlet version of (3.14)–(3.16)): if `w = -V φ` above `H0`,
then on `Γ_L` the Rellich form of `w` over `[-A,A]` is bounded by the flux plus the error terms of
`lemma32_ginf`, with a constant independent of `A`. -/
theorem line_ineq (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hf : Continuous f) (lo hi c0 H0 L : ℝ)
    (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo) (h1 : hi < H0) (h2 : H0 < L)
    (φ : ℝ → ℂ) (hφ : AEStronglyMeasurable φ volume) (M : ℝ) (hM : ∀ s, ‖φ s‖ ≤ M)
    (w : R2 → ℂ) (hw : ∀ x : R2, H0 < x 1 → w x = -V k c0 f φ x) :
    ∃ C, 0 ≤ C ∧ ∀ A, 0 ≤ A →
      ∫ t in Icc (-A) A, (‖fderiv ℝ w (pt t L) (pt 0 1)‖ ^ 2 - ‖fderiv ℝ w (pt t L) (pt 1 0)‖ ^ 2 +
        k ^ 2 * ‖w (pt t L)‖ ^ 2) ≤
      2 * k * (∫ t in Icc (-A) A, conj (w (pt t L)) * fderiv ℝ w (pt t L) (pt 0 1)).im +
      C * (∫ s in (Icc (-A) A)ᶜ,
          (∫ t in Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖φ t‖) ^ 2) +
      C * (∫ s in Icc (-A) A,
          ((∫ t, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖φ t‖) -
            ∫ t in Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖φ t‖) *
          ∫ t, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖φ t‖) := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hiL : hi < L := by linarith
  obtain ⟨D, hD, hK⟩ := V_ptb k hk f hf lo hi c0 L hlo hhi hc0 hiL
  refine ⟨2 * (2 + k ^ 2 + 2 * k) * D ^ 2, by positivity, fun A hA => ?_⟩
  set c := (Icc (-A) A).indicator φ with hcdef
  have hc : AEStronglyMeasurable c volume := hφ.indicator measurableSet_Icc
  have hcs : ∀ s, ‖c s‖ ≤ M * (Icc (-A) A).indicator (fun _ => (1:ℝ)) s := fun s => by
    by_cases hs : s ∈ Icc (-A) A
    · rw [hcdef, indicator_of_mem hs, indicator_of_mem hs, mul_one]; exact hM s
    · rw [hcdef, indicator_of_notMem hs, indicator_of_notMem hs, norm_zero, mul_zero]
  have hMc : ∀ s, ‖c s‖ ≤ M := fun s => by
    by_cases hs : s ∈ Icc (-A) A
    · rw [hcdef, indicator_of_mem hs]; exact hM s
    · rw [hcdef, indicator_of_notMem hs, norm_zero]; exact M0
  have hd : AEStronglyMeasurable (φ - c) volume := hφ.sub hc
  have hMd : ∀ s, ‖(φ - c) s‖ ≤ M + M := fun s => (norm_sub_le _ _).trans (add_le_add (hM s) (hMc s))
  set v := V k c0 f c
  set Wa : ℝ → ℝ := fun t => ∫ s in Icc (-A) A, (1 + |t - s|) ^ (-(3 / 2 : ℝ)) * ‖φ s‖
  set Wf : ℝ → ℝ := fun t => ∫ s, (1 + |t - s|) ^ (-(3 / 2 : ℝ)) * ‖φ s‖
  have eWa : ∀ t, ∫ s, RLG.kp (t - s) * ‖c s‖ = Wa t := fun t => ker_ind φ A t
  have eWd : ∀ t, ∫ s, RLG.kp (t - s) * ‖(φ - c) s‖ = Wf t - Wa t := fun t => ker_compl φ hφ M hM A t
  have eWf : ∀ t, ∫ s, RLG.kp (t - s) * ‖φ s‖ = Wf t := fun t => rfl
  have hWa : ∀ t, 0 ≤ Wa t := fun t => setIntegral_nonneg measurableSet_Icc fun s _ => by positivity
  have hWaf : ∀ t, Wa t ≤ Wf t := fun t => by
    have : 0 ≤ ∫ s, RLG.kp (t - s) * ‖(φ - c) s‖ :=
      integral_nonneg fun s => mul_nonneg (RLG.kp_nonneg _) (norm_nonneg _)
    rw [eWd] at this; linarith
  -- line values
  let a : ℝ → Fin 3 → ℂ := fun t => ![w (pt t L), fderiv ℝ w (pt t L) (pt 1 0), fderiv ℝ w (pt t L) (pt 0 1)]
  let b : ℝ → Fin 3 → ℂ := fun t => ![v (pt t L), fderiv ℝ v (pt t L) (pt 1 0), fderiv ℝ v (pt t L) (pt 0 1)]
  have hx : ∀ t : ℝ, (pt t L : R2) 1 = L := fun t => by simp [pt]
  have hx0 : ∀ t : ℝ, (pt t L : R2) 0 = t := fun t => by simp [pt]
  -- w = -Vφ near the line
  have wev : ∀ t : ℝ, w =ᶠ[𝓝 (pt t L)] fun y => -V k c0 f φ y := fun t => by
    filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun y : R2 => y 1)).mem_nhds
      (show pt t L ∈ {y : R2 | H0 < y 1} by simp [pt]; linarith)] with y hy using hw y hy
  have wfd : ∀ t : ℝ, fderiv ℝ w (pt t L) = -fderiv ℝ (V k c0 f φ) (pt t L) := fun t => by
    rw [(wev t).fderiv_eq, fderiv_fun_neg]
  have dsub : ∀ t : ℝ, fderiv ℝ (V k c0 f φ) (pt t L) - fderiv ℝ v (pt t L) =
      fderiv ℝ (V k c0 f (φ - c)) (pt t L) := fun t => by
    rw [← fderiv_sub (V_da k hk f hf lo hi c0 hlo hhi hc0 φ hφ M hM _ (by rw [hx]; exact hiL))
      (V_da k hk f hf lo hi c0 hlo hhi hc0 c hc M hMc _ (by rw [hx]; exact hiL))]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun y : R2 => y 1)).mem_nhds
      (show pt t L ∈ {y : R2 | hi < y 1} by simp [pt]; linarith)] with y hy
    exact V_sub k hk f hf lo hi c0 hlo hhi hc0 φ c hφ hc M M hM hMc y hy
  have unit : ∀ e : R2, ‖e‖ ≤ 1 → ∀ X : ℝ, 0 ≤ X → D * ‖e‖ * X ≤ D * X := fun e he X hX => by
    have := mul_le_mul_of_nonneg_left he hD; nlinarith
  have e10 : ‖(pt 1 0 : R2)‖ ≤ 1 := RLM.unit_e 1 0 (by norm_num)
  have e01 : ‖(pt 0 1 : R2)‖ ≤ 1 := RLM.unit_e 0 1 (by norm_num)
  have Wd0 : ∀ t, 0 ≤ Wf t - Wa t := fun t => by linarith [hWaf t]
  have ha : ∀ t i, ‖a t i‖ ≤ D * Wf t := fun t i => by
    obtain ⟨k1, k2⟩ := hK φ hφ M hM (pt t L) (hx t)
    rw [hx0, eWf] at k1 k2
    have Wf0 : 0 ≤ Wf t := (hWa t).trans (hWaf t)
    fin_cases i
    · show ‖w (pt t L)‖ ≤ _; rw [hw _ (by rw [hx]; exact h2), norm_neg]; exact k1
    · show ‖fderiv ℝ w (pt t L) (pt 1 0)‖ ≤ _
      rw [wfd, ContinuousLinearMap.neg_apply, norm_neg]; exact (k2 _).trans (unit _ e10 _ Wf0)
    · show ‖fderiv ℝ w (pt t L) (pt 0 1)‖ ≤ _
      rw [wfd, ContinuousLinearMap.neg_apply, norm_neg]; exact (k2 _).trans (unit _ e01 _ Wf0)
  have hb : ∀ t i, ‖b t i‖ ≤ D * Wa t := fun t i => by
    obtain ⟨k1, k2⟩ := hK c hc M hMc (pt t L) (hx t)
    rw [hx0, eWa] at k1 k2
    fin_cases i
    · exact k1
    · exact (k2 _).trans (unit _ e10 _ (hWa t))
    · exact (k2 _).trans (unit _ e01 _ (hWa t))
  have hab : ∀ t i, ‖a t i + b t i‖ ≤ D * (Wf t - Wa t) := fun t i => by
    obtain ⟨k1, k2⟩ := hK (φ - c) hd (M + M) hMd (pt t L) (hx t)
    rw [hx0, eWd] at k1 k2
    fin_cases i
    · show ‖w (pt t L) + v (pt t L)‖ ≤ _
      rw [hw _ (by rw [hx]; exact h2),
        show -V k c0 f φ (pt t L) + v (pt t L) = -(V k c0 f φ (pt t L) - v (pt t L)) by ring, norm_neg,
        V_sub k hk f hf lo hi c0 hlo hhi hc0 φ c hφ hc M M hM hMc _ (by rw [hx]; exact hiL)]
      exact k1
    · show ‖fderiv ℝ w (pt t L) (pt 1 0) + fderiv ℝ v (pt t L) (pt 1 0)‖ ≤ _
      have := (k2 (pt 1 0)).trans (unit _ e10 _ (Wd0 t))
      rw [← dsub, ContinuousLinearMap.sub_apply] at this
      rw [wfd, ContinuousLinearMap.neg_apply, show ∀ p q : ℂ, -p + q = -(p - q) by intros; ring, norm_neg]
      exact this
    · show ‖fderiv ℝ w (pt t L) (pt 0 1) + fderiv ℝ v (pt t L) (pt 0 1)‖ ≤ _
      have := (k2 (pt 0 1)).trans (unit _ e01 _ (Wd0 t))
      rw [← dsub, ContinuousLinearMap.sub_apply] at this
      rw [wfd, ContinuousLinearMap.neg_apply, show ∀ p q : ℂ, -p + q = -(p - q) by intros; ring, norm_neg]
      exact this
  -- continuity along the line
  obtain ⟨cvφ, cdφ⟩ := V_lc k hk f hf lo hi c0 L hlo hhi hc0 hiL φ hφ M hM
  obtain ⟨cv, cdv⟩ := V_lc k hk f hf lo hi c0 L hlo hhi hc0 hiL c hc M hMc
  have cw : Continuous fun t : ℝ => w (pt t L) :=
    cvφ.neg.congr fun t => (hw _ (by rw [hx]; exact h2)).symm
  have cdw : ∀ e : R2, Continuous fun t : ℝ => fderiv ℝ w (pt t L) e := fun e =>
    (cdφ e).neg.congr fun t => by rw [wfd]; rfl
  have iQa : IntegrableOn (fun t => ‖a t 2‖ ^ 2 - ‖a t 1‖ ^ 2 + k ^ 2 * ‖a t 0‖ ^ 2) (Icc (-A) A) := by
    have : Continuous fun t => ‖fderiv ℝ w (pt t L) (pt 0 1)‖ ^ 2 - ‖fderiv ℝ w (pt t L) (pt 1 0)‖ ^ 2 +
        k ^ 2 * ‖w (pt t L)‖ ^ 2 := by
      have := (cdw (pt 0 1)).norm; have := (cdw (pt 1 0)).norm; have := cw.norm; fun_prop
    exact this.integrableOn_Icc
  have iJa : IntegrableOn (fun t => conj (a t 0) * a t 2) (Icc (-A) A) := by
    have : Continuous fun t => conj (w (pt t L)) * fderiv ℝ w (pt t L) (pt 0 1) :=
      (Complex.continuous_conj.comp cw).mul (cdw _)
    exact this.integrableOn_Icc
  -- decay of v along the line
  obtain ⟨E, hE, hL'⟩ := V_line k hk f hf lo hi c0 L hlo hhi hc0 hiL A hA φ hφ M hM
  have W0 : ∀ t : ℝ, 0 ≤ (1 + |t|) ^ (-(3/2:ℝ)) := fun t => by positivity
  have sq_b : ∀ a t : ℝ, 0 ≤ a → a ≤ E * (1 + |t|) ^ (-(3/2:ℝ)) →
      a ^ 2 ≤ E ^ 2 * (1 + |t|) ^ (-(3/2:ℝ)) := by
    intro a t ha hat
    have h1 := RLM.w_le t
    have h2 : a ^ 2 ≤ (E * (1 + |t|) ^ (-(3/2:ℝ))) ^ 2 := pow_le_pow_left₀ ha hat 2
    have h3 : (E * (1 + |t|) ^ (-(3/2:ℝ))) ^ 2 ≤ E ^ 2 * (1 + |t|) ^ (-(3/2:ℝ)) := by
      rw [mul_pow, sq ((1 + |t|) ^ (-(3/2:ℝ)))]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (W0 t) h1) (sq_nonneg _)
    linarith
  have ew : ∀ t, LPG.wt 0 t = (1 + |t|) ^ (-(3/2:ℝ)) := fun t => by simp [LPG.wt, abs_neg]
  have iJb : Integrable fun t => conj (b t 0) * b t 2 := by
    refine RLM.int_decay _ ((Complex.continuous_conj.comp cv).mul (cdv _)) (E ^ 2) (fun t => ?_)
    obtain ⟨l1, l2⟩ := hL' t
    show ‖conj (v (pt t L)) * fderiv ℝ v (pt t L) (pt 0 1)‖ ≤ _
    rw [norm_mul, Complex.norm_conj]
    calc ‖v (pt t L)‖ * ‖fderiv ℝ v (pt t L) (pt 0 1)‖
        ≤ (E * (1 + |t|) ^ (-(3/2:ℝ))) * (E * 1) :=
          mul_le_mul l1 ((l2 _ e01).trans (mul_le_mul_of_nonneg_left (RLM.w_le t) hE))
            (norm_nonneg _) (mul_nonneg hE (W0 t))
      _ = E ^ 2 * (1 + |t|) ^ (-(3/2:ℝ)) := by ring
  have iQb : Integrable fun t => ‖b t 2‖ ^ 2 - ‖b t 1‖ ^ 2 + k ^ 2 * ‖b t 0‖ ^ 2 := by
    have cont : Continuous fun t : ℝ => ((‖fderiv ℝ v (pt t L) (pt 0 1)‖ ^ 2 -
        ‖fderiv ℝ v (pt t L) (pt 1 0)‖ ^ 2 + k ^ 2 * ‖v (pt t L)‖ ^ 2 : ℝ)) := by
      have := (cdv (pt 0 1)).norm; have := (cdv (pt 1 0)).norm; have := cv.norm
      fun_prop
    refine Integrable.mono' ((LPG.integrable_wt 0).const_mul ((2 + k ^ 2) * E ^ 2))
      cont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    obtain ⟨l1, l2⟩ := hL' t
    have a1 := sq_b _ t (norm_nonneg _) (l2 _ e01)
    have a2 := sq_b _ t (norm_nonneg _) (l2 _ e10)
    have a3 := sq_b _ t (norm_nonneg _) l1
    show ‖(‖fderiv ℝ v (pt t L) (pt 0 1)‖ ^ 2 - ‖fderiv ℝ v (pt t L) (pt 1 0)‖ ^ 2 +
      k ^ 2 * ‖v (pt t L)‖ ^ 2 : ℝ)‖ ≤ _
    rw [ew, Real.norm_eq_abs]
    have k2 : 0 ≤ k ^ 2 := sq_nonneg k
    rw [abs_le]; constructor <;> nlinarith [mul_le_mul_of_nonneg_left a3 k2,
      sq_nonneg ‖fderiv ℝ v (pt t L) (pt 0 1)‖, sq_nonneg ‖v (pt t L)‖,
      sq_nonneg ‖fderiv ℝ v (pt t L) (pt 1 0)‖, W0 t, sq_nonneg E]
  -- error-term integrability
  have cWa : Continuous Wa := by
    have := conv_cont (fun s => ‖c s‖) hc.norm M (fun s => by rw [abs_norm]; exact hMc s)
    exact this.congr eWa
  have cWf : Continuous Wf := conv_cont (fun s => ‖φ s‖) hφ.norm M (fun s => by rw [abs_norm]; exact hM s)
  set B := M * (1 + A) ^ (3/2:ℝ) * (2 * A)
  have iT1 : IntegrableOn (fun t => Wa t ^ 2) (Icc (-A) A)ᶜ := by
    refine (Integrable.mono' ((LPG.integrable_wt 0).const_mul (B ^ 2))
      (cWa.pow 2).aestronglyMeasurable (Eventually.of_forall fun t => ?_)).integrableOn
    have kl := ker_line A hA c M hcs t; rw [eWa] at kl
    show ‖Wa t ^ 2‖ ≤ _
    rw [ew, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h2' : Wa t ^ 2 ≤ (B * (1 + |t|) ^ (-(3/2:ℝ))) ^ 2 := pow_le_pow_left₀ (hWa t) kl 2
    have h1 := RLM.w_le t
    have : (B * (1 + |t|) ^ (-(3/2:ℝ))) ^ 2 ≤ B ^ 2 * (1 + |t|) ^ (-(3/2:ℝ)) := by
      rw [mul_pow, sq ((1 + |t|) ^ (-(3/2:ℝ)))]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (W0 t) h1) (sq_nonneg _)
    linarith
  have iT2 : IntegrableOn (fun t => (Wf t - Wa t) * Wf t) (Icc (-A) A) :=
    ((cWf.sub cWa).mul cWf).integrableOn_Icc
  have hL : ∫ t, (‖b t 2‖ ^ 2 - ‖b t 1‖ ^ 2 + k ^ 2 * ‖b t 0‖ ^ 2) ≤
      2 * k * (∫ t, conj (b t 0) * b t 2).im :=
    (V_lemma31 k hk f hf lo hi c0 L hlo hhi hc0 hiL A hA φ hφ M hM).2
  exact core_ineq k D A hk hD Wa Wf hWa hWaf a b ha hb hab iQb iJb iQa iJa iT1 iT2 hL

end RLN

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLN

lemma norm_pt_neg (a b : ℝ) : ‖(pt (-a) b : R2)‖ = ‖(pt a b : R2)‖ := by
  simp [EuclideanSpace.norm_eq, pt, Fin.sum_univ_two]

lemma phi_symm (k : ℝ) (a b : R2) : Phi k a b = Phi k b a := by
  unfold Phi; rw [norm_sub_rev]

lemma phi_refl (k c0 : ℝ) (f : ℝ → ℝ) (x : R2) (s : ℝ) :
    Phi k (gpt f s) (pt (x 0) (2 * c0 - x 1)) = Phi k x (rf c0 (gpt f s)) := by
  unfold Phi
  have : ‖gpt f s - pt (x 0) (2 * c0 - x 1)‖ = ‖x - rf c0 (gpt f s)‖ := by
    rw [rf_gpt, sub_pt, sub_pt, ← norm_pt_neg]; congr 1; ext i; fin_cases i <;> simp [pt, gpt] <;> ring
  rw [this]

/-- the boundary data of the Dirichlet problem -/
lemma rep_V (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (w : R2 → ℂ) (h : ℝ)
    (hh : fsup f < h) (Dw : R2 → (R2 →L[ℝ] ℂ)) (hc : ContDiffOn ℝ 2 w (Dplus f))
    (hb : IsBC1On (stripPlus f h) w Dw) (hH : IsHelmholtzOn (Dplus f) k w)
    (hw : ∀ s, w (gpt f s) = 0)
    (hu : ℝ) (ψ : ℝ → ℂ) (hψ : MemLp ψ ⊤ volume)
    (hrep : ∀ x ∈ Uplus hu, w x = 2 * ∫ t, dPhi_dy2 k x (pt t hu) * ψ t)
    (H : ℝ) (hHf : fsup f < H) (hhH : h ≤ H) (huH : hu + 2 ≤ H)
    (hband : ∃ Cb : ℝ, ∀ y ∈ Dplus f, y 1 ≤ H → ‖w y‖ ≤ Cb ∧ ‖fderiv ℝ w y‖ ≤ Cb)
    (lo c0 : ℝ) (hlo : ∀ s, lo ≤ f s) (hc0 : c0 < lo) (x : R2) (hx : H < x 1) :
    w x = -V k c0 f (fun s => ((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1)) x := by
  have hlx : lo < x 1 := by
    have := hlo 0; have := RLM.f_le_fsup f hf 0; linarith
  rw [RLM.w_bdry_rep f hf k hk w h hh Dw hc hb hH hw hu ψ hψ hrep H hHf hhH huH hband x
    (pt (x 0) (2 * c0 - x 1)) hx (lo - c0) (by linarith) (fun s => by
      simp [pt]; linarith [hlo s]) (by simp [pt])]
  unfold V; congr 1; congr 1; ext s
  simp only [PJ]
  rw [P0_phi, P0_phi, phi_refl, phi_symm k (gpt f s) x]

lemma mcr (z : ℂ) : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]


lemma icc_ii_r (g : ℝ → ℝ) (A : ℝ) (hA : 0 ≤ A) : ∫ s in (-A)..A, g s = ∫ s in Icc (-A) A, g s := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

/-- **Main inequality for the Dirichlet problem** in the shape of `lemma32_ginf`, with the
side terms of the Rellich and Green identities on `x₁ = ±A` kept explicit. -/
theorem dir_main_ineq (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (w : R2 → ℂ) (h : ℝ)
    (hh : fsup f < h) (Dw : R2 → (R2 →L[ℝ] ℂ)) (hc : ContDiffOn ℝ 2 w (Dplus f))
    (hb : IsBC1On (stripPlus f h) w Dw) (hH : IsHelmholtzOn (Dplus f) k w)
    (hw : ∀ s, w (gpt f s) = 0)
    (hu : ℝ) (ψ : ℝ → ℂ) (hψ : MemLp ψ ⊤ volume)
    (hrep : ∀ x ∈ Uplus hu, w x = 2 * ∫ t, dPhi_dy2 k x (pt t hu) * ψ t)
    (H : ℝ) (hHf : fsup f < H) (hhH : h ≤ H) (huH : hu + 2 ≤ H)
    (hband : ∃ Cb : ℝ, ∀ y ∈ Dplus f, y 1 ≤ H → ‖w y‖ ≤ Cb ∧ ‖fderiv ℝ w y‖ ≤ Cb)
    (lo c0 : ℝ) (hlo : ∀ s, lo ≤ f s) (hc0 : c0 < lo) :
    ∃ C Cs M : ℝ, 0 ≤ C ∧ 0 ≤ Cs ∧
      (∀ s, ‖((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1)‖ ≤ M) ∧
      Continuous (fun s => ((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1)) ∧
      ∀ A, 0 ≤ A →
      ∫ t in Icc (-A) A, ‖((1 + deriv f t ^ 2 : ℝ) : ℂ) * Dw (gpt f t) (pt 0 1)‖ ^ 2 ≤
        C * (∫ s in (Icc (-A) A)ᶜ, (∫ t in Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) *
          ‖((1 + deriv f t ^ 2 : ℝ) : ℂ) * Dw (gpt f t) (pt 0 1)‖) ^ 2) +
        C * (∫ s in Icc (-A) A,
          ((∫ t, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖((1 + deriv f t ^ 2 : ℝ) : ℂ) * Dw (gpt f t) (pt 0 1)‖) -
            ∫ t in Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) *
              ‖((1 + deriv f t ^ 2 : ℝ) : ℂ) * Dw (gpt f t) (pt 0 1)‖) *
          ∫ t, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖((1 + deriv f t ^ 2 : ℝ) : ℂ) * Dw (gpt f t) (pt 0 1)‖) +
        Cs * (‖(∫ y in f A..(H + 1), RLM.RP (fun y => conj (w y)) w (pt A y)) -
              (∫ y in f (-A)..(H + 1), RLM.RP (fun y => conj (w y)) w (pt (-A) y))‖ +
          k * ‖(∫ y in f A..(H + 1), RLM.GF (fun y => conj (w y)) w (pt 1 0) (pt A y)) -
              (∫ y in f (-A)..(H + 1), RLM.GF (fun y => conj (w y)) w (pt 1 0) (pt (-A) y))‖) := by
  set φ : ℝ → ℂ := fun s => ((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1) with hφdef
  set L := H + 1
  have hfc : Continuous f := hf.1.continuous
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  obtain ⟨Cb, hCb⟩ := hb.2
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have Cb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb _ (RLM.gpt_strip f hf h hh 0)).2
  have hfs : ∀ s, f s ≤ fsup f := RLM.f_le_fsup f hf
  -- boundary data
  have d1 : ∀ s, (1 + deriv f s ^ 2) ≤ 1 + B ^ 2 := fun s => by
    have := hB s; nlinarith [abs_nonneg (deriv f s), sq_abs (deriv f s)]
  have Dn : ∀ s, ‖Dw (gpt f s) (pt 0 1)‖ ≤ Cb := fun s =>
    ((Dw (gpt f s)).le_opNorm _).trans (by
      have := (hCb _ (RLM.gpt_strip f hf h hh s)).2
      have e01 : ‖(pt 0 1 : R2)‖ ≤ 1 := RLM.unit_e 0 1 (by norm_num)
      nlinarith [norm_nonneg (Dw (gpt f s)), norm_nonneg (pt 0 1 : R2)])
  have φn : ∀ s, ‖φ s‖ ≤ (1 + B ^ 2) * Cb := fun s => by
    simp only [hφdef, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul (d1 s) (Dn s) (norm_nonneg _) (by positivity)
  have cD : Continuous fun s => Dw (gpt f s) (pt 0 1) :=
    (hb.1.2.1.comp_continuous (gpt_cont f hfc) (fun s => RLM.gpt_strip f hf h hh s)).clm_apply
      continuous_const
  have φc : Continuous φ := by
    have h1 : Continuous fun s => ((1 + deriv f s ^ 2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_const.add (hf.2.1.pow 2))
    exact h1.mul cD
  have hφm : AEStronglyMeasurable φ volume := φc.aestronglyMeasurable
  -- w = -V φ above H
  have hwV := rep_V f hf k hk w h hh Dw hc hb hH hw hu ψ hψ hrep H hHf hhH huH hband lo c0 hlo hc0
  obtain ⟨C, hC, hineq⟩ := line_ineq k hk f hfc lo (fsup f) c0 H L hlo hfs hc0 hHf (by simp [L])
    φ hφm _ φn w hwV
  refine ⟨(1 + B ^ 2) * C, 1 + B ^ 2, (1 + B ^ 2) * Cb, by positivity, by positivity, φn, φc,
    fun A hA => ?_⟩
  have hHL : fsup f < L := by simp only [L]; linarith
  have hR := RLM.dir_rellich f hf k w h hh Dw hc hb hH hw (-A) A L (by linarith) hHL
  have hG := RLM.dir_green f hf k w h hh Dw hc hb hH hw (-A) A L (by linarith) hHL
  have hDo : IsOpen (Dplus f) :=
    isOpen_lt (hfc.comp (by fun_prop : Continuous fun y : R2 => y 0)) (by fun_prop)
  have hline : ∀ s, pt s L ∈ Dplus f := fun s => by
    show f ((pt s L : R2) 0) < (pt s L : R2) 1; simp [pt]; linarith [hfs s]
  have dw : ∀ s, DifferentiableAt ℝ w (pt s L) := fun s =>
    (hc.differentiableOn (by norm_num) _ (hline s)).differentiableAt (hDo.mem_nhds (hline s))
  have cw : Continuous fun t : ℝ => w (pt t L) :=
    hc.continuousOn.comp_continuous (RLM.line_cont' L) hline
  have cdw : ∀ e : R2, Continuous fun t : ℝ => fderiv ℝ w (pt t L) e := fun e =>
    ((hc.continuousOn_fderiv_of_isOpen hDo (by norm_num)).comp_continuous
      (RLM.line_cont' L) hline).clm_apply continuous_const
  set Qw : ℝ → ℝ := fun t => ‖fderiv ℝ w (pt t L) (pt 0 1)‖ ^ 2 - ‖fderiv ℝ w (pt t L) (pt 1 0)‖ ^ 2 +
    k ^ 2 * ‖w (pt t L)‖ ^ 2
  set Jw : ℝ → ℝ := fun t => (conj (w (pt t L)) * fderiv ℝ w (pt t L) (pt 0 1)).im
  set Pw : ℝ → ℝ := fun t => (1 + deriv f t ^ 2) * ‖Dw (gpt f t) (pt 0 1)‖ ^ 2
  have eQ : ∀ s, RLM.RQ k (fun y => conj (w y)) w (pt s L) = ((Qw s : ℝ) : ℂ) := fun s => by
    unfold RLM.RQ; rw [RLM.fderiv_conj (dw s), RLM.fderiv_conj (dw s), mcr, mcr, mcr]
    simp only [Qw]; push_cast; ring
  have eG : ∀ s, RLM.GF (fun y => conj (w y)) w (pt 0 1) (pt s L) = ((2 * Jw s : ℝ) : ℂ) * Complex.I :=
    fun s => by
    unfold RLM.GF; rw [RLM.fderiv_conj (dw s)]
    simp only [Jw]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  have eP : ∀ s, ((1 + deriv f s ^ 2 : ℝ) : ℂ) * (Dw (gpt f s) (pt 0 1) * conj (Dw (gpt f s) (pt 0 1))) =
      ((Pw s : ℝ) : ℂ) := fun s => by rw [mcr]; simp only [Pw]; push_cast; ring
  rw [intervalIntegral.integral_congr (fun s _ => eP s), intervalIntegral.integral_ofReal,
    intervalIntegral.integral_congr (fun s _ => eQ s), intervalIntegral.integral_ofReal] at hR
  rw [intervalIntegral.integral_congr (fun s _ => eG s), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal] at hG
  rw [icc_ii_r _ A hA, icc_ii_r _ A hA] at hR
  rw [icc_ii_r _ A hA] at hG
  set sR := (∫ y in f A..L, RLM.RP (fun y => conj (w y)) w (pt A y)) -
    (∫ y in f (-A)..L, RLM.RP (fun y => conj (w y)) w (pt (-A) y))
  set sG := (∫ y in f A..L, RLM.GF (fun y => conj (w y)) w (pt 1 0) (pt A y)) -
    (∫ y in f (-A)..L, RLM.GF (fun y => conj (w y)) w (pt 1 0) (pt (-A) y))
  have hR' : ∫ t in Icc (-A) A, Pw t = sR.re + ∫ t in Icc (-A) A, Qw t := by
    have := congrArg Complex.re hR; simpa [sR] using this
  have hG' : sG.im + ∫ t in Icc (-A) A, 2 * Jw t = 0 := by
    have := congrArg Complex.im hG; simpa [sG] using this
  have iJ : IntegrableOn (fun t => conj (w (pt t L)) * fderiv ℝ w (pt t L) (pt 0 1)) (Icc (-A) A) :=
    ((Complex.continuous_conj.comp cw).mul (cdw _)).integrableOn_Icc
  have eJ : (∫ t in Icc (-A) A, conj (w (pt t L)) * fderiv ℝ w (pt t L) (pt 0 1)).im =
      ∫ t in Icc (-A) A, Jw t := (integral_im iJ).symm
  have hJ2 : ∫ t in Icc (-A) A, 2 * Jw t = 2 * ∫ t in Icc (-A) A, Jw t := integral_const_mul _ _
  set T1 := ∫ s in (Icc (-A) A)ᶜ, (∫ t in Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖φ t‖) ^ 2
  set T2 := ∫ s in Icc (-A) A,
          ((∫ t, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖φ t‖) -
            ∫ t in Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖φ t‖) *
          ∫ t, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖φ t‖
  have hl : (∫ t in Icc (-A) A, Qw t) ≤ 2 * k * (∫ t in Icc (-A) A, Jw t) + C * T1 + C * T2 := by
    have := hineq A hA; rw [eJ] at this; exact this
  have cP : Continuous Pw := by
    have := hf.2.1; have := cD.norm; simp only [Pw]; fun_prop
  have hφP : ∫ t in Icc (-A) A, ‖φ t‖ ^ 2 ≤ (1 + B ^ 2) * ∫ t in Icc (-A) A, Pw t := by
    rw [← integral_const_mul]
    refine integral_mono (by exact (φc.norm.pow 2).integrableOn_Icc)
      (by exact (cP.const_mul _).integrableOn_Icc) fun t => ?_
    simp only [hφdef, Pw, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), mul_pow]
    have := d1 t
    have : 0 ≤ ‖Dw (gpt f t) (pt 0 1)‖ ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right (d1 t) (mul_nonneg (by positivity : (0:ℝ) ≤ 1 + deriv f t ^ 2) this)]
  have r1 : sR.re ≤ ‖sR‖ := Complex.re_le_norm _
  have r2 : -sG.im ≤ ‖sG‖ := by have := Complex.abs_im_le_norm sG; rw [abs_le] at this; linarith
  have core : ∫ t in Icc (-A) A, Pw t ≤ ‖sR‖ + k * ‖sG‖ + C * T1 + C * T2 := by
    have := mul_le_mul_of_nonneg_left r2 hk.le
    have eJw : 2 * (∫ t in Icc (-A) A, Jw t) = -sG.im := by linarith [hG', hJ2]
    have h3 : 2 * k * (∫ t in Icc (-A) A, Jw t) = -(k * sG.im) := by linear_combination k * eJw
    linarith
  have B1 : 0 ≤ 1 + B ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left core B1
  linarith

end RLN

end










end RSSD

open RSSD in
theorem solution : type_of% @RSSD.RLN.dir_main_ineq := @RSSD.RLN.dir_main_ineq
