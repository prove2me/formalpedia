-- Prove2me | Definitions.hex_b6.hex_94.Def_DVBins
-- name    : DVBins
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T02:56:34.993591+00:00
-- url     : https://prove2.me/theorems/b6947cb8-2ff1-5d11-9d47-732b575c05f6
-- title:
--   Finite spectral bins and acceptance probabilities
-- statement:
--   Binned effects compare the true and tilted test statistics on a fixed mask. Bounds on mismatch and omission probabilities give an averaged gain estimate.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include CapacityGap.NonadditiveSingleWeight, CapacityGap.SMBinWidth, CapacityGap.SMFiniteBinEffect, CapacityGap.SMFiniteTilt.

import Definitions.hex_3b.hex_a2.Def_DVTilt
import Definitions.hex_c2.hex_7a.Def_ECBase03
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

section

/- CapacityGap.NonadditiveSingleWeight -/
noncomputable section
namespace Nonadditivity.NonadditiveSingleWeight

open Channels Collision Filter
open scoped Matrix MatrixOrder ComplexOrder Topology

/-- Reciprocal of the Bernoulli change-of-measure tilt. -/
def reciprocalTilt (u v : ℝ) : ℝ := v * (1-u) / (u*(1-v))

theorem reciprocalTilt_pos {u v : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) : 0 < reciprocalTilt u v :=
  div_pos (mul_pos hv (sub_pos.mpr hu1)) (mul_pos hu (sub_pos.mpr hv1))

theorem reciprocalTilt_one_le {u v : ℝ} (hu : 0 < u) (hv1 : v < 1)
    (huv : u ≤ v) : 1 ≤ reciprocalTilt u v := by
  rw [reciprocalTilt, le_div_iff₀ (mul_pos hu (sub_pos.mpr hv1))]
  linarith

theorem reciprocalTilt_contact (k u : ℝ) (hk : 0 ≤ k) (hu : 0 < u) (hu1 : u < 1) :
    reciprocalTilt u (u*(1+k*u)/(1+k*u^2)) = 1+k*u := by
  have hH : 0 < 1+k*u^2 := by positivity
  have hc : 1-u*(1+k*u)/(1+k*u^2) = (1-u)/(1+k*u^2) := by field_simp; ring
  rw [reciprocalTilt,hc]
  field_simp [hu.ne', (sub_pos.mpr hu1).ne',hH.ne']

section Purity
variable {m : ℕ} {d L : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype L] [Nonempty L] [DecidableEq L] (W : L → Matrix d d ℂ)
  (hcard : Fintype.card L = Fintype.card d ^ 2)
  (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
  (ρ : Entropy.DensityMatrix d) (σ : (Fin m → Bool) → Entropy.DensityMatrix d)
  (supp : L → Finset (Fin m))
  (hmask : ∀ t j, ((σ t).matrix * W j).trace =
    if ∀ i ∈ supp j, t i = true then (ρ.matrix * W j).trace else 0)

include hcard horth hmask

/-- Exact tilted purity at any new mask density in terms of the original
single Weyl moment. No bound at a neighbouring Weyl weight enters. -/
theorem exact_purity {u v : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) :
    (∑ t, Tilt.maskMass v t * ((reciprocalTilt u v)⁻¹^(trueSites t).card *
      ((Fintype.card d:ℝ)*(σ t).purity))) =
    ((1-v)/(1-u))^m * ∑ j, u^(supp j).card * Complex.normSq (ρ.matrix*W j).trace := by
  have hK := reciprocalTilt_pos hu hu1 hv hv1
  have hdiv : v/reciprocalTilt u v = u*(1-v)/(1-u) := by
    dsimp [reciprocalTilt]
    field_simp [hv.ne',hu.ne',(sub_pos.mpr hu1).ne',(sub_pos.mpr hv1).ne']
  have hx : 1-v+v/reciprocalTilt u v = (1-v)/(1-u) := by
    rw [hdiv]
    field_simp [(sub_pos.mpr hu1).ne']
    ring
  have hw : (v/reciprocalTilt u v)/((1-v)/(1-u)) = u := by
    rw [hdiv]
    field_simp [(sub_pos.mpr hu1).ne',(sub_pos.mpr hv1).ne']
  simpa only [hx,hw] using!
    exact_tilted_purity W hcard horth ρ σ supp hmask hv.le hv1 hK

/-- Logarithmic form of the exact identity with an upper bound on the
Weyl moment at the sole prescribed weight. -/
theorem log_purity_upper {u v B : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1)
    (hrad : (∑ j, u^(supp j).card * Complex.normSq (ρ.matrix*W j).trace) ≤
      Real.exp ((m:ℝ)*B)) :
    Real.log (∑ t, Tilt.maskMass v t * ((reciprocalTilt u v)⁻¹^(trueSites t).card *
      ((Fintype.card d:ℝ)*(σ t).purity))) ≤
    (m:ℝ)*(Real.log ((1-v)/(1-u)) + B) := by
  let F := ∑ t, Tilt.maskMass v t * ((reciprocalTilt u v)⁻¹^(trueSites t).card *
      ((Fintype.card d:ℝ)*(σ t).purity))
  have hK := reciprocalTilt_pos hu hu1 hv hv1
  have term (t : Fin m → Bool) : 0 < Tilt.maskMass v t *
      ((reciprocalTilt u v)⁻¹^(trueSites t).card*((Fintype.card d:ℝ)*(σ t).purity)) := by
    have hmass : 0 < Tilt.maskMass v t := Finset.prod_pos fun i _ => by
      cases t i <;> simp [hv,hv1]
    exact mul_pos hmass (mul_pos (pow_pos (inv_pos.mpr hK) _)
      (mul_pos (by exact_mod_cast Fintype.card_pos) (σ t).purity_pos))
  have hF : 0 < F := Finset.sum_pos (fun t _ => term t) Finset.univ_nonempty
  have hratio := div_pos (sub_pos.mpr hv1) (sub_pos.mpr hu1)
  change Real.log F ≤ _
  have upper : F ≤ ((1-v)/(1-u))^m * Real.exp ((m:ℝ)*B) :=
    (exact_purity W hcard horth ρ σ supp hmask hu hu1 hv hv1).le.trans
      (mul_le_mul_of_nonneg_left hrad (pow_nonneg hratio.le _))
  have h := Real.log_le_log hF upper
  rw [Real.log_mul (pow_pos hratio _).ne' (Real.exp_pos _).ne',Real.log_pow,Real.log_exp] at h
  linarith only [h]
end Purity

/-- Exact loss of the Bernoulli tilt away from the contact density. -/
theorem tilt_kl {u v l : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) (hl : 0 < l) (hl1 : l < 1) :
    Real.log ((1-v)/(1-u)) + l*Real.log (reciprocalTilt u v) =
    Contact.binaryKL l u - Contact.binaryKL l v := by
  have hu' := sub_pos.mpr hu1
  have hv' := sub_pos.mpr hv1
  have hl' := sub_pos.mpr hl1
  simp only [reciprocalTilt,Contact.binaryKL,Real.log_div hv'.ne' hu'.ne',
    Real.log_div (mul_pos hv hu').ne' (mul_pos hu hv').ne',
    Real.log_mul hv.ne' hu'.ne',Real.log_mul hu.ne' hv'.ne',
    Real.log_div hl.ne' hu.ne',Real.log_div hl.ne' hv.ne',
    Real.log_div hl'.ne' hu'.ne',Real.log_div hl'.ne' hv'.ne']
  ring

theorem binaryKL_nonneg {l v : ℝ} (hl : 0 < l) (hl1 : l < 1)
    (hv : 0 < v) (hv1 : v < 1) : 0 ≤ Contact.binaryKL l v := by
  have hc := sub_pos.mpr hl1
  have hd := sub_pos.mpr hv1
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hv hl)) hl.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hd hc)) hc.le
  have eq : l*(v/l-1)+(1-l)*((1-v)/(1-l)-1) = 0 := by
    field_simp [hl.ne',hc.ne']
    ring
  simp only [Contact.binaryKL,Real.log_div hl.ne' hv.ne',Real.log_div hc.ne' hd.ne']
  rw [Real.log_div hv.ne' hl.ne'] at h₁
  rw [Real.log_div hd.ne' hc.ne'] at h₂
  linarith only [h₁,h₂,eq]

section Purity
variable {m : ℕ} {d L : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype L] [Nonempty L] [DecidableEq L] (W : L → Matrix d d ℂ)
  (hcard : Fintype.card L = Fintype.card d ^ 2)
  (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
  (ρ : Entropy.DensityMatrix d) (σ : (Fin m → Bool) → Entropy.DensityMatrix d)
  (supp : L → Finset (Fin m))
  (hmask : ∀ t j, ((σ t).matrix * W j).trace =
    if ∀ i ∈ supp j, t i = true then (ρ.matrix * W j).trace else 0)

include hcard horth hmask

/-- The manuscript's stationary-tilt bound, including the exact penalty
away from the original mask density. This applies at the contact point as
well as on either side, and the radial hypothesis is only at u. -/
theorem stationary_purity (hm : 0 < m) {u v k K l η : ℝ} (hk : 0 ≤ k)
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hK : K = 1+k*u) (hl : l = u*K/(1+k*u^2))
    (hrad : (∑ j, u^(supp j).card * Complex.normSq (ρ.matrix*W j).trace) ≤
      Real.exp ((m:ℝ)*(η+Real.log (1+k*u^2)/2))) :
    Real.log (∑ t, Tilt.maskMass v t * ((reciprocalTilt u v)⁻¹^(trueSites t).card *
      ((Fintype.card d:ℝ)*(σ t).purity)))/(m:ℝ) + l*Real.log (reciprocalTilt u v) ≤
      l*Real.log K - Real.log (1+k*u^2)/2 - Contact.binaryKL l v + η := by
  have hH : 0 < 1+k*u^2 := by positivity
  have hlpos : 0 < l := by rw [hl,hK]; positivity
  have hl1 : l < 1 := by
    rw [hl,hK,div_lt_one hH]
    linarith only [hu1]
  have upper := log_purity_upper W hcard horth ρ σ supp hmask hu hu1 hv hv1 hrad
  have scaled := (div_le_iff₀ (Nat.cast_pos.mpr hm : (0:ℝ)<m)).2
    (upper.trans_eq (mul_comm _ _))
  have kl := tilt_kl hu hu1 hv hv1 hlpos hl1
  have contact := Contact.bellContact k u hk hu hu1
  dsimp only at contact
  rw [←hK,←hl] at contact
  linarith only [scaled,kl,contact]

end Purity

end Nonadditivity.NonadditiveSingleWeight

end
end

section

/- CapacityGap.SMBinWidth -/
noncomputable section
namespace Nonadditivity.SMBinWidth

/-- Jensen remainder for the half moment of a log-ratio mismatch in bits. -/
def defect (x : ℝ) := Real.exp (Real.log 2 * x / 2) - 1 - Real.log 2 * x / 2

private theorem quadratic_bound {x : ℝ} (hx : -1 ≤ x) : x^2 ≤ 25 * defect x := by
  let a := Real.log 2 / 2
  let y := a*x
  have ha : (0.345 : ℝ) ≤ a := by dsimp [a]; linarith [Real.log_two_gt_d9]
  have ha' : a ≤ 0.35 := by dsimp [a]; linarith [Real.log_two_lt_d9]
  have hy : -0.35 ≤ y := by dsimp [y]; nlinarith [mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ x+1 by linarith)]
  have hpow := pow_le_pow_left₀ (show 0 ≤ 1+y/4 by linarith)
    (show 1+y/4 ≤ Real.exp (y/4) by linarith only [Real.add_one_le_exp (y/4)]) 4
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  rw [show (4:ℝ)*(y/4) = y by ring] at hpow
  have quad : (0.35:ℝ)*y^2 ≤ Real.exp y-1-y := by
    nlinarith only [hpow, mul_nonneg (show 0 ≤ y+0.35 by linarith) (sq_nonneg y), sq_nonneg (y^2)]
  have hcoeff : 1 ≤ 25*(0.35:ℝ)*a^2 := by nlinarith [sq_nonneg (a-0.345)]
  change x^2 ≤ 25*(Real.exp (Real.log 2*x/2)-1-Real.log 2*x/2)
  rw [show Real.log 2*x/2 = y by dsimp [y,a]; ring]
  have := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg x)
  dsimp [y] at quad ⊢
  nlinarith only [quad, this]

/-- Global clipped quadratic lower bound, including the negative tail. -/
theorem clipped_sq (x : ℝ) : (min |x| 1)^2 ≤ 25 * defect x := by
  by_cases hx : -1 ≤ x
  · exact (pow_le_pow_left₀ (le_min (abs_nonneg x) zero_le_one) (min_le_left ..) 2).trans
      ((sq_abs x).le.trans (quadratic_bound hx))
  have h := quadratic_bound (x := -1) le_rfl
  let v := Real.log 2 * (-1) / 2
  let u := Real.log 2 * x / 2
  have huv : u ≤ v := by
    dsimp [u,v]
    nlinarith [mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
      (show 0 ≤ -1-x by linarith)]
  have hv : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr (by dsimp [v]; linarith [Real.log_two_gt_d9])
  have H := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u-v)) (Real.exp_pos v).le
  rw [← Real.exp_add, show v+(u-v)=u by ring] at H
  change (-1:ℝ)^2 ≤ 25*(Real.exp v-1-v) at h
  change _ ≤ 25*(Real.exp u-1-u)
  rw [min_eq_right (by rw [abs_of_neg (show x < 0 by linarith)]; linarith : (1:ℝ) ≤ |x|)]
  nlinarith only [h,H,mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr huv)]

open Affinity Entropy
open scoped MatrixOrder ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Born probability of the ordered eigenvalue pair of the restored and masked states. -/
def pairMass (a b : DensityMatrix d) (r : d × d) : ℝ :=
  a.weights r.1 * mix (basis a) (basis b) r.1 r.2

private theorem pairMass_sum (a b : DensityMatrix d) : ∑ r, pairMass a b r = 1 := by
  simp only [Fintype.sum_prod_type, pairMass, ← Finset.mul_sum, mix_row, mul_one, a.weights_sum]

/-- Centering by log₂ K gives the bit mismatch used in (S15).
Pairs off positive support have zero Born mass under domination. -/
def mismatch (a b : DensityMatrix d) (K : ℝ) (r : d × d) : ℝ :=
  (Real.log (a.weights r.1) - Real.log (b.weights r.2) - Real.log K) / Real.log 2

/-- Finite upper bound on the mean defect, directly from relative entropy
and the sandwiched collision quantity, as in (S15). -/
theorem spectral_defect (a b : DensityMatrix d) (K : ℝ) {M : ℝ} (hd : a.matrix ≤ M • b.matrix) :
    ∑ r, pairMass a b r * defect (mismatch a b K r) ≤
      Real.exp (-Real.log K/2) * Real.sqrt (collision a b) - 1 -
        (relativeEntropy a b - Real.log K)/2 := by
  let F := Real.exp (-Real.log K/2)
  let v (r : d × d) := Real.log (a.weights r.1) - Real.log (b.weights r.2)
  have term (r : d × d) : pairMass a b r * defect (mismatch a b K r) =
      F*(pairMass a b r * Real.exp (v r/2)) - pairMass a b r -
      (pairMass a b r*v r - pairMass a b r*Real.log K)/2 := by
    have shift : Real.log 2 * mismatch a b K r / 2 = -Real.log K/2 + v r/2 := by
      unfold mismatch v
      field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2))]
      ring
    rw [defect, shift, Real.exp_add]
    dsimp [F]
    ring
  simp_rw [term]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, pairMass_sum,
    ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, pairMass_sum, one_mul]
  have he : ∑ r, pairMass a b r * Real.exp (v r/2) = halfMoment a b := by rw [Fintype.sum_prod_type]; rfl
  have hv : ∑ r, pairMass a b r * v r = relativeEntropy a b := by
    rw [Fintype.sum_prod_type, relativeEntropy_pairs]; rfl
  rw [he,hv]
  have := mul_le_mul_of_nonneg_left (positive_half_collision a b hd) (Real.exp_pos (-Real.log K/2)).le
  dsimp [F]
  linarith

end Nonadditivity.SMBinWidth

end
end

section

/- CapacityGap.SMFiniteBinEffect -/
noncomputable section
namespace Nonadditivity.SMFiniteBin
open Affinity Entropy Channels
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {L : Type*} [Fintype L] [DecidableEq L]

private theorem spectral_mul (U : unitary (Mat d)) (f g : d → ℝ) :
    spectral U f * spectral U g = spectral U (fun i => f i * g i) := by
  simp only [spectral, ← map_mul, Matrix.diagonal_mul_diagonal, Complex.ofReal_mul]

omit [Fintype L] in
private theorem disjoint_windows (a : DensityMatrix d) (τ : ℝ → Option L)
    {l j : L} (hl : l ≠ j) : window a τ l * window a τ j = 0 := by
  change spectral (basis a) (fun i => if τ (a.weights i) = some l then 1 else 0) *
    spectral (basis a) (fun i => if τ (a.weights i) = some j then 1 else 0) = 0
  rw [spectral_mul]
  have zero : (fun i => (if τ (a.weights i) = some l then (1:ℝ) else 0) *
      (if τ (a.weights i) = some j then 1 else 0)) = fun _ => 0 := by
    funext i
    split_ifs <;> simp_all
  rw [zero]
  simp [spectral]

private theorem trace_variance (a : DensityMatrix d) (X : Mat d) :
    (a.matrix*X).trace.re ^ 2 ≤ (a.matrix*(X*Xᴴ)).trace.re := by
  let v := (a.matrix*X).trace.re
  let Y := X - (v:ℂ) • (1 : Mat d)
  have nonneg := (RCLike.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg a.positive
    (Matrix.posSemidef_self_mul_conjTranspose Y))).1
  have starReal : (a.matrix*Xᴴ).trace.re = v := by
    have h := congrArg (fun B : Mat d => B.trace.re) (show (a.matrix*X)ᴴ=Xᴴ*a.matrix by
      rw [Matrix.conjTranspose_mul, a.positive.isHermitian.eq])
    simpa only [Function.comp_apply,Matrix.trace_conjTranspose, Complex.star_def,
      Complex.conj_re, Matrix.trace_mul_comm Xᴴ a.matrix, v] using h.symm
  have id : a.matrix*(Y*Yᴴ) = a.matrix*(X*Xᴴ) - (v:ℂ) • (a.matrix*Xᴴ) -
      (v:ℂ) • (a.matrix*X) + (v:ℂ) • ((v:ℂ) • a.matrix) := by
    simp only [Y, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, smul_sub]
    abel
  change 0 ≤ (a.matrix*(Y*Yᴴ)).trace.re at nonneg
  rw [id, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, a.normalized] at nonneg
  simp only [smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_one,starReal] at nonneg
  dsimp only [v] at *
  linarith only [nonneg]

/-- The Born acceptance of the successive projector test is at least the
square of the probability that a spectral pair has matching labels. -/
theorem binned_acceptance_sq (a b : DensityMatrix d) (τ υ : ℝ → Option L) :
    (agreedMass a b τ υ)^2 ≤ (a.matrix*binnedEffect a b τ υ).trace.re := by
  let P := window a τ
  let Q := window b υ
  let X := ∑ l, Q l*P l
  have self (z : DensityMatrix d) (s : ℝ → Option L) (l : L) :
      (window z s l)ᴴ = window z s l :=
    (Matrix.nonneg_iff_posSemidef.mp (window_effect z s l).1).isHermitian.eq
  have bin (l : L) : (a.matrix*(Q l*P l)).trace.re =
      ∑ i, ∑ j, (a.weights i * (if τ (a.weights i) = some l then 1 else 0)) *
        (if υ (b.weights j) = some l then 1 else 0) * mix (basis a) (basis b) i j := by
    rw [←Matrix.mul_assoc, Matrix.trace_mul_cycle]
    rw [←spectral_weights a]
    change (spectral (basis a) _ * spectral (basis a) _ * spectral (basis b) _).trace.re = _
    rw [spectral_mul, spectral_pair]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change ((if τ (a.weights i) = some l then (1:ℝ) else 0) * a.weights i) * _ * _ = _
    rw [mul_comm _ (a.weights i)]
    rfl
  have traceX : (a.matrix*X).trace.re = agreedMass a b τ υ := by
    simp only [X, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, bin, agreedMass]
    rfl
  have square : X*Xᴴ = binnedEffect a b τ υ := by
    simp only [X, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, P, Q, self, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    rw [Matrix.mul_sum, Finset.sum_eq_single l]
    · simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (window b υ l), (window_effect a τ l).2.2]
    · intro j _ hj
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (window b υ l), disjoint_windows a τ hj.symm]
      simp
    · simp
  rw [←traceX, ←square]
  exact trace_variance a X

end Nonadditivity.SMFiniteBin

end
end

section

/- CapacityGap.SMFiniteTilt -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt

open Affinity Collision Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder

/-- The normalized square-root overlap of two density matrices is at most one. -/
private theorem root_overlap_le_one {d : Type*} [Fintype d] [DecidableEq d]
    (a b : DensityMatrix d) : (root a * root b).trace.re ≤ 1 := by
  let X := root a - root b
  have herm : Xᴴ = X := by dsimp [X]; simp only [Matrix.conjTranspose_sub,
    (root_psd a).isHermitian.eq,(root_psd b).isHermitian.eq]
  have pos := (RCLike.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg).1
  change 0 ≤ (Xᴴ * X).trace.re at pos
  rw [herm] at pos
  dsimp only [X] at pos
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
    root_sq, a.normalized, b.normalized, Complex.one_re, Matrix.trace_mul_comm (root b) (root a)] at pos
  linarith only [pos]

/-- Nonnegativity of the order-two divergence for supported density matrices,
including singular references. The formal collision uses a pseudoinverse on support. -/
theorem one_le_collision {d : Type*} [Fintype d] [DecidableEq d] (a b : DensityMatrix d)
    {K : ℝ} (dom : a.matrix ≤ K • b.matrix) : 1 ≤ collision a b := by
  have jensen := jensen_affinity a b (kernel_orthogonality_of_le a b dom)
  have entropy := Real.exp_le_one_iff.mp (jensen.trans (root_overlap_le_one a b))
  have lower := (Real.one_le_exp (by linarith : 0 ≤ relativeEntropy a b / 2)).trans
    ((positive_half_jensen a b).trans (positive_half_collision a b dom))
  by_contra! contra
  rcases le_total (collision a b) 0 with z | positive
  · rw [Real.sqrt_eq_zero_of_nonpos z] at lower
    linarith only [lower]
  · nlinarith only [Real.sq_sqrt positive,lower,contra, sq_nonneg (Real.sqrt (collision a b)-1)]

end Nonadditivity.SMFiniteTilt

end
end

section

/- CapacityGap.SMFiniteBin -/
noncomputable section
namespace Nonadditivity.SMFiniteBin
open Affinity Entropy Channels SMBinWidth
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem pairMass_nonneg (a b : DensityMatrix d) (r : d × d) : 0 ≤ pairMass a b r :=
  mul_nonneg (a.weights_nonneg _) (Complex.normSq_nonneg _)

private theorem pairMass_total (a b : DensityMatrix d) : ∑ r, pairMass a b r = 1 := by
  simp only [Fintype.sum_prod_type, pairMass, ← Finset.mul_sum, mix_row, mul_one, a.weights_sum]

/-- Probability of a spectral pair staying in the same bin, averaged over
a uniform offset. Distances and the width are measured in bits. -/
def matchProb (a b : DensityMatrix d) (K ω : ℝ) : ℝ :=
  ∑ r, pairMass a b r * max (1 - |mismatch a b K r| / ω) 0

/-- Sharp finite acceptance and packing for a physical bin test. Choosing an
offset at least as good as its mean gives a single effect on the input space.
A zero eigenvalue of either state contributes no positive spectral-pair mass. -/
theorem spectral_test {J : Type*} [Fintype J] (T : KrausChannel d d J) (a : DensityMatrix d)
    {K ω D : ℝ} (hK : 0 < K) (hω : 0 < ω)
    (hfix : ∀ z, Commute (T.output a).matrix (T.kraus z)) (dom : a.matrix ≤ D • (T.output a).matrix) :
    let b := T.output a
    ∃ L : Mat d, 0 ≤ L ∧ L ≤ (2:ℝ)^(-ω) • (1 : Mat d) ∧
      T.map L ≤ K⁻¹ • (1 : Mat d) ∧
      (∀ X : Mat d, Commute a.matrix X → Commute b.matrix X → Commute L X) ∧
      (2:ℝ)^(-ω) * (matchProb a b K ω)^2 ≤ (a.matrix*L).trace.re := by
  classical
  let b := T.output a
  let width := ω * Real.log 2
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hp : 0 < width := mul_pos hω hlog
  let coord (s x : ℝ) := (Real.log x-Real.log s)/width
  let μ := pairMass a b
  obtain ⟨u, hu, cuts⟩ := exists_bin_offset μ
    (fun r => coord K (a.weights r.1)) (fun r => coord 1 (b.weights r.2)) (pairMass_nonneg a b)
  let key (s x : ℝ) := binIndex u (coord s x)
  let labels := Finset.univ.image (fun i => key K (a.weights i)) ∪
    Finset.univ.image (fun j => key 1 (b.weights j))
  have left (i : d) : key K (a.weights i) ∈ labels :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have right (j : d) : key 1 (b.weights j) ∈ labels :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let tag (s x : ℝ) : Option {l // l ∈ labels} :=
    if 0 < x then if h : key s x ∈ labels then some ⟨_, h⟩ else none else none
  let z (l : {l // l ∈ labels}) := Real.exp (width*((l.val:ℝ)-1+u))
  have endpoint (s x : ℝ) (hs : 0 < s) (hx : 0 < x) :
      s*Real.exp (width*((key s x : ℝ)-1+u)) ≤ x ∧
      x ≤ s*(Real.exp width*Real.exp (width*((key s x : ℝ)-1+u))) := by
    have ends := binIndex_endpoints hu (coord s x)
    have id : width * coord s x = Real.log (x/s) := by
      dsimp only [coord]
      rw [Real.log_div hx.ne' hs.ne']
      field_simp
    have he : s*Real.exp (width*coord s x) = x := by rw [id, Real.exp_log (div_pos hx hs), mul_div_cancel₀ _ hs.ne']
    constructor
    · calc _ ≤ s*Real.exp (width*coord s x) :=
             mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ends.1 hp.le)) hs.le
           _ = x := he
    · calc x = s*Real.exp (width*coord s x) := he.symm
           _ ≤ s*Real.exp (width*((key s x:ℝ)+u)) :=
             mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ends.2 hp.le)) hs.le
           _ = _ := by rw [←Real.exp_add]; congr 2; ring
  have cover (i : d) : tag K (a.weights i) = none → a.weights i = 0 := by
    intro h
    by_contra hn
    have pos := lt_of_le_of_ne (a.weights_nonneg i) (Ne.symm hn)
    simp [tag, pos, left] at h
  have lower (l) (i : d) (hl : tag K (a.weights i) = some l) : K*z l ≤ a.weights i := by
    by_cases pos : 0 < a.weights i
    · simp only [tag, if_pos pos, dif_pos (left i),Option.some.injEq] at hl
      subst l
      exact (endpoint _ _ hK pos).1
    · simp [tag, pos] at hl
  have upper (l) (j : d) (hl : tag 1 (b.weights j) = some l) : b.weights j ≤ Real.exp width*z l := by
    by_cases pos : 0 < b.weights j
    · simp only [tag, if_pos pos, dif_pos (right j),Option.some.injEq] at hl
      subst l
      simpa only [one_mul] using! (endpoint 1 _ zero_lt_one pos).2
    · simp [tag, pos] at hl
  let P := binnedEffect a b (tag K) (tag 1)
  let scale := (2:ℝ)^(-ω)
  have scalePos : 0 < scale := Real.rpow_pos_of_pos (by norm_num) _
  have scaleId : scale * Real.exp width = 1 := by
    rw [show scale = Real.exp (Real.log 2 * -ω) by exact Real.rpow_def_of_pos (by norm_num) _,
      ← Real.exp_add, show Real.log 2 * -ω + width = 0 by dsimp [width]; ring, Real.exp_zero]
  have facts := binned_local_test T a (tag K) (tag 1) z K width hK (fun _ => Real.exp_pos _) cover hfix lower upper
  have pack : T.map (scale • P) ≤ K⁻¹ • (1 : Mat d) := by
    change T.linearMap (scale • P) ≤ _
    rw [T.linearMap.map_smul_of_tower]
    calc _ ≤ scale • ((K⁻¹*Real.exp width) • (1 : Mat d)) :=
           smul_le_smul_of_nonneg_left facts.2.2.2 scalePos.le
         _ = _ := by rw [smul_smul, mul_left_comm, scaleId, mul_one]
  refine ⟨scale • P, smul_nonneg scalePos.le facts.1,
    smul_le_smul_of_nonneg_left facts.2.1 scalePos.le, pack,
    fun X ha hb => (FineWindow.binned_commutes a b _ _ X ha hb).smul_left scale, ?_⟩
  have keyDiff (r : d × d) : |coord K (a.weights r.1)-coord 1 (b.weights r.2)| =
      |mismatch a b K r|/ω := by
    simp only [coord, mismatch, Real.log_one, sub_zero, ←sub_div, abs_div, abs_of_pos hp, abs_of_pos hlog]
    rw [div_div, show Real.log (a.weights r.1)-Real.log K-Real.log (b.weights r.2) =
        Real.log (a.weights r.1)-Real.log (b.weights r.2)-Real.log K by ring]
    dsimp only [width]
    rw [mul_comm ω]
  have dis (i j : d) : (if tag K (a.weights i) = tag 1 (b.weights j) then 0 else μ (i,j)) =
      μ (i,j) * (if key K (a.weights i) = key 1 (b.weights j) then 0 else 1) := by
    by_cases hi : a.weights i = 0
    · simp [μ, pairMass, hi]
    by_cases hj : b.weights j = 0
    · simp [μ, pairMass, kernel_orthogonality_of_le a b dom i j
        (lt_of_le_of_ne (a.weights_nonneg i) (Ne.symm hi)) hj]
    have ha := lt_of_le_of_ne (a.weights_nonneg i) (Ne.symm hi)
    have hb := lt_of_le_of_ne (b.weights_nonneg j) (Ne.symm hj)
    by_cases eq : key K (a.weights i) = key 1 (b.weights j) <;> simp [tag, ha, hb, left, right, eq]
  have fail := disagreement_eq a b (tag K) (tag 1) cover
  change 1-agreedMass a b (tag K) (tag 1) = ∑ i, ∑ j, if tag K (a.weights i) = tag 1 (b.weights j) then 0 else μ (i,j) at fail
  simp_rw [dis] at fail
  simp_rw [keyDiff] at cuts
  change (∑ r, μ r * (if key K (a.weights r.1) = key 1 (b.weights r.2) then 0 else 1)) ≤ _ at cuts
  rw [Fintype.sum_prod_type] at cuts
  have total := pairMass_total a b
  change ∑ r, μ r = 1 at total
  have dual (r : d × d) : max (1-|mismatch a b K r|/ω) 0 = 1-min (|mismatch a b K r|/ω) 1 := by
    rcases le_total (|mismatch a b K r|/ω) 1 with h|h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_self]
  have raw : matchProb a b K ω = 1-∑ r, μ r*min (|mismatch a b K r|/ω) 1 := by
    simp only [matchProb, dual, mul_sub, mul_one, Finset.sum_sub_distrib, μ, pairMass_total]
  have hm := (show 0 ≤ matchProb a b K ω from Finset.sum_nonneg fun r _ =>
    mul_nonneg (pairMass_nonneg _ _ r) (le_max_right ..))
  have gain : matchProb a b K ω ≤ agreedMass a b (tag K) (tag 1) := by linarith only [raw, cuts, fail]
  have hit := (pow_le_pow_left₀ hm gain 2).trans (binned_acceptance_sq a b (tag K) (tag 1))
  change scale * (matchProb a b K ω)^2 ≤ (a.matrix*(scale • P)).trace.re
  simpa only [Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using mul_le_mul_of_nonneg_left hit scalePos.le

/-- The clipped-distance estimate, for every width in the stated range and
without a separate restriction on the size of the mean defect. -/
theorem match_from_defect {I : Type*} [Fintype I] (w ξ : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) {ω : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) :
    max (1 - 5*Real.sqrt (∑ i, w i * defect (ξ i)) / ω) 0 ≤
      ∑ i, w i * max (1 - |ξ i|/ω) 0 := by
  let φ := fun i => defect (ξ i)
  have nonneg (i : I) : 0 ≤ φ i := by have := clipped_sq (ξ i); dsimp [φ]; nlinarith only [this, sq_nonneg (min |ξ i| 1)]
  have each (i : I) : 1-5*Real.sqrt (φ i)/ω ≤ max (1-|ξ i|/ω) 0 := by
    have clipped : min |ξ i| 1 ≤ 5*Real.sqrt (φ i) := by
      nlinarith only [clipped_sq (ξ i), Real.sq_sqrt (nonneg i), Real.sqrt_nonneg (φ i),
        le_min (abs_nonneg (ξ i)) zero_le_one, sq_nonneg (5*Real.sqrt (φ i) + min |ξ i| 1)]
    by_cases small : |ξ i| ≤ 1
    · apply le_trans _ (le_max_left ..)
      apply sub_le_sub_left (div_le_div_of_nonneg_right _ hω.le)
      simpa only [min_eq_left small] using! clipped
    · apply le_trans _ (le_max_right ..)
      rw [sub_nonpos, le_div_iff₀ hω, one_mul]
      exact hω1.trans ((min_eq_right (le_of_not_ge small)) ▸ clipped)
  have pos : 0 ≤ ∑ i, w i * max (1-|ξ i|/ω) 0 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i) (le_max_right ..)
  refine max_le ?_ pos
  have lower := Finset.sum_le_sum (s:=Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (each i) (hw i)
  have term (i : I) : w i*(1-5*Real.sqrt (φ i)/ω) = w i - (5/ω)*(w i*Real.sqrt (φ i)) := by ring
  simp only [term, Finset.sum_sub_distrib, ←Finset.mul_sum, hn] at lower
  have jensen := MeanAcceptance.sqrt_mean w φ hw hn.le nonneg
  have scaled := mul_le_mul_of_nonneg_left jensen (div_nonneg (by norm_num : (0:ℝ)≤5) hω.le)
  dsimp only [φ] at lower scaled
  rw [show 5*Real.sqrt (∑ i, w i * defect (ξ i))/ω = (5/ω)*Real.sqrt (∑ i, w i * defect (ξ i)) by ring]
  linarith only [lower, scaled]

theorem omitted_probability {m : ℕ} (hm : 0 < m) {l : ℝ} (hl : 0 ≤ l) (hl' : l < 1) :
    (∀ j : (Fin m → Bool) × Fin m, 0 ≤ omittedWeight l j) ∧
      (∑ j : (Fin m → Bool) × Fin m, omittedWeight l j) = 1 := by
  have hd : 0 < (m:ℝ)*(1-l) := mul_pos (Nat.cast_pos.mpr hm) (sub_pos.mpr hl')
  refine ⟨fun j => div_nonneg ?_ hd.le, ?_⟩
  · split_ifs
    · exact le_rfl
    · exact Finset.prod_nonneg fun i _ => by cases j.1 i <;> simp [hl, sub_nonneg.mpr hl'.le]
  · have mass : ∑ b : Fin m → Bool, Tilt.maskMass l b = 1 := by
      simpa [Tilt.maskMass] using! Tilt.supportSurvival l (∅ : Finset (Fin m))
    have marginal (i : Fin m) :
        (∑ b : Fin m → Bool, if b i then 0 else Tilt.maskMass l b) = 1-l := by
      have retained : (∑ b : Fin m → Bool, Tilt.maskMass l b * (if b i then 1 else 0)) = l := by
        simpa [Tilt.maskMass] using! Tilt.supportSurvival l ({i} : Finset (Fin m))
      have flip (b : Fin m → Bool) : (if b i then 0 else Tilt.maskMass l b) =
          Tilt.maskMass l b - Tilt.maskMass l b * (if b i then 1 else 0) := by
        cases b i <;> simp
      simp only [flip, Finset.sum_sub_distrib, mass, retained]
    simp only [omittedWeight, ← Finset.sum_div, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [marginal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, div_self hd.ne']

/-- The three terms of (S19) on the actual eigenvalue-pair law. This
includes zero eigenvalues and uses the inverse-free domination hypothesis. -/
theorem spectral_defect_bounds (a b : DensityMatrix d) {K M : ℝ} (hK : 0 < K)
    (dom : a.matrix ≤ M • b.matrix) :
    let Δ := ∑ j, pairMass a b j * defect (mismatch a b K j)
    let x := collision a b / K
    let D := relativeEntropy a b / Real.log 2
    let v := Real.log 2 * (D - Real.logb 2 K)
    0 ≤ Δ ∧ Δ ≤ Real.sqrt x - 1 - v/2 ∧
      Real.sqrt x - 1 - v/2 ≤ (x-1-v)/2 := by
  intro Δ x D v
  have value : v = relativeEntropy a b - Real.log K := by
    dsimp only [v, D, Real.logb]
    field_simp
  have nonnegative : 0 ≤ collision a b := zero_le_one.trans (SMFiniteTilt.one_le_collision a b dom)
  have root : Real.exp (-Real.log K/2)*Real.sqrt (collision a b) = Real.sqrt x := by
    have rootK : Real.sqrt K = Real.exp (Real.log K/2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hK, mul_one_div]
    dsimp only [x]
    rw [show -Real.log K/2 = -(Real.log K/2) by ring, Real.exp_neg,
      ←rootK, Real.sqrt_div nonnegative, inv_mul_eq_div]
  refine ⟨Finset.sum_nonneg ?_, ?_, ?_⟩
  · intro j _
    apply mul_nonneg (mul_nonneg (a.weights_nonneg _) (Complex.normSq_nonneg _))
    unfold defect
    linarith only [Real.add_one_le_exp (Real.log 2 * mismatch a b K j / 2)]
  · simpa only [Δ, root, value] using! SMBinWidth.spectral_defect a b K dom
  · nlinarith only [sq_nonneg (Real.sqrt x-1),Real.sq_sqrt (div_nonneg nonnegative hK.le)]

/-- A normalized finite distribution of original mask/site pairs. The
returned effects are fixed by the mask with the tested site restored;
their packing is computed by the original mask channel on the same input.
The manuscript takes the normalized law in `omitted_probability`. Singular inputs are allowed. -/
theorem original_mask_test {p m : ℕ} [NeZero p] [Nonempty d] {I : Type*} [Fintype I]
    (S : PhysicalSprinkling.System p m d) (ρ : DensityMatrix d)
    (mask : I → Fin m → Bool) (site : I → Fin m)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    {K ω : ℝ} (hK : 0 < K) (hω : 0 < ω) (hω1 : ω ≤ 1) :
    let original := fun i => MaskAction.conditionalChannel (mask i) S.U
    let restored := fun i => MaskAction.conditionalChannel (Function.update (mask i) (site i) true) S.U
    let a := fun i => (restored i).output ρ
    let b := fun i => (original i).output ρ
    let Δ := ∑ i, w i * ∑ r, pairMass (a i) (b i) r * defect (mismatch (a i) (b i) K r)
    ∃ L : I → Mat d,
      (∀ i, 0 ≤ L i ∧ L i ≤ (2:ℝ)^(-ω) • (1 : Mat d) ∧
        (original i).map (L i) ≤ K⁻¹ • (1 : Mat d) ∧ (restored i).map (L i) = L i) ∧
      (2:ℝ)^(-ω) * (max (1 - 5*Real.sqrt Δ/ω) 0)^2 ≤
        ∑ i, w i * ((a i).matrix * L i).trace.re := by
  classical
  intro original restored a b Δ
  have maskId (i : I) : (fun j => mask i j && Function.update (mask i) (site i) true j) = mask i := by
    funext j
    by_cases same : j = site i
    · subst j; simp
    · rw [Function.update_of_ne same]; simp
  have erases (i : I) : (original i).output (a i) = b i := by
    rw [show (original i).output (a i) = _ from
      MaskIntersection.compose S.U S.W S.card S.orth S.conj _ _ ρ, maskId]
  have fixes (i : I) : (restored i).output (b i) = b i := by
    rw [show (restored i).output (b i) = _ from
      MaskIntersection.compose S.U S.W S.card S.orth S.conj _ _ ρ]
    simpa only [Bool.and_comm] using! congrArg
      (fun mask => (MaskAction.conditionalChannel mask S.U).output ρ) (maskId i)
  have tests (i : I) := spectral_test (original i) (a i) hK hω
    (MaskCore.mask_core_commutes S.U S.mul _ _) (D:=(p:ℝ)) (by
      rw [erases]; exact MaskAffinity.adjacent_domination S.U _ _ ρ)
  simp only [erases] at tests
  choose L lo hi pack comm hit using tests
  refine ⟨L, fun i => ⟨lo i, hi i, pack i, ?_⟩, ?_⟩
  · have hcomm (y) := comm i ((restored i).kraus y) (MaskCore.mask_core_commutes S.U S.mul _ ρ y)
      (by rw [←fixes i]; exact MaskCore.mask_core_commutes S.U S.mul _ (b i) y)
    let T := restored i
    have unital : T.map 1 = 1 := by
      have weights : (∑ _ : Fin m → ZMod p, ((1/(Fintype.card (Fin m → ZMod p):ℝ):ℝ):ℂ)) = 1 := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Complex.ofReal_div,Complex.ofReal_one,
          Complex.ofReal_natCast]
        field_simp [Fintype.card_ne_zero]
      have cancel (y : Fin m → ZMod p) : (S.U y : Mat d)*(S.U y : Mat d)ᴴ = 1 := Unitary.coe_mul_star_self _
      simp only [T,restored,MaskAction.conditionalChannel,KrausChannel.uniformUnitary,
        KrausChannel.randomUnitary_map,Matrix.mul_one,cancel,←Finset.sum_smul,weights,one_smul]
    calc
      _ = ∑ y, L i*(T.kraus y*1*(T.kraus y)ᴴ) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [Matrix.mul_one, ←Matrix.mul_assoc, (hcomm y).eq]
      _ = L i*T.map 1 := by simp only [KrausChannel.map, Matrix.mul_sum]
      _ = L i := by rw [unital,Matrix.mul_one]
  · let mass (j : I × (d × d)) := w j.1 * pairMass (a j.1) (b j.1) j.2
    let ξ (j : I × (d × d)) := mismatch (a j.1) (b j.1) K j.2
    have mw (j) : 0 ≤ mass j := mul_nonneg (hw _) (pairMass_nonneg _ _ _)
    have norm : ∑ j, mass j = 1 := by simp only [Fintype.sum_prod_type, mass, ←Finset.mul_sum,
      pairMass, mix_row, mul_one, DensityMatrix.weights_sum, hn]
    have h := match_from_defect mass ξ mw norm hω hω1
    have regroup (g : I → d × d → ℝ) : ∑ j, mass j * g j.1 j.2 =
        ∑ i, w i * ∑ r, pairMass (a i) (b i) r * g i r := by
      rw [Fintype.sum_prod_type]; simp only [mass, mul_assoc, Finset.mul_sum]
    rw [regroup (fun i r => defect (mismatch (a i) (b i) K r)),
      regroup (fun i r => max (1-|mismatch (a i) (b i) K r|/ω) 0)] at h
    let M := fun i => matchProb (a i) (b i) K ω
    let mean := ∑ i, w i * M i
    have hsq := pow_le_pow_left₀ (le_max_right _ 0) h 2
    change _ ≤ mean^2 at hsq
    have var := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => mul_nonneg (hw i) (sq_nonneg (M i - mean)))
    have term (i : I) : w i*(M i-mean)^2 = w i*(M i)^2 - (w i*M i)*(2*mean) + w i*mean^2 := by ring
    simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ←Finset.sum_mul, hn, one_mul] at var
    change 0 ≤ ((∑ i, w i * (M i)^2) - mean * (2*mean)) + mean^2 at var
    have average : mean^2 ≤ ∑ i, w i*(M i)^2 := by linarith only [var]
    calc
      _ ≤ (2:ℝ)^(-ω) * ∑ i, w i*(M i)^2 :=
        mul_le_mul_of_nonneg_left (hsq.trans average) (Real.rpow_nonneg (by norm_num) _)
      _ = ∑ i, w i*((2:ℝ)^(-ω) * (M i)^2) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hit i) (hw i)

end Nonadditivity.SMFiniteBin

end
end

section

/- CapacityGap.SMFiniteTiltFixed -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Affinity Collision Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder

/-- The gain in bits at the fixed mask, before averaging over masks. -/
def FixedMaskGain {p m : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
    (U : (Fin m → ZMod p) → unitary (Mat d)) (ρ : DensityMatrix d)
    (T : Fin m → Bool) {r : ℕ} (e : Fin r ≃ {i : Fin m // i ∉ trueSites T}) (J η : ℝ) : Prop :=
  (Real.log (Fintype.card d) - (coreState U ρ (trueSites T)).vonNeumann)/Real.log 2 +
    ∑ j, gain p η J⁻¹
      (collision (coreState U ρ (insert (e j).val (trueSites T))) (coreState U ρ (trueSites T))) ≤
    Real.logb 2 (exteriorMoment U ρ (trueSites T) e (Fintype.card d) J η)

end Nonadditivity.SMFiniteTilt

end
end

section

/- CapacityGap.SMFiniteTiltAverage -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt

open Affinity Collision Entropy Channels NonadditiveSingleWeight Finset
open scoped Matrix MatrixOrder ComplexOrder

private theorem inverse_tilt {u l η k p : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hl : 0 < l) (hl1 : l < 1) (hη : 0 < η) (hη1 : η < 1)
    (atContact : reciprocalTilt u l = p/k) :
    (reciprocalTilt u (l + (1-l)*η))⁻¹ = (k/p) * (l/(l+(1-l)*η)) * (1-η) := by
  let v := l+(1-l)*η
  have hv : 0 < v := add_pos_of_pos_of_nonneg hl (mul_nonneg (sub_nonneg.mpr hl1.le) hη.le)
  have complement : 1-v = (1-l)*(1-η) := by dsimp only [v]; ring
  have hv' := mul_pos (sub_pos.mpr hl1) (sub_pos.mpr hη1)
  have inv : (k/p) = (reciprocalTilt u l)⁻¹ := by rw [atContact, inv_div]
  change (reciprocalTilt u v)⁻¹ = (k/p)*(l/v)*(1-η)
  rw [inv]
  unfold reciprocalTilt
  rw [complement]
  field_simp [hu.ne', (sub_pos.mpr hu1).ne', hl.ne', (sub_pos.mpr hl1).ne', hv.ne', (sub_pos.mpr hη1).ne']

/-- Solving the stationary logarithmic budget gives the finite ratio without
a Taylor remainder. The masses sum to the fraction of omitted coordinates. -/
private theorem budget_to_ratio {I : Type*} [Fintype I] (w g : I → ℝ) {p k l η c δ : ℝ}
    (hk : 0 < k) (hl : 0 < l) (hl1 : l < 1) (hη : 0 < η)
    (mass : ∑ i, w i = 1-l)
    (ratio : (1-η+η*p*c)/(1-η) = 1+k*η/(1+((1-l)/l)*η))
    (budget : ∑ i, w i * gain p η c (g i) ≤ δ) :
    (∑ i, w i*(k*g i/p)) / (1-l) ≤
      k*(-Real.log (1-η)+Real.log 2*δ/(1-l)) / Real.log (1+k*η/(1+((1-l)/l)*η)) := by
  let L := Real.log (1+k*η/(1+((1-l)/l)*η))
  have hw := sub_pos.mpr hl1
  have shift : 0 < 1+((1-l)/l)*η :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (div_nonneg hw.le hl.le) hη.le)
  have hL : 0 < L := Real.log_pos (lt_add_of_pos_right _ (div_pos (mul_pos hk hη) shift))
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have point (x : ℝ) : Real.log 2 * gain p η c x = Real.log (1-η) + (x/p)*L := by
    unfold gain Real.logb
    rw [ratio]
    dsimp only [L]
    field_simp [hlog.ne']
  let avg := ∑ i, w i*(g i/p)
  have balance : (1-l)*Real.log (1-η) + avg*L ≤ Real.log 2*δ := by
    calc
      _ = ∑ i, w i*(Real.log (1-η)+(g i/p)*L) := by
        simp only [mul_add, sum_add_distrib, ←mul_assoc, ←sum_mul, mass, avg]
      _ = Real.log 2 * ∑ i, w i * gain p η c (g i) := by
        simp only [←point, mul_left_comm (w _) (Real.log 2), ←mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left budget hlog.le
  have num : (∑ i, w i*(k*g i/p)) = k*avg := by
    simp only [avg,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [num,le_div_iff₀ hL]
  rw [show k * avg / (1-l) * L = k*(avg*L)/(1-l) by ring,
    div_le_iff₀ hw]
  rw [show k * (-Real.log (1-η)+Real.log 2*δ/(1-l))*(1-l) =
    k*(Real.log 2*δ - (1-l)*Real.log (1-η)) by field_simp [hw.ne']; ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [balance]) hk.le

/-- With the collision gain at each original mask, the single radial moment suffices
for the normalized tilt even at singular inputs. No other moment
enters the change of measure. Here m is the total number of sites and
the log-moment slack and the resulting deficit are in bits. -/
theorem original_mask_tilt_of_fixed_gain {p m : ℕ} [NeZero p] {d : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d] (S : PhysicalSprinkling.System p m d)
    (ρ : DensityMatrix d) (hm : 0 < m) (r : (Fin m → Bool) → ℕ)
    (e : ∀ T, Fin (r T) ≃ {i : Fin m // i ∉ trueSites T})
    {k u l η slack : ℝ} (hk : 0 < k) (hu : 0 < u) (hu1 : u < 1)
    (hl : 0 < l) (hl1 : l < 1) (hη : 0 < η) (hη' : η ≤ 1/2)
    (rate : (p:ℝ)/k = 1 + ((p:ℝ)-1)*u)
    (contact : l = u*((p:ℝ)/k)/(1+((p:ℝ)-1)*u^2))
    (radial : ∑ v, u^(univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix*S.W v).trace ≤
      Real.exp ((m:ℝ)*(Real.log 2 * slack + Real.log (1+((p:ℝ)-1)*u^2)/2)))
    (fixed : ∀ T, FixedMaskGain S.U ρ T (e T) (reciprocalTilt u (l+(1-l)*η)) η) :
    let f := fun T => (Real.log (Fintype.card d)-(coreState S.U ρ (trueSites T)).vonNeumann)/Real.log 2
    let deficit := l*Real.logb 2 ((p:ℝ)/k) - Real.logb 2 (1+((p:ℝ)-1)*u^2)/2 + slack -
      (∑ T, Tilt.maskMass l T * f T)/m
    let G := fun T (j : Fin (r T)) => collision
      (coreState S.U ρ (insert ((e T) j).val (trueSites T))) (coreState S.U ρ (trueSites T))
    ((∑ T, Tilt.maskMass l T * ∑ j, k*G T j/p) / m)/(1-l) ≤
      k*(-Real.log (1-η)+Real.log 2*deficit/(1-l)) / Real.log (1+k*η/(1+((1-l)/l)*η)) := by
  classical
  intro f deficit G
  let μ := l+(1-l)*η
  let J := reciprocalTilt u μ
  let D := (Fintype.card d : ℝ)
  let H := 1+((p:ℝ)-1)*u^2
  let E := fun T => exteriorMoment S.U ρ (trueSites T) (e T) D J η
  let ψ := fun T => ∑ j, gain p η J⁻¹ (G T j)
  let w := Tilt.maskMass (m:=m) l
  let shift := fun T : Fin m → Bool => completionShift p J (trueSites T) (trueSites T)
  let adjusted := fun T => Real.exp (shift T) * E T
  have hη1 : η < 1 := by linarith only [hη']
  have hmpos : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hp1 : 0 ≤ (p:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p))
  have hμ : 0 < μ := add_pos_of_pos_of_nonneg hl (mul_nonneg (sub_nonneg.mpr hl1.le) hη.le)
  have hμ1 : μ < 1 := by dsimp only [μ]; nlinarith only [mul_pos (sub_pos.mpr hl1) (sub_pos.mpr hη1)]
  have hJ := reciprocalTilt_pos hu hu1 hμ hμ1
  have hul : u ≤ l := by
    rw [contact, rate, le_div_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (mul_nonneg hp1 (sq_nonneg u)) (sub_nonneg.mpr hu1.le)]
  have hJ1 := reciprocalTilt_one_le hu hμ1 (hul.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hl1.le) hη.le)))
  have hD : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hw (T) : 0 ≤ w T := prod_nonneg fun i _ => by cases T i <;> simp [hl.le, sub_nonneg.mpr hl1.le]
  have mass : ∑ T, w T = 1 := by simpa [w, Tilt.maskMass] using! Tilt.supportSurvival l (∅ : Finset (Fin m))
  have hE (T) : 0 < E T := exteriorMoment_pos S.U ρ _ _ hD hJ hη.le hη1
  have hA (T) : 0 < adjusted T := mul_pos (Real.exp_pos _) (hE T)
  have combined := true_tilted_moment S.U S.mul ρ trueSites r e (fun _ => Subset.rfl)
    hD.le hJ1 hl.le hl1.le hη.le hη1.le
  let big := ∑ T, Tilt.maskMass μ T * (J⁻¹^(trueSites T).card * (D*((MaskAction.conditionalChannel T S.U).output ρ).purity))
  change (∑ T, w T*adjusted T) ≤ big at combined
  have positive : 0 < ∑ T, w T * adjusted T := by
    apply sum_pos _ univ_nonempty
    intro T _
    exact mul_pos (prod_pos fun i _ => by cases T i <;> simp [hl,sub_pos.mpr hl1]) (hA T)
  have logBound := Real.log_le_log positive combined
  have jensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t:=univ) (w:=w) (p:=adjusted)
    (fun T _ => hw T) mass (fun T _ => hA T)
  simp only [smul_eq_mul] at jensen
  have hfixed (T) : shift T + (f T + ψ T) * Real.log 2 ≤ Real.log (adjusted T) := by
    have step := fixed T
    change f T + ψ T ≤ Real.log (E T)/Real.log 2 at step
    dsimp only [adjusted]
    rw [Real.log_mul (Real.exp_pos _).ne' (hE T).ne', Real.log_exp]
    exact add_le_add_right ((le_div_iff₀ hlog).mp step) _
  have total := (sum_le_sum (s:=univ) fun T _ => mul_le_mul_of_nonneg_left (hfixed T) (hw T)).trans (jensen.trans logBound)
  have split : (∑ T, w T*(shift T + (f T+ψ T) * Real.log 2)) =
      -((m:ℝ)*l)*Real.log J + ((∑ T, w T * f T)+(∑ T, w T*ψ T))*Real.log 2 := by
    simp only [shift, completionShift, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero,
      mul_add, add_mul, Finset.sum_add_distrib, mul_neg, neg_mul, Finset.sum_neg_distrib,
      ← mul_assoc, ← Finset.sum_mul]
    rw [show (∑ T, w T*((trueSites T).card:ℝ)) = (m:ℝ)*l from mean_trueSites_card m l]
  rw [split] at total
  have hmask (T : Fin m → Bool) (v : Fin m → ZMod p) :
      (((MaskAction.conditionalChannel T S.U).output ρ).matrix * S.W v).trace =
      if ∀ i ∈ univ.filter (fun i => v i ≠ 0), T i = true then (ρ.matrix*S.W v).trace else 0 := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using!
      MaskAction.conditional_coefficient S.U S.W S.conj T ρ.matrix v
  have station := stationary_purity S.W S.card S.orth ρ _ _ hmask hm hp1 hu hu1 hμ hμ1 rate contact radial
  change Real.log big/m+l*Real.log J ≤ l*Real.log ((p:ℝ)/k)-Real.log H/2-Contact.binaryKL l μ+Real.log 2*slack at station
  have drop := binaryKL_nonneg hl hl1 hμ hμ1
  have budget : (∑ T, w T*ψ T)/m ≤ deficit := by
    have B := mul_le_mul_of_nonneg_right station hmpos.le
    rw [add_mul, div_mul_cancel₀ _ hmpos.ne'] at B
    have D := mul_nonneg drop hmpos.le
    dsimp only [deficit, Real.logb]
    change _ ≤ l*(Real.log ((p:ℝ)/k)/Real.log 2) - (Real.log H/Real.log 2)/2 + slack - (∑ T, w T*f T)/m
    field_simp [hmpos.ne', hlog.ne']
    nlinarith only [B,D,total]
  let I := (T : Fin m → Bool) × Fin (r T)
  let prob (i : I) := w i.1/(m:ℝ)
  have sum_prob (v : I → ℝ) :
      ∑ i, prob i * v i = (∑ T, w T * ∑ j, v ⟨T,j⟩)/m := by
    rw [Fintype.sum_sigma]
    simp only [prob, Finset.mul_sum, Finset.sum_div]
    apply sum_congr rfl
    intro T _
    apply sum_congr rfl
    intro j _
    ring
  have indexCount (T : Fin m → Bool) : (r T : ℝ) = m - ((trueSites T).card:ℝ) := by
    have cnt := Fintype.card_congr (e T)
    simp only [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe] at cnt
    rw [cnt, Nat.cast_sub (by simpa using! (card_le_univ (trueSites T)))]
  have norm : ∑ i, prob i = 1-l := by
    have eq := sum_prob (fun _ => 1)
    simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at eq
    simp only [indexCount, mul_sub, sum_sub_distrib, ←sum_mul, mass, one_mul] at eq
    rw [show (∑ T, w T*((trueSites T).card : ℝ)) = (m:ℝ)*l from mean_trueSites_card m l] at eq
    rw [eq]; field_simp [hmpos.ne']
  have hContact := reciprocalTilt_contact ((p:ℝ)-1) u hp1 hu hu1
  rw [←rate, ←contact] at hContact
  have inv := inverse_tilt hu hu1 hl hl1 hη hη1 hContact
  have ratio : (1-η+η*(p:ℝ)*J⁻¹)/(1-η) = 1+k*η/(1+((1-l)/l)*η) := by
    change (1-η+η*(p:ℝ)*(reciprocalTilt u (l+(1-l)*η))⁻¹)/(1-η) = _
    rw [inv]
    have den : 0 < 1+((1-l)/l)*η :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (div_nonneg (sub_nonneg.mpr hl1.le) hl.le) hη.le)
    change 0 < l+(1-l)*η at hμ
    field_simp [hp.ne', hl.ne', hμ.ne', den.ne', (sub_pos.mpr hη1).ne']
  have result := budget_to_ratio prob (fun i => G i.1 i.2) hk hl hl1 hη norm ratio (δ:=deficit) (by
    rw [sum_prob]; exact budget)
  simpa only [sum_prob] using! result

end Nonadditivity.SMFiniteTilt

end
end


