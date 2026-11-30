-- Prove2me | Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
-- name    : RequestProject_MainMiddle
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T16:24:48.191119+00:00
-- url     : https://prove2.me/theorems/fc8b3598-c3d9-43f2-a570-7a7f8fa25709
-- title:
--   Main Middle
-- statement:
--   Definitions and structural lemmas for Main Middle, from Quanyu Tang and Zuoqin Wang (QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version; see pinned Apache-2.0 LICENSE and README.md)'s pinned Strict Dirichlet Pólya inequality for bounded simply connected planar domains development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
instance : StarModule ℝ (L2N →L[ℂ] L2N) :=
  ⟨fun a T => by
    change star ((a : ℂ) • T) = (a : ℂ) • star T
    rw [star_smul]
    simp⟩
instance : ContinuousStar (L2N →L[ℂ] L2N) :=
  ⟨(starL' ℝ (A := L2N →L[ℂ] L2N)).continuous⟩
section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
end
section
open Complex
end
section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
def coefOf (k : ℝ) (d : ℂ) : L2N →L[ℂ] L2N :=
  (d.re : ℂ) • opX k + (d.im : ℂ) • opY k
variable {G : ℂ → ℂ} (k : ℝ)
def dRad (G : ℂ → ℂ) (r θ : ℝ) : ℂ := exp (θ * I) * deriv G (r * exp (θ * I))
def dMix (G : ℂ → ℂ) (r θ : ℝ) : ℂ :=
  I * exp (θ * I) * deriv G (r * exp (θ * I)) +
    I * r * exp (θ * I) * exp (θ * I) * deriv (deriv G) (r * exp (θ * I))
end
section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
def rankOne (a : L2N) : L2N →L[ℂ] L2N := (innerSL ℂ a).smulRight a
variable {G : ℂ → ℂ} (k : ℝ)
def holVec (G : ℂ → ℂ) (k r θ : ℝ) : L2N :=
  (holH G k r * star (holR G k r)) (star (holW G k r θ) e0)
noncomputable def pairFun {n : ℕ} (u v : Fin n → L2N) (ω : Fin n → ℂ) : (L2N →L[ℂ] L2N) →L[ℂ] ℂ :=
  ∑ i, ω i • ((innerSL ℂ (u i)).comp (ContinuousLinearMap.apply ℂ L2N (v i)))
end
section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (k : ℝ)
end
section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
def IsHelmholtzOn (k : ℝ) (φ : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  ContDiffOn ℝ 2 φ Ω ∧ ∀ z ∈ Ω, Laplacian.laplacian φ z + (k : ℂ) ^ 2 * φ z = 0
end
section
open Set Filter Topology
def IsBesselSol (k : ℝ) (n : ℤ) (R : ℝ) (f f' : ℝ → ℂ) : Prop :=
  ∀ ρ ∈ Ioo 0 R, HasDerivAt f (f' ρ) ρ ∧
    HasDerivAt f' (-(f' ρ) / ρ - ((k : ℂ) ^ 2 - (n : ℂ) ^ 2 / (ρ : ℂ) ^ 2) * f ρ) ρ
end
section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
def angCoeff (g : ℂ → ℂ) (n : ℤ) (ρ : ℝ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, cexp (-(n * θ * I)) * g (ρ * cexp (θ * I))
def angCoeffD (g : ℂ → ℂ) (n : ℤ) (ρ : ℝ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
    cexp (-(n * θ * I)) * fderiv ℝ g (ρ * cexp (θ * I)) (cexp (θ * I))
def angCoeffD2 (g : ℂ → ℂ) (n : ℤ) (ρ : ℝ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
    cexp (-(n * θ * I)) * fderiv ℝ (fderiv ℝ g) (ρ * cexp (θ * I)) (cexp (θ * I)) (cexp (θ * I))
section Helmholtz
variable {k R : ℝ} {ψ : ℂ → ℂ}
end Helmholtz
end
section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
def fbWave (k : ℝ) (n : ℤ) : ℂ → ℂ := herglotzWave k (fourier n)
end
section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
end
section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
def cf (f : ℝ → ℂ) (m : ℤ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, cexp (-(m * θ * I)) * f θ
end
section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
def angCoeffT (g : ℂ → ℂ) (n : ℤ) (ρ : ℝ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
    cexp (-(n * θ * I)) * fderiv ℝ g (ρ * cexp (θ * I)) (cexp (θ * I) * I)
section Helmholtz
variable {k R : ℝ} {g : ℂ → ℂ}
end Helmholtz
section Approx
variable {k R : ℝ} {ψ : ℂ → ℂ}
end Approx
end
section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
def annulus (a b : ℝ) : Set ℂ := {z | a < ‖z‖ ∧ ‖z‖ < b}
section HelmholtzAnn
variable {k a b : ℝ} {ψ : ℂ → ℂ}
end HelmholtzAnn
end
section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
end
section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
end
section
open scoped InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Set Real Metric Complex Filter Topology
end
section
open scoped InnerProductSpace ComplexConjugate Manifold ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
end
section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology
def helmSymb (k : ℝ) (ξ : ℂ) : ℝ := 4 * π ^ 2 * ‖ξ‖ ^ 2 - k ^ 2
def helmDiv (k : ℝ) (F : ℂ → ℂ) (ξ : ℂ) : ℂ := F ξ / (helmSymb k ξ : ℂ)
end
section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
end
section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
def rungeBump0 (ρ1 r : ℝ) : ℝ := Real.smoothTransition (1 - r ^ 2 / ρ1 ^ 2)
def rungeBump (ρ1 : ℝ) (y : ℂ) : ℝ := rungeBump0 ρ1 ‖y‖
def truncDisk (u : ℂ → ℂ) (x : ℂ) (r : ℝ) : ℂ → ℂ := (closedBall x r).indicator u
end
section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
def pwL (ξ : ℂ) : ℂ →L[ℝ] ℂ := ((-(2 * π) : ℂ) * I) • (ofRealCLM.comp (innerSL ℝ ξ))
def planeWave (ξ : ℂ) (z : ℂ) : ℂ := cexp (pwL ξ z)
lemma IsHelmholtzOn.add {k : ℝ} {ψ φ : ℂ → ℂ} (hψ : IsHelmholtzOn k ψ univ)
    (hφ : IsHelmholtzOn k φ univ) : IsHelmholtzOn k (ψ + φ) univ := by
  refine ⟨hψ.1.add hφ.1, fun z hz => ?_⟩
  have h1 : ContDiffAt ℝ 2 ψ z := hψ.1.contDiffAt (isOpen_univ.mem_nhds hz)
  have h2 : ContDiffAt ℝ 2 φ z := hφ.1.contDiffAt (isOpen_univ.mem_nhds hz)
  rw [h1.laplacian_add h2]
  simp only [Pi.add_apply]
  linear_combination hψ.2 z hz + hφ.2 z hz
end
section
open Set Metric Complex Filter Topology
end
section
open scoped InnerProductSpace ComplexConjugate FourierTransform
open MeasureTheory Set Real Metric Complex Filter Topology
end
section
open MeasureTheory Set Real Metric Filter Topology
lemma integrableOn_ball_radial {g : ℝ → ℝ} (hg : Measurable g) {R C : ℝ}
    (hC : ∀ t ∈ Ioo 0 R, |t * g t| ≤ C) :
    IntegrableOn (fun y : ℂ => g ‖y‖) (ball 0 R) := by
  rw [← integrable_indicator_iff measurableSet_ball]
  have heq : (ball (0 : ℂ) R).indicator (fun y : ℂ => g ‖y‖) =
      fun y : ℂ => (Iio R).indicator g ‖y‖ := by
    funext y
    by_cases hy : ‖y‖ < R
    · simp [indicator_of_mem, hy, mem_ball_zero_iff.2 hy]
    · rw [indicator_of_notMem (by simpa using hy), indicator_of_notMem (by simpa using hy)]
  rw [heq, integrable_fun_norm_addHaar (volume : Measure ℂ)]
  simp only [Complex.finrank_real_complex, Nat.add_one_sub_one, pow_one, smul_eq_mul]
  have hR : IntegrableOn (fun _ : ℝ => |C|) (Ioc 0 R) := by
    by_cases h : 0 ≤ R
    · exact integrableOn_const (by simp [Real.volume_Ioc]) |>.mono_set subset_rfl
    · rw [Ioc_eq_empty (by linarith)]; exact integrableOn_empty
  have hsplit : Ioi (0 : ℝ) = Ioc 0 R ∪ Ioi (max 0 R) := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioc, max_lt_iff]
    constructor
    · intro ht; by_cases h : t ≤ R
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr ⟨ht, by linarith⟩
    · rintro (h | h) <;> linarith [h.1]
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono' hR ?_ ?_
    · exact (measurable_id.mul (hg.indicator measurableSet_Iio)).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
      by_cases htR : t < R
      · rw [indicator_of_mem (by simpa using htR), Real.norm_eq_abs]
        exact (hC t ⟨ht.1, htR⟩).trans (le_abs_self C)
      · rw [indicator_of_notMem (by simpa using htR)]
        simp
  · refine integrableOn_zero.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have : ¬ t < R := by simp only [mem_Ioi, max_lt_iff] at ht; linarith [ht.2]
    simp [indicator_of_notMem (show t ∉ Iio R by simpa using this)]
lemma t_mul_log_sq_le {t R : ℝ} (ht : t ∈ Ioo 0 R) : |t * Real.log t ^ 2| ≤ 4 + R ^ 3 := by
  rw [abs_of_nonneg (by have := ht.1; positivity)]
  rcases le_or_gt t 1 with h1 | h1
  · have h := Real.abs_log_mul_self_rpow_lt t (1 / 2) ht.1 h1 (by norm_num)
    have hs : (t ^ (1 / 2 : ℝ)) ^ 2 = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]; norm_num
    have h' : (Real.log t * t ^ (1 / 2 : ℝ)) ^ 2 < 4 := by
      have := abs_lt.1 h; nlinarith
    have hR : 0 ≤ R ^ 3 := pow_nonneg (by linarith [ht.1, ht.2]) 3
    calc t * Real.log t ^ 2 = (Real.log t * t ^ (1 / 2 : ℝ)) ^ 2 := by rw [mul_pow, hs]; ring
      _ ≤ 4 + R ^ 3 := by linarith
  · have hl : 0 ≤ Real.log t := Real.log_nonneg h1.le
    have hl' : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht.1).trans (by linarith)
    have h2 : Real.log t ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hl hl' 2
    have h3 : t ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ ht.1.le ht.2.le 3
    nlinarith [mul_le_mul_of_nonneg_left h2 ht.1.le]
lemma integrableOn_ball_log_norm_sq (R : ℝ) :
    IntegrableOn (fun y : ℂ => Real.log ‖y‖ ^ 2) (ball 0 R) :=
  integrableOn_ball_radial (g := fun t => Real.log t ^ 2) (Real.measurable_log.pow_const 2)
    fun _ ht => t_mul_log_sq_le ht
lemma integrableOn_ball_sub {g : ℂ → ℝ} {R : ℝ} (hg : IntegrableOn g (ball 0 R)) (w : ℂ) :
    IntegrableOn (fun η => g (w - η)) (ball w R) := by
  have hmp := Measure.measurePreserving_sub_left (volume : Measure ℂ) w
  have h := (hmp.integrableOn_comp_preimage (Homeomorph.subLeft w).measurableEmbedding).2 hg
  have hpre : (fun η => w - η) ⁻¹' ball 0 R = ball w R := by
    ext η; simp [dist_eq_norm, norm_sub_rev]
  rw [hpre] at h
  exact h
end
section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
structure BddSupp (f : ℂ → ℝ) (M ρ : ℝ) : Prop where
  meas : AEStronglyMeasurable f
  bdd : ∀ x, |f x| ≤ M
  supp : ∀ x, ρ < ‖x‖ → f x = 0
namespace BddSupp
variable {f : ℂ → ℝ} {M ρ : ℝ}
lemma eq_indicator (hf : BddSupp f M ρ) {s : Set ℂ} (hs : closedBall 0 ρ ⊆ s) (g : ℂ → ℝ) :
    (fun η => g η * f η) = fun η => s.indicator g η * f η := by
  funext η
  by_cases h : η ∈ s
  · simp [indicator_of_mem h]
  · have : ρ < ‖η‖ := by
      by_contra hc; exact h (hs (mem_closedBall_zero_iff.2 (not_lt.1 hc)))
    simp [hf.supp η this]
lemma integrable_mul (hf : BddSupp f M ρ) {g : ℂ → ℝ} {s : Set ℂ} (hsm : MeasurableSet s)
    (hgi : IntegrableOn g s) (hs : closedBall 0 ρ ⊆ s) :
    Integrable (fun η => g η * f η) := by
  rw [hf.eq_indicator hs g]
  exact (hgi.integrable_indicator hsm).mul_bdd hf.meas
    (c := M) (Eventually.of_forall fun x => by simpa using hf.bdd x)
end BddSupp
def logPot (f : ℂ → ℝ) (w : ℂ) : ℝ := ∫ η, Real.log ‖w - η‖ * f η
def gradKer (y : ℂ) : ℂ →L[ℝ] ℝ := (‖y‖ ^ 2)⁻¹ • innerSL ℝ y
def gradPot (f : ℂ → ℝ) (w : ℂ) : ℂ →L[ℝ] ℝ := ∫ η, f η • gradKer (w - η)
def logReg (ε : ℝ) (y : ℂ) : ℝ := Real.log (‖y‖ ^ 2 + ε ^ 2) / 2
def gradReg (ε : ℝ) (y : ℂ) : ℂ →L[ℝ] ℝ := (‖y‖ ^ 2 + ε ^ 2)⁻¹ • innerSL ℝ y
def logPotReg (ε : ℝ) (f : ℂ → ℝ) (w : ℂ) : ℝ := ∫ η, logReg ε (w - η) * f η
def gradPotReg (ε : ℝ) (f : ℂ → ℝ) (w : ℂ) : ℂ →L[ℝ] ℝ := ∫ η, f η • gradReg ε (w - η)
lemma ae_ne_point (w : ℂ) : ∀ᵐ η ∂(volume : Measure ℂ), η ≠ w := by
  have := (measure_eq_zero_iff_ae_notMem (μ := (volume : Measure ℂ)) (s := {w})).1
    (measure_singleton w)
  simpa using this
namespace BddSupp
variable {f : ℂ → ℝ} {M ρ : ℝ}
lemma abs (hf : BddSupp f M ρ) : BddSupp (fun x => |f x|) M ρ :=
  ⟨hf.meas.norm, fun x => by simpa using hf.bdd x, fun x hx => by simp [hf.supp x hx]⟩
end BddSupp
end
section
open MeasureTheory Set Real Metric Filter Topology
end
section
open MeasureTheory Set Real Metric Filter Topology
def logHolo (G : ℂ → ℝ) (a : ℂ → ℂ) (c w : ℂ) : ℝ :=
  ∫ η, G η * Real.log ‖1 + (w - c) * a η‖
def logHoloC (G : ℂ → ℝ) (a : ℂ → ℂ) (c w : ℂ) : ℂ :=
  ∫ η, (G η : ℂ) * Complex.log (1 + (w - c) * a η)
section
variable {G : ℂ → ℝ} {a : ℂ → ℂ} {A r : ℝ} {c : ℂ}
end
end
section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
def dirDeriv (h : ℂ → ℝ) (v : ℂ) : ℂ → ℝ := fun η => fderiv ℝ h η v
section C1
variable {h : ℂ → ℝ}
end C1
end
section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
def reflPot (F : ℂ → ℝ) (w : ℂ) : ℝ := ∫ η, Real.log ‖1 - conj η * w‖ * F η
def greenPot (F : ℂ → ℝ) (w : ℂ) : ℝ := (reflPot F w - logPot F w) / (2 * π)
def diskGreen (w η : ℂ) : ℝ := (Real.log ‖1 - conj η * w‖ - Real.log ‖w - η‖) / (2 * π)
def reflA (ρ : ℝ) (η : ℂ) : ℂ := if ‖η‖ ≤ ρ then -conj η else 0
variable {F : ℂ → ℝ} {M ρ : ℝ}
lemma norm_sub_le_norm_one_sub_conj_mul {w η : ℂ} (hw : ‖w‖ ≤ 1) (hη : ‖η‖ ≤ 1) :
    ‖w - η‖ ≤ ‖1 - conj η * w‖ := by
  have key : ‖1 - conj η * w‖ ^ 2 - ‖w - η‖ ^ 2 = (1 - ‖w‖ ^ 2) * (1 - ‖η‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
      Complex.one_im]
    ring
  have h1 : 0 ≤ (1 - ‖w‖ ^ 2) * (1 - ‖η‖ ^ 2) := by
    apply mul_nonneg <;> nlinarith [norm_nonneg w, norm_nonneg η]
  have : ‖w - η‖ ^ 2 ≤ ‖1 - conj η * w‖ ^ 2 := by linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
lemma diskGreen_bounds {w η : ℂ} (hw : ‖w‖ ≤ 1) (hη : ‖η‖ ≤ 1) (hne : w ≠ η) :
    0 ≤ diskGreen w η ∧ diskGreen w η ≤ (Real.log 2 - Real.log ‖w - η‖) / (2 * π) := by
  have hpos : 0 < ‖w - η‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h1 := norm_sub_le_norm_one_sub_conj_mul hw hη
  have h2 : ‖1 - conj η * w‖ ≤ 2 := by
    calc ‖1 - conj η * w‖ ≤ ‖(1 : ℂ)‖ + ‖conj η * w‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [norm_one, norm_mul, Complex.norm_conj]
        nlinarith [norm_nonneg w, norm_nonneg η]
  unfold diskGreen
  constructor
  · apply div_nonneg _ (by positivity)
    linarith [Real.log_le_log hpos h1]
  · apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [Real.log_le_log (hpos.trans_le h1) h2]
lemma measurable_diskGreen : Measurable (Function.uncurry diskGreen) := by
  unfold diskGreen Function.uncurry
  fun_prop
end
section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
instance isFiniteMeasure_restrict_ball (c : ℂ) (r : ℝ) :
    IsFiniteMeasure (volume.restrict (ball c r)) :=
  isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
lemma abs_integral_mul_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun x => |f x|) (g := fun x => |g x|) (μ := μ)
    (Eventually.of_forall fun x => abs_nonneg _) (Eventually.of_forall fun x => abs_nonneg _)
    (by rw [h2]; exact hf.abs) (by rw [h2]; exact hg.abs)
  have e1 : ∀ φ : α → ℝ, (∫ a, |φ a| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = √(∫ a, φ a ^ 2 ∂μ) := by
    intro φ
    rw [Real.sqrt_eq_rpow]
    congr 1
    congr 1; funext a
    rw [Real.rpow_two, sq_abs]
  rw [e1, e1] at h
  calc |∫ x, f x * g x ∂μ| ≤ ∫ x, |f x * g x| ∂μ := abs_integral_le_integral_abs
    _ = ∫ x, |f x| * |g x| ∂μ := by simp_rw [abs_mul]
    _ ≤ _ := h
lemma setIntegral_ball_sub (g : ℂ → ℝ) (w : ℂ) (R : ℝ) :
    ∫ η in ball w R, g (w - η) = ∫ y in ball (0 : ℂ) R, g y := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  have : (ball w R).indicator (fun η => g (w - η)) = fun η => (ball 0 R).indicator g (w - η) := by
    funext η
    by_cases h : η ∈ ball w R
    · have h' : w - η ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, norm_sub_rev]; exact mem_ball_iff_norm.1 h
      simp [indicator_of_mem h, indicator_of_mem h']
    · have h' : w - η ∉ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, norm_sub_rev]; exact fun h2 => h (mem_ball_iff_norm.2 h2)
      simp [indicator_of_notMem h, indicator_of_notMem h']
  rw [this, integral_sub_left_eq_self (fun y => (ball (0 : ℂ) R).indicator g y)]
def gBound (y : ℂ) : ℝ := (2 * Real.log 2 ^ 2 + 2 * Real.log ‖y‖ ^ 2) / (4 * π ^ 2)
lemma diskGreen_sq_le {w η : ℂ} (hw : ‖w‖ ≤ 1) (hη : ‖η‖ ≤ 1) (hne : w ≠ η) :
    diskGreen w η ^ 2 ≤ gBound (w - η) := by
  obtain ⟨h0, h1⟩ := diskGreen_bounds hw hη hne
  have h2 : diskGreen w η ^ 2 ≤ ((Real.log 2 - Real.log ‖w - η‖) / (2 * π)) ^ 2 :=
    pow_le_pow_left₀ h0 h1 2
  refine h2.trans ?_
  unfold gBound
  rw [div_pow, mul_pow, show (2 : ℝ) ^ 2 * π ^ 2 = 4 * π ^ 2 by ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [sq_nonneg (Real.log 2 + Real.log ‖w - η‖)]
lemma integrableOn_gBound (R : ℝ) : IntegrableOn gBound (ball 0 R) := by
  unfold gBound
  refine Integrable.div_const ?_ _
  exact (integrableOn_const (measure_ball_lt_top.ne)).add
    ((integrableOn_ball_log_norm_sq R).const_mul 2)
def greenL2Const : ℝ := ∫ y in ball (0 : ℂ) 2, gBound y
lemma measurable_diskGreen_left (w : ℂ) : Measurable (diskGreen w) := by
  unfold diskGreen
  fun_prop
lemma diskGreen_sq_integrable {w : ℂ} (hw : ‖w‖ ≤ 1) :
    IntegrableOn (fun η => diskGreen w η ^ 2) (ball 0 1) ∧
      ∫ η in ball (0 : ℂ) 1, diskGreen w η ^ 2 ≤ greenL2Const := by
  have hsub : ball (0 : ℂ) 1 ⊆ ball w 2 := by
    intro η hη
    rw [mem_ball_zero_iff] at hη
    rw [mem_ball, dist_eq_norm]
    calc ‖η - w‖ ≤ ‖η‖ + ‖w‖ := norm_sub_le _ _
      _ < 2 := by linarith
  have hgi : IntegrableOn (fun η => gBound (w - η)) (ball w 2) :=
    integrableOn_ball_sub (integrableOn_gBound 2) w
  have hgnn : ∀ y, 0 ≤ gBound y := fun y => by unfold gBound; positivity
  have hae : ∀ᵐ η ∂(volume.restrict (ball (0 : ℂ) 1)), ‖diskGreen w η ^ 2‖ ≤ gBound (w - η) := by
    have h1 := ae_restrict_of_ae (μ := volume) (s := ball (0 : ℂ) 1) (ae_ne_point w)
    filter_upwards [h1, ae_restrict_mem measurableSet_ball] with η hη hηD
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact diskGreen_sq_le hw (mem_ball_zero_iff.1 hηD).le (Ne.symm hη)
  have hint : IntegrableOn (fun η => diskGreen w η ^ 2) (ball 0 1) :=
    Integrable.mono' (hgi.mono_set hsub) ((measurable_diskGreen_left w).pow_const 2).aestronglyMeasurable hae
  refine ⟨hint, ?_⟩
  calc ∫ η in ball (0 : ℂ) 1, diskGreen w η ^ 2 ≤ ∫ η in ball (0 : ℂ) 1, gBound (w - η) :=
        setIntegral_mono_ae_restrict hint (hgi.mono_set hsub)
          (by filter_upwards [hae] with η hη; exact (le_abs_self _).trans (by simpa using hη))
    _ ≤ ∫ η in ball w 2, gBound (w - η) :=
        setIntegral_mono_set hgi (Eventually.of_forall fun η => hgnn _)
          (Eventually.of_forall hsub)
    _ = greenL2Const := setIntegral_ball_sub gBound w 2
lemma memLp_diskGreen {w : ℂ} (hw : ‖w‖ ≤ 1) :
    MemLp (diskGreen w) 2 (volume.restrict (ball 0 1)) :=
  (memLp_two_iff_integrable_sq (measurable_diskGreen_left w).aestronglyMeasurable).2
    (diskGreen_sq_integrable hw).1
def greenPotD (f : ℂ → ℝ) (w : ℂ) : ℝ := ∫ η in ball (0 : ℂ) 1, diskGreen w η * f η
lemma abs_greenPotD_le {f : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict (ball 0 1))) {w : ℂ}
    (hw : ‖w‖ ≤ 1) :
    |greenPotD f w| ≤ √greenL2Const * √(∫ η in ball (0 : ℂ) 1, f η ^ 2) := by
  refine (abs_integral_mul_le_sqrt (memLp_diskGreen hw) hf).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (diskGreen_sq_integrable hw).2)
    (Real.sqrt_nonneg _)
lemma stronglyMeasurable_greenPotD {f : ℂ → ℝ} (hf : StronglyMeasurable f) :
    StronglyMeasurable (greenPotD f) := by
  have h : StronglyMeasurable (fun p : ℂ × ℂ => diskGreen p.1 p.2 * f p.2) :=
    (measurable_diskGreen.stronglyMeasurable).mul (hf.comp_measurable measurable_snd)
  exact h.integral_prod_right' (ν := volume.restrict (ball (0 : ℂ) 1))
def DiskWeak (ρw : ℂ → ℝ) (k : ℝ) (v : ℂ → ℝ) : Prop :=
  ∀ (W : Set ℂ) (w : ℂ → ℝ), IsOpen W → closedBall 0 1 ⊆ W → ContDiffOn ℝ (⊤ : ℕ∞) w W →
    (∀ z ∈ sphere (0 : ℂ) 1, w z = 0) →
    ∫ z in ball (0 : ℂ) 1, v z * (Laplacian.laplacian w z + k ^ 2 * ρw z * w z) = 0
end
section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
lemma inner_Lp_eq (f g : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))) : ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂(volume.restrict (ball (0 : ℂ) 1)) := by
  rw [L2.inner_def]; simp [mul_comm]
lemma norm_Lp_sq_eq (f : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂(volume.restrict (ball (0 : ℂ) 1)) := by
  rw [← real_inner_self_eq_norm_sq, inner_Lp_eq]; simp [sq]
lemma memLp_mul_weight {a f : ℂ → ℝ} (ha : Measurable a) {A : ℝ}
    (hA : ∀ η ∈ ball (0 : ℂ) 1, |a η| ≤ A) (hf : MemLp f 2 (volume.restrict (ball (0 : ℂ) 1))) :
    MemLp (fun η => a η * f η) 2 (volume.restrict (ball (0 : ℂ) 1)) := by
  refine MemLp.of_le (hf.const_mul A) (ha.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with η hη
  simp only [Real.norm_eq_abs, abs_mul]
  have hA0 : |a η| ≤ |A| := (hA η hη).trans (le_abs_self A)
  exact mul_le_mul_of_nonneg_right hA0 (abs_nonneg _)
lemma integral_sq_mul_weight_le {a f : ℂ → ℝ} {A : ℝ}
    (hA : ∀ η ∈ ball (0 : ℂ) 1, |a η| ≤ A) (hf : MemLp f 2 (volume.restrict (ball (0 : ℂ) 1))) :
    ∫ η, (a η * f η) ^ 2 ∂(volume.restrict (ball (0 : ℂ) 1)) ≤ A ^ 2 * ∫ η, f η ^ 2 ∂(volume.restrict (ball (0 : ℂ) 1)) := by
  rw [← integral_const_mul]
  have hf2 : Integrable (fun η => f η ^ 2) (volume.restrict (ball (0 : ℂ) 1)) := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (hf2.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with η hη
  rw [mul_pow]
  have : a η ^ 2 ≤ A ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA η hη) 2
  exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
lemma integrable_diskGreen_mul {f : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict (ball (0 : ℂ) 1))) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Integrable (fun η => diskGreen w η * f η) (volume.restrict (ball (0 : ℂ) 1)) :=
  (memLp_diskGreen hw).integrable_mul hf
lemma greenPotD_congr_ae {f g : ℂ → ℝ} (h : f =ᵐ[(volume.restrict (ball (0 : ℂ) 1))] g) : greenPotD f = greenPotD g := by
  funext w
  unfold greenPotD
  refine integral_congr_ae ?_
  filter_upwards [h] with η hη; rw [hη]
lemma greenPotD_add {f g : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict (ball (0 : ℂ) 1))) (hg : MemLp g 2 (volume.restrict (ball (0 : ℂ) 1))) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : greenPotD (fun η => f η + g η) w = greenPotD f w + greenPotD g w := by
  unfold greenPotD
  rw [← integral_add (integrable_diskGreen_mul hf hw) (integrable_diskGreen_mul hg hw)]
  congr 1; funext η; ring
lemma greenPotD_smul (c : ℝ) (f : ℂ → ℝ) (w : ℂ) :
    greenPotD (fun η => c * f η) w = c * greenPotD f w := by
  unfold greenPotD
  rw [← integral_const_mul]
  congr 1; funext η; ring
variable {a : ℂ → ℝ} {A : ℝ}
def greenOpFun (a f : ℂ → ℝ) (w : ℂ) : ℝ := a w * greenPotD (fun η => a η * f η) w
lemma abs_greenOpFun_le (hA : ∀ η ∈ ball (0 : ℂ) 1, |a η| ≤ A) {f : ℂ → ℝ}
    (hf : MemLp f 2 (volume.restrict (ball (0 : ℂ) 1))) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (ha : Measurable a) :
    |greenOpFun a f w| ≤ A * (√greenL2Const * (A * √(∫ η, f η ^ 2 ∂(volume.restrict (ball (0 : ℂ) 1))))) := by
  unfold greenOpFun
  rw [abs_mul]
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA w hw)
  refine mul_le_mul (hA w hw) ?_ (abs_nonneg _) hA0
  refine (abs_greenPotD_le (memLp_mul_weight ha hA hf) (mem_ball_zero_iff.1 hw).le).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hA0, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (integral_sq_mul_weight_le hA hf)
lemma memLp_greenOpFun (ha : Measurable a) (hA : ∀ η ∈ ball (0 : ℂ) 1, |a η| ≤ A)
    {f : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict (ball (0 : ℂ) 1))) (hfm : StronglyMeasurable f) :
    MemLp (greenOpFun a f) 2 (volume.restrict (ball (0 : ℂ) 1)) := by
  refine MemLp.of_bound ?_ (A * (√greenL2Const * (A * √(∫ η, f η ^ 2 ∂(volume.restrict (ball (0 : ℂ) 1)))))) ?_
  · exact (ha.stronglyMeasurable.mul (stronglyMeasurable_greenPotD
      (ha.stronglyMeasurable.mul hfm))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    rw [Real.norm_eq_abs]; exact abs_greenOpFun_le hA hf hw ha
lemma greenOpFun_congr_ae {f g : ℂ → ℝ} (h : f =ᵐ[(volume.restrict (ball (0 : ℂ) 1))] g) : greenOpFun a f = greenOpFun a g := by
  unfold greenOpFun
  rw [greenPotD_congr_ae (f := fun η => a η * f η) (g := fun η => a η * g η)
    (by filter_upwards [h] with η hη; rw [hη])]
def greenOpLin (ha : Measurable a) (hA : ∀ η ∈ ball (0 : ℂ) 1, |a η| ≤ A) :
    Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1)) →ₗ[ℝ] Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1)) where
  toFun f := (memLp_greenOpFun ha hA (Lp.memLp f) (Lp.stronglyMeasurable f)).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.1 hw).le
    simp only [Pi.add_apply]
    rw [greenOpFun_congr_ae (Lp.coeFn_add f g)]
    unfold greenOpFun
    simp only [Pi.add_apply, mul_add]
    rw [greenPotD_add (memLp_mul_weight ha hA (Lp.memLp f)) (memLp_mul_weight ha hA (Lp.memLp g))
      hw1, mul_add]
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    refine Eventually.of_forall fun w => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [greenOpFun_congr_ae (Lp.coeFn_smul c f)]
    unfold greenOpFun
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (fun η => a η * (c * f η)) = fun η => c * (a η * f η) by funext η; ring,
      greenPotD_smul]
    ring
lemma greenOpLin_apply (ha : Measurable a) (hA : ∀ η ∈ ball (0 : ℂ) 1, |a η| ≤ A)
    (f : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))) : greenOpLin ha hA f =ᵐ[(volume.restrict (ball (0 : ℂ) 1))] greenOpFun a f :=
  MemLp.coeFn_toLp (memLp_greenOpFun ha hA (Lp.memLp f) (Lp.stronglyMeasurable f))
def greenOpBound (A : ℝ) : ℝ := √(volume.real (ball (0 : ℂ) 1)) * (A * (√greenL2Const * A))
lemma norm_greenOpLin_le (ha : Measurable a) (hA : ∀ η ∈ ball (0 : ℂ) 1, |a η| ≤ A)
    (f : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))) : ‖greenOpLin ha hA f‖ ≤ greenOpBound A * ‖f‖ := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 (mem_ball_self one_pos))
  have h := Lp.norm_le_of_ae_bound (f := greenOpLin ha hA f)
    (C := A * (√greenL2Const * (A * √(∫ η, f η ^ 2 ∂(volume.restrict (ball (0 : ℂ) 1)))))) (by positivity) (by
      filter_upwards [greenOpLin_apply ha hA f, ae_restrict_mem measurableSet_ball] with w hw hwD
      rw [hw, Real.norm_eq_abs]; exact abs_greenOpFun_le hA (Lp.memLp f) hwD ha)
  have e1 : (↑(measureUnivNNReal (volume.restrict (ball (0 : ℂ) 1))) : ℝ) ^ (ENNReal.toReal 2)⁻¹ =
      √(volume.real (ball (0 : ℂ) 1)) := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    · simp [measureUnivNNReal, Measure.real]
    · norm_num
  have e2 : √(∫ η, f η ^ 2 ∂(volume.restrict (ball (0 : ℂ) 1))) = ‖f‖ := by
    rw [← norm_Lp_sq_eq, Real.sqrt_sq (norm_nonneg _)]
  rw [e1, e2] at h
  refine h.trans (le_of_eq ?_)
  unfold greenOpBound; ring
def greenOp (ha : Measurable a) (hA : ∀ η ∈ ball (0 : ℂ) 1, |a η| ≤ A) :
    Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1)) →L[ℝ] Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1)) :=
  (greenOpLin ha hA).mkContinuous (greenOpBound A) (norm_greenOpLin_le ha hA)
end
section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
def logTr (t x : ℝ) : ℝ := Real.log (max x t)
def diskGreenTr (t : ℝ) (w η : ℂ) : ℝ :=
  (logTr t ‖1 - conj η * w‖ - logTr t ‖w - η‖) / (2 * π)
end
section
open MeasureTheory Set Real Metric Filter Topology
end
section
open MeasureTheory Set Real Metric Filter Topology
def WeakDirichletHelmholtz (F : ℂ → ℂ) (r k : ℝ) (u : ℂ → ℝ) : Prop :=
  ∀ (W : Set ℂ) (w : ℂ → ℝ), IsOpen W → F '' closedBall 0 r ⊆ W →
    ContDiffOn ℝ (⊤ : ℕ∞) w W → (∀ z ∈ F '' sphere 0 r, w z = 0) →
    ∫ z in F '' ball 0 r, u z * (Laplacian.laplacian w z + k ^ 2 * w z) = 0
end
section
open MeasureTheory Set Real Metric Filter Topology
def cutB (t : ℝ) (z : ℂ) : ℝ := Real.smoothTransition ((1 - ‖z‖ ^ 2) / t - 1)
def annLayer (t : ℝ) : Set ℂ := {z | 1 - 2 * t ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1}
def greenJ (Ψ W : ℂ → ℝ) (v z : ℂ) : ℝ := Ψ z * fderiv ℝ W z v - W z * fderiv ℝ Ψ z v
end
section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
def DiskNice (w : ℂ → ℝ) : Prop :=
  ∃ O : Set ℂ, IsOpen O ∧ closedBall (0 : ℂ) 1 ⊆ O ∧ ContDiffOn ℝ 2 w O ∧
    ∀ z ∈ sphere (0 : ℂ) 1, w z = 0
def gradInner (L M : ℂ →L[ℝ] ℝ) : ℝ := L 1 * M 1 + L Complex.I * M Complex.I
namespace DiskNice
variable {w v : ℂ → ℝ}
end DiskNice
section Tests
variable {q : ℂ → ℝ}
lemma test_memLp (hq : q ∈ testFunctions (ball (0 : ℂ) 1)) : MemLp q 2 (volume.restrict (ball (0 : ℂ) 1)) :=
  (hq.1.continuous.memLp_of_hasCompactSupport hq.2.1).restrict _
end Tests
def formB (p q : ℂ → ℝ) : ℝ := ∫ x in ball (0 : ℂ) 1, p x * greenPotD q x
structure WeightOK (a : ℂ → ℝ) (A : ℝ) : Prop where
  meas : Measurable a
  bound : ∀ η ∈ ball (0 : ℂ) 1, |a η| ≤ A
  pos : ∀ η ∈ ball (0 : ℂ) 1, 0 < a η
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun η => a η ^ 2) (ball 0 1)
section TestOps
variable {ψ : ℂ → ℝ}
end TestOps
end
section
open MeasureTheory Set Real Metric Filter Topology
def minmax (S : Submodule ℝ (ℂ → ℝ)) (R : (ℂ → ℝ) → ENNReal) (j : ℕ) : ENNReal :=
  ⨅ (V : Submodule ℝ (ℂ → ℝ)) (_ : V ≤ S) (_ : Module.finrank ℝ V = j),
    ⨆ (u : ℂ → ℝ) (_ : u ∈ V) (_ : u ≠ 0), R u
def massW (ρ : ℂ → ℝ) (u : ℂ → ℝ) : ENNReal := ∫⁻ z, ENNReal.ofReal (ρ z) * ‖u z‖ₑ ^ 2
def wRayleigh (ρ : ℂ → ℝ) (u : ℂ → ℝ) : ENNReal := dirichletEnergy u / massW ρ u
def pullbackLin (Ω : Set ℂ) (Φ : ℂ → ℂ) : (ℂ → ℝ) →ₗ[ℝ] (ℂ → ℝ) where
  toFun u := Ω.indicator (fun z => u (Φ z))
  map_add' u v := by
    simp only [Pi.add_apply]
    exact Set.indicator_add Ω _ _
  map_smul' c u := by
    simp only [Pi.smul_apply, RingHom.id_apply]
    exact Set.indicator_const_smul Ω c _
section Pullback
variable {Ω Ω' : Set ℂ} {Φ Ψ : ℂ → ℂ}
end Pullback
section Transport
variable {R0 : ℝ} {G : ℂ → ℂ}
def confWeight (G : ℂ → ℂ) (η : ℂ) : ℝ := ‖deriv G η‖ ^ 2
end Transport
end
section
open scoped InnerProductSpace
open Set Metric Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
end
section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
lemma memLp_weight_test (hw : WeightOK a A) {ψ : ℂ → ℝ}
    (hψ : ψ ∈ testFunctions (ball (0 : ℂ) 1)) : MemLp (fun η => a η * ψ η) 2 (volume.restrict (ball (0 : ℂ) 1)) :=
  memLp_mul_weight hw.meas hw.bound (test_memLp hψ)
def weightLp (hw : WeightOK a A) {ψ : ℂ → ℝ} (hψ : ψ ∈ testFunctions (ball (0 : ℂ) 1)) :
    Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1)) :=
  (memLp_weight_test hw hψ).toLp _
end
end
end


