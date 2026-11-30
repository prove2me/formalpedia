-- Prove2me | solution 1 for QuarticGauss390.EigenBound.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:14:54.414281+00:00
-- url     : https://prove2.me/submissions/5de548a3-fff3-4132-998b-66163a9a4dea

import Mathlib
import Definitions.hex_e4.hex_8a.Def_QuarticGauss390_EigenBound_CAR
import Definitions.hex_f5.hex_a3.Def_QuarticGauss390_EigenBound_Gaussian
import Definitions.hex_63.hex_13.Def_QuarticGauss390_EigenBound_Moments
import Theorems.hex_22.hex_1e.Thm_QuarticGauss390_EigenBound_corollary_2_8
import Theorems.hex_7a.hex_64.Thm_QuarticGauss390_EigenBound_lemma_2_6
import Theorems.hex_8a.hex_2b.Thm_QuarticGauss390_EigenBound_gaussian_isCompact
import Theorems.hex_d1.hex_c2.Thm_QuarticGauss390_EigenBound_vacuum_exists
open Matrix Filter Topology Set

namespace L31Aux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- second-derivative test (necessity) -/
theorem second_deriv_nonneg {f f1 : ℝ → ℝ} {c : ℝ} (hmin : ∀ t, f 0 ≤ f t)
    (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : HasDerivAt f1 c 0) : 0 ≤ c := by
  have h0 : f1 0 = 0 := by
    have : IsLocalMin f 0 := Filter.Eventually.of_forall hmin
    exact this.hasDerivAt_eq_zero (hf 0)
  by_contra hc
  push Not at hc
  have ht := (hasDerivAt_iff_tendsto_slope.1 hf1).eventually (Iio_mem_nhds hc)
  have ht' : ∀ᶠ s in 𝓝[>] (0:ℝ), slope f1 0 s < 0 :=
    nhdsWithin_mono _ (fun s (hs : (0:ℝ) < s) => ne_of_gt hs) ht
  obtain ⟨ε, hε, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 ht'
  have hε' : (0:ℝ) < ε := hε
  have hε2 : (0:ℝ) < ε / 2 := by linarith
  obtain ⟨c', hc', hslope⟩ := exists_hasDerivAt_eq_slope f f1 hε2
    (fun s _ => (hf s).continuousAt.continuousWithinAt) (fun s _ => hf s)
  have hneg : f1 c' < 0 := by
    have := hsub ⟨hc'.1, by linarith [hc'.2]⟩
    simp only [Set.mem_ofPred_eq, slope_def_field, h0, sub_zero] at this
    exact (div_neg_iff.1 this).elim (fun h => absurd h.2 (not_lt.2 hc'.1.le)) (fun h => h.1)
  rw [hslope, div_neg_iff] at hneg
  have := hmin (ε / 2)
  rcases hneg with h | h <;> linarith [h.1, h.2]

/-- derivative of star-dot product -/
theorem hasDerivAt_starDot {v w : ℝ → ι → ℂ} {v' w' : ι → ℂ} {t : ℝ}
    (hv : HasDerivAt v v' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => star (v s) ⬝ᵥ w s) (star (v t) ⬝ᵥ w' + star v' ⬝ᵥ w t) t := by
  have hvi := hasDerivAt_pi.1 hv
  have hwi := hasDerivAt_pi.1 hw
  have : HasDerivAt (fun s => ∑ i, star (v s i) * w s i)
      (∑ i, (star (v t i) * w' i + star (v' i) * w t i)) t := by
    apply HasDerivAt.fun_sum
    intro i _
    refine (((hvi i).star).mul (hwi i)).congr_deriv ?_
    ring
  refine this.congr_deriv ?_
  simp only [dotProduct, Pi.star_apply, Finset.sum_add_distrib]

theorem hasDerivAt_re {F : ℝ → ℂ} {F' : ℂ} {t : ℝ} (h : HasDerivAt F F' t) :
    HasDerivAt (fun s => (F s).re) F'.re t := by
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  exact this

noncomputable def mulVecCLM (X : Matrix ι ι ℂ) : (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => X *ᵥ v
      map_add' := fun v w => mulVec_add X v w
      map_smul' := fun c v => by
        simp only [RingHom.id_apply]
        rw [show c • v = (c : ℂ) • v from (Complex.coe_smul c v).symm, mulVec_smul,
          Complex.coe_smul] }

theorem hasDerivAt_mulVec (X : Matrix ι ι ℂ) {v : ℝ → ι → ℂ} {v' : ι → ℂ} {t : ℝ}
    (hv : HasDerivAt v v' t) : HasDerivAt (fun s => X *ᵥ v s) (X *ᵥ v') t := by
  have := (mulVecCLM X).hasFDerivAt.comp_hasDerivAt t hv
  exact this

section
open scoped Norms.Operator

theorem hd_exp_mulVec (X : Matrix ι ι ℂ) (g : ι → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X) *ᵥ g)
      (X *ᵥ (NormedSpace.exp (t • X) *ᵥ g)) t := by
  let L : Matrix ι ι ℂ →ₗ[ℝ] (ι → ℂ) :=
    { toFun := fun M => M *ᵥ g
      map_add' := fun M N => add_mulVec M N g
      map_smul' := fun c M => by simp [smul_mulVec] }
  let Lc : Matrix ι ι ℂ →L[ℝ] (ι → ℂ) := LinearMap.toContinuousLinearMap L
  have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) X t
  have h2 := Lc.hasFDerivAt.comp_hasDerivAt t h1
  exact h2.congr_deriv (by change (X * _) *ᵥ g = _; exact (mulVec_mulVec _ _ _).symm)

end

theorem exp_add_scalar (A : Matrix ι ι ℂ) (c : ℂ) :
    ∃ s : ℂ, NormedSpace.exp (A + c • (1 : Matrix ι ι ℂ)) = s • NormedSpace.exp A := by
  refine ⟨NormedSpace.exp c, ?_⟩
  have hc : Commute A (c • (1 : Matrix ι ι ℂ)) := (Commute.one_right A).smul_right c
  rw [Matrix.exp_add_of_commute _ _ hc]
  have h1 : (c • (1 : Matrix ι ι ℂ)) = Matrix.diagonal (fun _ => c) := by
    ext i j; simp [one_apply, diagonal_apply]
  rw [h1, Matrix.exp_diagonal, Pi.exp_def]
  have h2 : Matrix.diagonal (fun _ : ι => NormedSpace.exp c) = NormedSpace.exp c • (1 : Matrix ι ι ℂ) := by
    ext i j; simp [one_apply, diagonal_apply]
  rw [h2, Matrix.mul_smul, Matrix.mul_one]


theorem star_dot_mulVec (u w : ι → ℂ) (M : Matrix ι ι ℂ) :
    star u ⬝ᵥ (M *ᵥ w) = star (Mᴴ *ᵥ u) ⬝ᵥ w := by
  rw [dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]

theorem star_starDot (u w : ι → ℂ) : star (star u ⬝ᵥ w) = star w ⬝ᵥ u := by
  conv_rhs => rw [star_dotProduct]

end L31Aux

namespace L31Aux
open QuarticGauss390.EigenBound

theorem nsq_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ (star v ⬝ᵥ v).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [show star (v i) = (starRingEnd ℂ) (v i) from rfl, mul_comm, Complex.mul_conj]
  simp [Complex.normSq_nonneg]

theorem re_add_star (z : ℂ) : (z + star z).re = 2 * z.re := by
  simp [Complex.add_re, Complex.conj_re]; ring

theorem qOp_herm {n : ℕ} (C : CAR n) (s : Pair n) : (qOp C s)ᴴ = qOp C s := by
  unfold qOp
  have hne : s.1.2 ≠ s.1.1 := (ne_of_lt s.2).symm
  have h := C.anticomm s.1.2 s.1.1
  rw [if_neg hne] at h
  rw [conjTranspose_smul, conjTranspose_mul, (C.herm _).eq, (C.herm _).eq,
    eq_neg_of_add_eq_zero_left h]
  simp [Complex.conj_I]

theorem quadHam_herm {n : ℕ} (C : CAR n) (x : Pair n → ℝ) : (quadHam C x)ᴴ = quadHam C x := by
  unfold quadHam
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [conjTranspose_smul, qOp_herm]
  simp

theorem expect_pure {n : ℕ} (g : Vec n) (A : Op n) :
    expect (pureProj g) A = star g ⬝ᵥ (A *ᵥ g) := by
  simp only [expect, pureProj, trace, diag, mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Finset.mul_sum, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem cone_smul {n : ℕ} (C : CAR n) (s : ℂ) {v : Vec n} (hv : InGaussianCone C v) :
    InGaussianCone C (s • v) := by
  rcases hv with rfl | ⟨α, g, hg, rfl⟩
  · left; simp
  · right; exact ⟨s * α, g, hg, by rw [smul_smul]⟩

/-- closest point property of `a g` -/
theorem cone_dist {n : ℕ} (C : CAR n) (ψ : Vec n) (hψ : star ψ ⬝ᵥ ψ = 1) (a : ℝ) (ha0 : 0 < a)
    (hmax : ∀ g' : Vec n, IsGaussian C g' → ‖star g' ⬝ᵥ ψ‖ ≤ a)
    (v : Vec n) (hv : InGaussianCone C v) : 1 - a ^ 2 ≤ (star (ψ - v) ⬝ᵥ (ψ - v)).re := by
  rcases hv with rfl | ⟨α, g', hg', rfl⟩
  · simp [hψ]; positivity
  have hg1 : star g' ⬝ᵥ g' = 1 := hg'.1
  set b := star g' ⬝ᵥ ψ with hb
  have hbn : ‖b‖ ≤ a := hmax g' hg'
  have e1 : star ψ ⬝ᵥ g' = star b := by rw [hb, star_starDot]
  have hexp : star (ψ - α • g') ⬝ᵥ (ψ - α • g') =
      1 - (α * star b + star (α * star b)) + star α * α := by
    rw [star_sub, star_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, hψ, e1, ← hb, hg1]
    simp only [smul_eq_mul, star_mul', star_star]
    ring
  rw [hexp]
  have h1 : (star α * α).re = ‖α‖ ^ 2 := by
    rw [show star α = (starRingEnd ℂ) α from rfl, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have h2 : (α * star b).re ≤ ‖α‖ * a := by
    calc (α * star b).re ≤ ‖α * star b‖ := Complex.re_le_norm _
      _ = ‖α‖ * ‖b‖ := by rw [norm_mul, norm_star]
      _ ≤ ‖α‖ * a := mul_le_mul_of_nonneg_left hbn (norm_nonneg _)
  rw [Complex.add_re, Complex.sub_re, Complex.one_re, re_add_star, h1]
  nlinarith [sq_nonneg (‖α‖ - a)]

end L31Aux

namespace L31Aux
open QuarticGauss390.EigenBound

theorem first_deriv_zero {f f1 : ℝ → ℝ} (hmin : ∀ t, f 0 ≤ f t)
    (hf : ∀ t, HasDerivAt f (f1 t) t) : f1 0 = 0 :=
  (show IsLocalMin f 0 from Filter.Eventually.of_forall hmin).hasDerivAt_eq_zero (hf 0)

/-- The variational inequalities at the maximal-overlap Gaussian, for a fixed direction `u`. -/
theorem variational {n : ℕ} (hn : 2 ≤ n) (C : CAR n) (ψ : Vec n) (hψ : star ψ ⬝ᵥ ψ = 1)
    (g : Vec n) (hg : IsGaussian C g) (a : ℝ) (ha0 : 0 < a)
    (hmax : ∀ g' : Vec n, IsGaussian C g' → ‖star g' ⬝ᵥ ψ‖ ≤ a)
    (hξ : (star (ψ - (a : ℂ) • g) ⬝ᵥ (ψ - (a : ℂ) • g)).re = 1 - a ^ 2)
    (x : Pair n → ℝ) (μ : ℂ) (u : ℂ) :
    let ξ : Vec n := ψ - (a : ℂ) • g
    let Qh : Op n := quadHam C x - μ • (1 : Op n)
    let w : Vec n := (u • Qh) *ᵥ g
    let w2 : Vec n := (u • Qh) *ᵥ ((u • Qh) *ᵥ g)
    (star ξ ⬝ᵥ (-((a : ℂ) • w)) + star (star ξ ⬝ᵥ (-((a : ℂ) • w)))).re = 0 ∧
    0 ≤ (star ξ ⬝ᵥ (-((a : ℂ) • w2)) + star (star ξ ⬝ᵥ (-((a : ℂ) • w2)))).re +
      2 * (star ((a : ℂ) • w) ⬝ᵥ ((a : ℂ) • w)).re := by
  intro ξ Qh w w2
  set X : Op n := u • Qh with hX
  let h : ℝ → Vec n := fun t => NormedSpace.exp (t • X) *ᵥ g
  have hh : ∀ t, HasDerivAt h (X *ᵥ h t) t := fun t => hd_exp_mulVec X g t
  have h0 : h 0 = g := by simp [h]
  let r : ℝ → Vec n := fun t => ψ - (a : ℂ) • h t
  let r1 : ℝ → Vec n := fun t => -((a : ℂ) • (X *ᵥ h t))
  have hr : ∀ t, HasDerivAt r (r1 t) t := by
    intro t
    have := (hasDerivAt_const t ψ).sub ((hh t).const_smul (a : ℂ))
    exact this.congr_deriv (by simp [r1])
  have hr1 : ∀ t, HasDerivAt r1 (-((a : ℂ) • (X *ᵥ (X *ᵥ h t)))) t := by
    intro t
    exact ((hasDerivAt_mulVec X (hh t)).const_smul (a : ℂ)).neg
  let f : ℝ → ℝ := fun t => (star (r t) ⬝ᵥ r t).re
  let f1 : ℝ → ℝ := fun t => (star (r t) ⬝ᵥ r1 t + star (r1 t) ⬝ᵥ r t).re
  have hf : ∀ t, HasDerivAt f (f1 t) t := fun t => hasDerivAt_re (hasDerivAt_starDot (hr t) (hr t))
  have hf1 := hasDerivAt_re ((hasDerivAt_starDot (hr 0) (hr1 0)).add
    (hasDerivAt_starDot (hr1 0) (hr 0)))
  -- the curve stays in the cone
  have hmin : ∀ t, f 0 ≤ f t := by
    intro t
    have hf0 : f 0 = 1 - a ^ 2 := by simp only [f, r, h0]; exact hξ
    rw [hf0]
    apply cone_dist C ψ hψ a ha0 hmax
    have hsplit : t • X = (((t : ℂ) * u) • quadHam C x) + (-((t : ℂ) * u * μ)) • (1 : Op n) := by
      rw [hX, ← Complex.coe_smul, smul_smul]
      simp only [Qh, smul_sub, smul_smul]
      rw [neg_smul, sub_eq_add_neg]
    obtain ⟨s, hs⟩ := exp_add_scalar (((t : ℂ) * u) • quadHam C x) (-((t : ℂ) * u * μ))
    have hcone := corollary_2_8 hn C x ((t : ℂ) * u) ((a : ℂ) • g) (Or.inr ⟨a, g, hg, rfl⟩)
    have : (a : ℂ) • h t = s • (NormedSpace.exp (((t : ℂ) * u) • quadHam C x) *ᵥ ((a : ℂ) • g)) := by
      simp only [h, hsplit, hs, smul_mulVec, mulVec_smul, smul_comm s (a : ℂ)]
    rw [this]
    exact cone_smul C s hcone
  have hz := first_deriv_zero hmin hf
  have hpos := second_deriv_nonneg hmin hf hf1
  have hr0 : r 0 = ξ := by show ψ - (a : ℂ) • h 0 = ξ; rw [h0]
  have hXg : X *ᵥ h 0 = w := by rw [h0]
  have hXXg : X *ᵥ w = w2 := rfl
  simp only [f1, hr0, r1, hXg] at hz
  simp only [hr0, r1, hXg, hXXg] at hpos
  refine ⟨?_, ?_⟩
  · rw [show star (-((a : ℂ) • w)) ⬝ᵥ ξ = star (star ξ ⬝ᵥ (-((a : ℂ) • w))) from
      (star_starDot _ _).symm] at hz
    exact hz
  · have e1 : star (-((a : ℂ) • w)) ⬝ᵥ ξ = star (star ξ ⬝ᵥ (-((a : ℂ) • w))) := by
      rw [star_starDot]
    have e2 : star (-((a : ℂ) • w2)) ⬝ᵥ ξ = star (star ξ ⬝ᵥ (-((a : ℂ) • w2))) := by
      rw [star_starDot]
    have e3 : star (-((a : ℂ) • w)) ⬝ᵥ (-((a : ℂ) • w)) = star ((a : ℂ) • w) ⬝ᵥ ((a : ℂ) • w) := by
      simp
    rw [e2, e3] at hpos
    have : ∀ A B c : ℂ, (A + B + (B + c)).re = (A + c).re + 2 * B.re := by
      intro A B c; simp [Complex.add_re]; ring
    rw [this] at hpos
    exact hpos

end L31Aux

namespace L31Aux
open QuarticGauss390.EigenBound

theorem dot_smul2 {ι : Type} [Fintype ι] (a : ℝ) (u : ℂ) (v : ι → ℂ) :
    (star ((a : ℂ) • (u • v)) ⬝ᵥ ((a : ℂ) • (u • v))).re = a ^ 2 * ‖u‖ ^ 2 * (star v ⬝ᵥ v).re := by
  rw [star_smul, star_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul]
  have hu : star u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; rfl
  have ha : star (a : ℂ) = a := Complex.conj_ofReal a
  calc (star (a : ℂ) * (star u * ((a : ℂ) * (u * (star v ⬝ᵥ v))))).re
      = (((a ^ 2 * ‖u‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ v)).re := by
        congr 1; rw [ha, show ((a ^ 2 * ‖u‖ ^ 2 : ℝ) : ℂ) = (a : ℂ) ^ 2 * (star u * u) by rw [hu]; push_cast; ring]; ring
    _ = a ^ 2 * ‖u‖ ^ 2 * (star v ⬝ᵥ v).re := Complex.re_ofReal_mul _ _

theorem part2 {n : ℕ} (hn : 2 ≤ n) (C : CAR n) (ψ : Vec n) (hψ : IsState ψ)
    (g : Vec n) (hg : IsGaussian C g)
    (hmax : ∀ g' : Vec n, IsGaussian C g' → ‖star g' ⬝ᵥ ψ‖ ≤ ‖star g ⬝ᵥ ψ‖)
    (a : ℝ) (ha : star g ⬝ᵥ ψ = (a : ℂ)) (ha0 : 0 < a) (x : Pair n → ℝ) :
    let ξ : Vec n := ψ - (a : ℂ) • g
    let Q : Op n := quadHam C x
    star ξ ⬝ᵥ (Q *ᵥ g) = 0 ∧
    ‖star ξ ⬝ᵥ ((Q * Q) *ᵥ g)‖ ≤ a * variance (pureProj g) Q ∧
    a * variance (pureProj g) Q ≤ 2 * a * ∑ p, x p ^ 2 ∧
    ‖star g ⬝ᵥ ((Q * Q) *ᵥ ψ) / (a : ℂ) - star g ⬝ᵥ ((Q * Q) *ᵥ g)‖ ≤
      variance (pureProj g) Q ∧
    variance (pureProj g) Q ≤ 2 * ∑ p, x p ^ 2 := by
  intro ξ Q
  have hψψ : star ψ ⬝ᵥ ψ = 1 := hψ
  have hgg : star g ⬝ᵥ g = 1 := hg.1
  have hmax' : ∀ g' : Vec n, IsGaussian C g' → ‖star g' ⬝ᵥ ψ‖ ≤ a := by
    intro g' hg'
    have := hmax g' hg'
    rwa [ha, Complex.norm_real, Real.norm_of_nonneg ha0.le] at this
  have hψg : star ψ ⬝ᵥ g = a := by rw [← star_starDot, ha]; exact Complex.conj_ofReal a
  have hξg : star ξ ⬝ᵥ g = 0 := by
    simp only [ξ, star_sub, star_smul, sub_dotProduct, smul_dotProduct, hψg, hgg, smul_eq_mul,
      mul_one, Complex.conj_ofReal]
    rw [show star (a : ℂ) = a from Complex.conj_ofReal a, sub_self]
  have hξ : (star ξ ⬝ᵥ ξ).re = 1 - a ^ 2 := by
    have : star ξ ⬝ᵥ ξ = 1 - (a : ℂ) * a := by
      simp only [ξ, dotProduct_sub, dotProduct_smul]
      rw [show star (ψ - (a : ℂ) • g) ⬝ᵥ g = 0 from hξg]
      simp only [star_sub, star_smul, sub_dotProduct, smul_dotProduct, hψψ, ha, smul_eq_mul,
        show star (a : ℂ) = a from Complex.conj_ofReal a]
      ring
    rw [this]; simp [sq]
  have hQh : Qᴴ = Q := quadHam_herm C x
  set μ : ℂ := star g ⬝ᵥ (Q *ᵥ g) with hμdef
  have hμ : star μ = μ := by
    rw [hμdef, star_starDot, star_dot_mulVec, hQh]
  set Qh : Op n := Q - μ • (1 : Op n) with hQhdef
  have hQhv : ∀ v : Vec n, Qh *ᵥ v = Q *ᵥ v - μ • v := by
    intro v; rw [hQhdef, sub_mulVec, smul_mulVec, one_mulVec]
  have hQhH : Qhᴴ = Qh := by
    rw [hQhdef, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hQh, hμ]
  -- variance identification
  have hvar : variance (pureProj g) Q = (star (Qh *ᵥ g) ⬝ᵥ (Qh *ᵥ g)).re := by
    unfold variance
    rw [expect_pure g Q, ← hμdef, ← hQhdef, expect_pure, ← mulVec_mulVec, star_dot_mulVec, hQhH]
  have hV := variational hn C ψ hψψ g hg a ha0 hmax' hξ x μ
  set η0 := star ξ ⬝ᵥ (Q *ᵥ g) with hη0
  have hred : ∀ u : ℂ, star ξ ⬝ᵥ (-((a : ℂ) • ((u • Qh) *ᵥ g))) = -((a : ℂ) * (u * η0)) := by
    intro u
    rw [smul_mulVec, hQhv, dotProduct_neg, dotProduct_smul, dotProduct_smul, dotProduct_sub,
      dotProduct_smul, hξg]
    simp [hη0]
  have hfirst : ∀ u : ℂ, (u * η0).re = 0 := by
    intro u
    have h1 := (hV u).1
    rw [hred u, re_add_star] at h1
    have : ((a : ℂ) * (u * η0)).re = a * (u * η0).re := Complex.re_ofReal_mul _ _
    rw [Complex.neg_re, this] at h1
    have : a * (u * η0).re = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have hη : η0 = 0 := by
    have h1 := hfirst 1
    have h2 := hfirst Complex.I
    simp at h1 h2
    exact Complex.ext h1 h2
  -- second order
  set ζ := star ξ ⬝ᵥ ((Q * Q) *ᵥ g) with hζ
  have hred2 : ∀ u : ℂ, star ξ ⬝ᵥ (-((a : ℂ) • ((u • Qh) *ᵥ ((u • Qh) *ᵥ g)))) =
      -((a : ℂ) * (u ^ 2 * ζ)) := by
    intro u
    rw [smul_mulVec, smul_mulVec, mulVec_smul, hQhv, hQhv, mulVec_sub, mulVec_smul,
      dotProduct_neg, dotProduct_smul, dotProduct_smul, dotProduct_smul]
    simp only [dotProduct_sub, dotProduct_smul, ← hη0, hη, hξg, smul_eq_mul, mul_zero, sub_zero,
      mulVec_mulVec, ← hζ]
    ring
  have hν0 : 0 ≤ variance (pureProj g) Q := by rw [hvar]; exact nsq_nonneg _
  have hsecond : ‖ζ‖ ≤ a * variance (pureProj g) Q := by
    set u0 : ℂ := Complex.exp (((-(Complex.arg ζ / 2) : ℝ) : ℂ) * Complex.I) with hu0
    have hu0n : ‖u0‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hu0sq : u0 ^ 2 * ζ = (‖ζ‖ : ℂ) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I ζ]
      rw [hu0, sq, ← Complex.exp_add]
      have : Complex.exp ((((-(Complex.arg ζ / 2) : ℝ) : ℂ) * Complex.I) +
          (((-(Complex.arg ζ / 2) : ℝ) : ℂ) * Complex.I)) * (‖ζ‖ * Complex.exp (Complex.arg ζ * Complex.I))
          = ‖ζ‖ * Complex.exp ((((-(Complex.arg ζ / 2) : ℝ) : ℂ) * Complex.I) +
          (((-(Complex.arg ζ / 2) : ℝ) : ℂ) * Complex.I) + Complex.arg ζ * Complex.I) := by
        rw [Complex.exp_add _ (Complex.arg ζ * Complex.I)]; ring
      rw [this]
      have : (((-(Complex.arg ζ / 2) : ℝ) : ℂ) * Complex.I) +
          (((-(Complex.arg ζ / 2) : ℝ) : ℂ) * Complex.I) + Complex.arg ζ * Complex.I = 0 := by
        push_cast; ring
      rw [this, Complex.exp_zero, mul_one]
    have h2 := (hV u0).2
    rw [hred2 u0, re_add_star, smul_mulVec, dot_smul2, hu0n, ← hvar, hu0sq] at h2
    have : ((a : ℂ) * (‖ζ‖ : ℂ)).re = a * ‖ζ‖ := by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rw [Complex.neg_re, this] at h2
    nlinarith
  obtain ⟨-, -, h26⟩ := lemma_2_6 hn C g hg
  have hvb : variance (pureProj g) Q ≤ 2 * ∑ p, x p ^ 2 := by
    have := h26 x
    rw [this.1]; exact this.2
  refine ⟨hη, hsecond, ?_, ?_, hvb⟩
  · nlinarith
  · have hψdec : ψ = ξ + (a : ℂ) • g := by simp [ξ]
    have hcj : star g ⬝ᵥ ((Q * Q) *ᵥ ξ) = star ζ := by
      rw [star_dot_mulVec, conjTranspose_mul, hQh, hζ, star_starDot]
    have : star g ⬝ᵥ ((Q * Q) *ᵥ ψ) / (a : ℂ) - star g ⬝ᵥ ((Q * Q) *ᵥ g) = star ζ / (a : ℂ) := by
      conv_lhs => rw [hψdec]
      rw [mulVec_add, dotProduct_add, hcj, mulVec_smul, dotProduct_smul, smul_eq_mul]
      have : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
      field_simp
      ring
    rw [this, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg ha0.le,
      div_le_iff₀ ha0]
    linarith

end L31Aux

namespace L31Aux
open QuarticGauss390.EigenBound

def dsign {n : ℕ} (s : Fin n → Bool) (k : Fin (2 * n)) : ℝ :=
  if k.val % 2 = 1 ∧ s ⟨k.val / 2, by have := k.isLt; omega⟩ = true then -1 else 1

theorem dsign_sq {n : ℕ} (s : Fin n → Bool) (k : Fin (2 * n)) : dsign s k * dsign s k = 1 := by
  unfold dsign; split_ifs <;> norm_num

noncomputable def Osign {n : ℕ} (s : Fin n → Bool) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.diagonal (dsign s)

theorem Osign_orth {n : ℕ} (s : Fin n → Bool) :
    Osign s ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  unfold Osign
  rw [diagonal_transpose, diagonal_mul_diagonal]
  have : (fun i => dsign s i * dsign s i) = fun _ => (1 : ℝ) := by
    funext i; simp [dsign_sq]
  rw [this, diagonal_one]

theorem rotMaj_sign {n : ℕ} (C : CAR n) (s : Fin n → Bool) (a : Fin (2 * n)) :
    rotMajorana C (Osign s) a = ((dsign s a : ℝ) : ℂ) • C.c a := by
  unfold rotMajorana Osign
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [diagonal_apply_ne _ (Ne.symm hb)]
  · simp

theorem dsign_even {n : ℕ} (s : Fin n → Bool) (j : Fin n) : dsign s (evenIdx j) = 1 := by
  unfold dsign evenIdx; simp

theorem dsign_odd {n : ℕ} (s : Fin n → Bool) (j : Fin n) :
    dsign s (oddIdx j) = if s j = true then -1 else 1 := by
  unfold dsign oddIdx
  have h1 : (2 * j.val + 1) % 2 = 1 := by omega
  have h2 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin n) = j := by ext; simp; omega
  simp only [h1, true_and, h2]

noncomputable def Am {n : ℕ} (C : CAR n) (j : Fin n) : Op n :=
  (1 / 2 : ℂ) • (C.c (evenIdx j) + Complex.I • C.c (oddIdx j))
noncomputable def Bm {n : ℕ} (C : CAR n) (j : Fin n) : Op n :=
  (1 / 2 : ℂ) • (C.c (evenIdx j) - Complex.I • C.c (oddIdx j))

theorem rotAnn_sign {n : ℕ} (C : CAR n) (s : Fin n → Bool) (j : Fin n) :
    rotAnnihilation C (Osign s) j = if s j = true then Bm C j else Am C j := by
  unfold rotAnnihilation
  rw [rotMaj_sign, rotMaj_sign, dsign_even, dsign_odd]
  split_ifs <;> simp [Am, Bm, sub_eq_add_neg]

theorem eo_ne {n : ℕ} (j : Fin n) : evenIdx j ≠ oddIdx j := by
  unfold evenIdx oddIdx; intro h; have := congrArg Fin.val h; simp at this

theorem AB_BA {n : ℕ} (C : CAR n) (j : Fin n) : Am C j * Bm C j + Bm C j * Am C j = 1 := by
  have hp := C.anticomm (evenIdx j) (evenIdx j)
  have hq := C.anticomm (oddIdx j) (oddIdx j)
  have hpq := C.anticomm (evenIdx j) (oddIdx j)
  rw [if_pos rfl] at hp hq
  rw [if_neg (eo_ne j)] at hpq
  unfold Am Bm
  set p := C.c (evenIdx j)
  set q := C.c (oddIdx j)
  simp only [smul_mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub, smul_smul]
  have e1 : p * p = (1 : Op n) := by
    have : (2 : ℂ) • (p * p) = (2 : ℂ) • 1 := by rw [two_smul]; exact hp
    exact smul_right_injective _ (by norm_num) this
  have e2 : q * q = (1 : Op n) := by
    have : (2 : ℂ) • (q * q) = (2 : ℂ) • 1 := by rw [two_smul]; exact hq
    exact smul_right_injective _ (by norm_num) this
  rw [e1, e2, show q * p = -(p * q) from eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hpq)]
  simp only [smul_neg, Complex.I_mul_I]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem Am_ct {n : ℕ} (C : CAR n) (j : Fin n) : (Am C j)ᴴ = Bm C j := by
  unfold Am Bm
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_smul, (C.herm _).eq, (C.herm _).eq]
  simp [Complex.conj_I, sub_eq_add_neg]

theorem orth_of_ann {n : ℕ} (C : CAR n) (j : Fin n) (u v : Vec n)
    (hu : Am C j *ᵥ u = 0) (hv : Bm C j *ᵥ v = 0) : star u ⬝ᵥ v = 0 := by
  have : v = (Am C j * Bm C j + Bm C j * Am C j) *ᵥ v := by rw [AB_BA, one_mulVec]
  rw [this, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, hv, mulVec_zero,
    dotProduct_zero, zero_add, star_dot_mulVec, ← Am_ct, conjTranspose_conjTranspose, hu,
    star_zero, zero_dotProduct]

theorem linInd_of_orth {ι V : Type} [Fintype V] (v : ι → V → ℂ)
    (h0 : ∀ i j, i ≠ j → star (v i) ⬝ᵥ v j = 0) (h1 : ∀ i, star (v i) ⬝ᵥ v i = 1) :
    LinearIndependent ℂ v := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have := congrArg (fun w => star (v i) ⬝ᵥ w) hc
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero] at this
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [h0 i j (Ne.symm hj), mul_zero])
    (fun h => absurd hi h), h1, mul_one] at this
  exact this

theorem part1 {n : ℕ} (C : CAR n) (ψ : Vec n) (hψ : IsState ψ) :
    ∃ g : Vec n, IsGaussian C g ∧
      (∀ g' : Vec n, IsGaussian C g' → ‖star g' ⬝ᵥ ψ‖ ≤ ‖star g ⬝ᵥ ψ‖) ∧
      0 < ‖star g ⬝ᵥ ψ‖ := by
  have hne : {g : Vec n | IsGaussian C g}.Nonempty := by
    obtain ⟨g, hg1, hg2⟩ := vacuum_exists C 1 (one_mem _)
    exact ⟨g, hg1, 1, one_mem _, hg2⟩
  have hcont : Continuous fun g : Vec n => ‖star g ⬝ᵥ ψ‖ := by
    have : Continuous fun g : Vec n => ∑ i, star (g i) * ψ i := by fun_prop
    exact this.norm
  obtain ⟨g, hgS, hgmax⟩ := (gaussian_isCompact C).exists_isMaxOn hne hcont.continuousOn
  refine ⟨g, hgS, fun g' hg' => hgmax hg', ?_⟩
  by_contra hcon
  push Not at hcon
  have hall : ∀ g' : Vec n, IsGaussian C g' → star g' ⬝ᵥ ψ = 0 := by
    intro g' hg'
    have := (hgmax hg').trans hcon
    exact norm_le_zero_iff.1 this
  -- Fock family
  have hex : ∀ s : Fin n → Bool, ∃ g : Vec n, IsState g ∧
      ∀ j : Fin n, rotAnnihilation C (Osign s) j *ᵥ g = 0 :=
    fun s => vacuum_exists C (Osign s) (Osign_orth s)
  choose G hGs hGa using hex
  have hGg : ∀ s, IsGaussian C (G s) := fun s => ⟨hGs s, Osign s, Osign_orth s, hGa s⟩
  have horth : ∀ s t, s ≠ t → star (G s) ⬝ᵥ G t = 0 := by
    intro s t hst
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hst
    have hs := hGa s j
    have ht := hGa t j
    rw [rotAnn_sign] at hs ht
    cases hsj : s j <;> cases htj : t j <;> simp only [hsj, htj] at hj hs ht <;> simp at hs ht hj
    · exact orth_of_ann C j _ _ hs ht
    · rw [← star_starDot, orth_of_ann C j _ _ ht hs, star_zero]
  let v : Option (Fin n → Bool) → Vec n := fun o => o.elim ψ G
  have hli : LinearIndependent ℂ v := by
    apply linInd_of_orth
    · intro i j hij
      rcases i with _ | s <;> rcases j with _ | t
      · exact absurd rfl hij
      · show star ψ ⬝ᵥ G t = 0
        rw [← star_starDot, hall _ (hGg t), star_zero]
      · exact hall _ (hGg s)
      · exact horth s t (fun h => hij (by rw [h]))
    · intro i
      rcases i with _ | s
      · exact hψ
      · exact hGs s
  have hcard := hli.fintype_card_le_finrank
  simp [Module.finrank_fintype_fun_eq_card] at hcard

end L31Aux

open QuarticGauss390.EigenBound in
theorem solution {n : ℕ} (hn : 2 ≤ n) (C : CAR n) (ψ : Vec n) (hψ : IsState ψ) :
    (∃ g : Vec n, IsGaussian C g ∧
      (∀ g' : Vec n, IsGaussian C g' → ‖star g' ⬝ᵥ ψ‖ ≤ ‖star g ⬝ᵥ ψ‖) ∧
      0 < ‖star g ⬝ᵥ ψ‖) ∧
    (∀ g : Vec n, IsGaussian C g →
      (∀ g' : Vec n, IsGaussian C g' → ‖star g' ⬝ᵥ ψ‖ ≤ ‖star g ⬝ᵥ ψ‖) →
      ∀ a : ℝ, star g ⬝ᵥ ψ = (a : ℂ) → 0 < a →
      ∀ x : Pair n → ℝ,
        let ξ : Vec n := ψ - (a : ℂ) • g
        let Q : Op n := quadHam C x
        star ξ ⬝ᵥ (Q *ᵥ g) = 0 ∧
        ‖star ξ ⬝ᵥ ((Q * Q) *ᵥ g)‖ ≤ a * variance (pureProj g) Q ∧
        a * variance (pureProj g) Q ≤ 2 * a * ∑ p, x p ^ 2 ∧
        ‖star g ⬝ᵥ ((Q * Q) *ᵥ ψ) / (a : ℂ) - star g ⬝ᵥ ((Q * Q) *ᵥ g)‖ ≤
          variance (pureProj g) Q ∧
        variance (pureProj g) Q ≤ 2 * ∑ p, x p ^ 2) :=
  ⟨L31Aux.part1 C ψ hψ, fun g hg hmax a ha ha0 x => L31Aux.part2 hn C ψ hψ g hg hmax a ha ha0 x⟩
