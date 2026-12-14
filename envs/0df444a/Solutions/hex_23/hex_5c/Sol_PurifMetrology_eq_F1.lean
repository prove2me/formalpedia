-- Prove2me | solution 1 for PurifMetrology.eq_F1
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:09:03.153005+00:00
-- url     : https://prove2.me/submissions/2e948aa5-8d00-47de-8d4b-f5b0aafe511f

import Mathlib
import Definitions.hex_51.hex_10.Def_PurifMetrology_Cf
import Definitions.hex_15.hex_ee.Def_PurifMetrology_hcrb
import Definitions.hex_ad.hex_ee.Def_PurifMetrology_Regularity
import Definitions.hex_b5.hex_4a.Def_PurifMetrology_purification

namespace ZhouDer
open Matrix PurifMetrology
lemma d_proj {ι n : Type*} [Fintype ι] [DecidableEq ι]
    {v : EuclideanSpace ℝ ι → n → ℂ} {w : n → ℂ} {z : EuclideanSpace ℝ ι} {i : ι}
    (hd : ∀ a, HasLineDerivAt ℝ (fun x => v x a) (w a) z (EuclideanSpace.single i 1))
    (a b : n) :
    HasLineDerivAt ℝ (fun x => proj (v x) a b)
      ((vecMulVec w (star (v z)) + vecMulVec (v z) (star w)) a b)
      z (EuclideanSpace.single i 1) := by
  unfold HasLineDerivAt at *
  simpa only [zero_smul, add_zero] using! (hd a).fun_mul (hd b).star
end ZhouDer

namespace ZhouEnv
open Matrix
lemma outer_times {n : Type*} [Fintype n] (u v w : n → ℂ) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [vecMulVec_mulVec]
  funext j
  exact mul_comm _ _
end ZhouEnv

namespace ZhouKernel
open Matrix PurifMetrology Filter
open scoped Topology ComplexOrder

/-- Every vector in the kernel of a positive sum of rank-one operators is
orthogonal to each of the generating vectors. -/
lemma orth {n κ : Type*} [Fintype n] [Fintype κ] (V : κ → n → ℂ) (u : n → ℂ)
    (hu : (∑ k, proj (V k)) *ᵥ u = 0) (k : κ) : star (V k) ⬝ᵥ u = 0 := by
  have hz : (∑ j, star u ⬝ᵥ (proj (V j) *ᵥ u)) = 0 := by
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, hu, dotProduct_zero]
  have hnn (j : κ) (_ : j ∈ Finset.univ) : 0 ≤ star u ⬝ᵥ (proj (V j) *ᵥ u) :=
    (Matrix.posSemidef_vecMulVec_self_star (V j)).dotProduct_mulVec_nonneg _
  have he := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz k (Finset.mem_univ k)
  rw [proj, ZhouEnv.outer_times, dotProduct_smul, smul_eq_mul, Matrix.star_dotProduct u] at he
  exact (mul_eq_zero.mp he).elim id (fun h => star_eq_zero.mp h)

/-- Differentiating a local Gram factorization gives a Hermitian variation
whose compression to the kernel vanishes. -/
lemma local_gram {ι n κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [Fintype κ]
    {A : EuclideanSpace ℝ ι → Matrix n n ℂ} {x : EuclideanSpace ℝ ι}
    (V : κ → EuclideanSpace ℝ ι → n → ℂ)
    (heq : ∀ᶠ y in 𝓝 x, A y = ∑ k, proj (V k y))
    (hd : ∀ k a, DifferentiableAt ℝ (fun y => V k y a) x) :
    (A x).PosSemidef ∧ (∀ i, (pderiv A x i).IsHermitian) ∧
      (∀ i (u v : n → ℂ), A x *ᵥ u = 0 → A x *ᵥ v = 0 →
        star u ⬝ᵥ (pderiv A x i *ᵥ v) = 0) := by
  have he := heq.self_of_nhds
  let W (i : ι) (k : κ) := pderivVec (V k) x i
  have hD (i : ι) : pderiv A x i = ∑ k,
      (vecMulVec (W i k) (star (V k x)) + vecMulVec (V k x) (star (W i k))) := by
    ext a b : 1
    rw [Matrix.sum_apply, pderiv, Matrix.of_apply]
    apply HasLineDerivAt.lineDeriv
    have hsum : HasLineDerivAt ℝ (fun y => ∑ k, proj (V k y) a b)
        (∑ k, (vecMulVec (W i k) (star (V k x)) + vecMulVec (V k x) (star (W i k))) a b)
        x (EuclideanSpace.single i 1) := by
      unfold HasLineDerivAt
      apply HasDerivAt.fun_sum
      intro k _
      exact ZhouDer.d_proj (v := V k) (w := W i k) (i := i) (z := x)
        (fun c => (hd k c).lineDifferentiableAt.hasLineDerivAt) a b
    apply hsum.congr_of_eventuallyEq
    filter_upwards [heq] with y hy
    rw [hy, Matrix.sum_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    exact Matrix.posSemidef_sum _ fun k _ => posSemidef_vecMulVec_self_star (V k x)
  · intro i
    rw [hD, IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [conjTranspose_add, conjTranspose_vecMulVec, star_star, add_comm]
  · intro i u v hu hv
    rw [he] at hu hv
    rw [hD, sum_mulVec, dotProduct_sum]
    apply Finset.sum_eq_zero
    intro k _
    have h₁ := orth (fun j => V j x) u hu k
    have h₂ := orth (fun j => V j x) v hv k
    rw [add_mulVec, ZhouEnv.outer_times, ZhouEnv.outer_times, h₂, zero_smul, zero_add,
      dotProduct_smul, Matrix.star_dotProduct u, h₁, star_zero, smul_zero]

variable {m d r : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1)))}
    {f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ)}
    {H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ}
    {θ : EuclideanSpace ℝ (Fin m)} {φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))}

theorem mixed (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e) (hθ : θ ∈ Θ) :
    (ρ θ).PosSemidef ∧ (∀ i, (pderiv ρ θ i).IsHermitian) ∧
      (∀ i (u v : Fin d → ℂ), ρ θ *ᵥ u = 0 → ρ θ *ᵥ v = 0 →
        star u ⬝ᵥ (pderiv ρ θ i *ᵥ v) = 0) := by
  let V (k : Fin d) (x : EuclideanSpace ℝ (Fin m)) :=
    if k.val < r then (Real.sqrt (lam k x) : ℂ) • e k x else 0
  apply local_gram V
  · filter_upwards [hΘo.eventually_mem hθ] with y hy
    rw [hS.decomp y hy]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.val < r
    · have hsq : (Real.sqrt (lam k y) : ℂ) ^ 2 = lam k y := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (hS.pos y hy k hk).le]
      simp only [V, if_pos hk, proj, star_smul, Complex.star_def, Complex.conj_ofReal,
        smul_vecMulVec, vecMulVec_smul, smul_smul, ← sq, hsq]
    · simp [V, hk, proj, hS.zero y hy k (le_of_not_gt hk)]
  · intro k a
    by_cases hk : k.val < r
    · have hl := ((hS.smooth_lam k).contDiffAt (hΘo.mem_nhds hθ)).differentiableAt (by norm_num)
      have he := ((hS.smooth_e k a).contDiffAt (hΘo.mem_nhds hθ)).differentiableAt (by norm_num)
      simp only [V, if_pos hk]
      exact (Complex.ofRealCLM.differentiableAt.comp θ (hl.sqrt (hS.pos θ hθ k hk).ne')).mul he
    · simp only [V, if_neg hk]
      exact differentiableAt_const _

end ZhouKernel

namespace ZhouWeight
open Matrix PurifMetrology
open scoped MatrixOrder

lemma sqrt_spectral {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.PosSemidef) : CFC.sqrt W = hW.isHermitian.cfc Real.sqrt := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ W hW.nonneg, hW.isHermitian.cfc_eq]
  congr 1
  funext x
  simp [Real.coe_sqrt]
  rcases le_total 0 x with h|h
  · rw [max_eq_left h]
  rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]

lemma sum_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.PosSemidef) : (CFC.sqrt W).trace =
      ∑ i, Real.sqrt (hW.isHermitian.eigenvalues i) := by
  rw [sqrt_spectral hW, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, hW.isHermitian.eigenvectorUnitary.2.1, Matrix.one_mul]
  simp [trace]


lemma sqrt_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.PosSemidef) : psdSqrt W = CFC.sqrt W := by
  rw [psdSqrt, dif_pos hW.isHermitian, sqrt_spectral hW, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  rfl

lemma norm_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    traceNorm A = (CFC.sqrt (Aᵀ * A)).trace := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, sum_sqrt (posSemidef_conjTranspose_mul_self A)]
  rfl

end ZhouWeight

namespace ZhouSLD
open Matrix PurifMetrology
open scoped ComplexOrder

set_option maxHeartbeats 800000 in
/-- A Hermitian tangent with zero kernel-kernel block admits a symmetric
logarithmic derivative. Its pairing with any other derivative recovers
the corresponding spectral QFIM entry. -/
theorem exists_sld {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {A : EuclideanSpace ℝ ι → Matrix n n ℂ} {x : EuclideanSpace ℝ ι}
    (hpos : (A x).PosSemidef) (hD : ∀ i, (pderiv A x i).IsHermitian)
    (hker : ∀ i (u v : n → ℂ), A x *ᵥ u = 0 → A x *ᵥ v = 0 →
      star u ⬝ᵥ (pderiv A x i *ᵥ v) = 0) :
    ∃ L : ι → Matrix n n ℂ, (∀ i, (L i).IsHermitian) ∧
      (∀ i, A x * L i + L i * A x = (2 : ℕ) • pderiv A x i) ∧
      (∀ i j, (L i * pderiv A x j).trace = (qfim A x i j : ℂ)) := by
  let h := hpos.isHermitian
  let T := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) (star h.eigenvectorUnitary)
  have he (M : Matrix n n ℂ) (k l : n) :
      star (WithLp.ofLp (h.eigenvectorBasis k)) ⬝ᵥ (M *ᵥ WithLp.ofLp (h.eigenvectorBasis l)) =
        T M k l := by
    unfold T
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.mul_assoc]
    rfl
  have ht (M : Matrix n n ℂ) : (T M).trace = M.trace := by
    unfold T
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.trace_mul_cycle, h.eigenvectorUnitary.2.2,
      Matrix.one_mul]
  have hd : T (A x) = diagonal (RCLike.ofReal ∘ h.eigenvalues) :=
    h.conjStarAlgAut_star_eigenvectorUnitary
  have hn (k : n) : 0 ≤ h.eigenvalues k := hpos.eigenvalues_nonneg k
  have hz (i : ι) (k l : n) (heq : h.eigenvalues k + h.eigenvalues l = 0) :
      T (pderiv A x i) k l = 0 := by
    have hk : h.eigenvalues k = 0 := by linarith [hn k, hn l]
    have hl : h.eigenvalues l = 0 := by linarith [hn k, hn l]
    rw [← he]
    exact hker i _ _ (by rw [h.mulVec_eigenvectorBasis, hk, zero_smul])
      (by rw [h.mulVec_eigenvectorBasis, hl, zero_smul])
  let B (i : ι) := Matrix.of fun k l =>
    2 * T (pderiv A x i) k l / ((h.eigenvalues k + h.eigenvalues l : ℝ) : ℂ)
  let L (i : ι) := T.symm (B i)
  have hL (i : ι) : (L i).IsHermitian := by
    have hTD : (T (pderiv A x i)).IsHermitian := by
      change star (T (pderiv A x i)) = _
      rw [← map_star, Matrix.star_eq_conjTranspose, (hD i).eq]
    have hB : (B i).IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro k l
      simp only [B, of_apply, star_div₀, star_mul, hTD.apply]
      rw [add_comm (h.eigenvalues l), mul_comm]
      simp
    change star (T.symm (B i)) = _
    rw [← map_star, Matrix.star_eq_conjTranspose, hB.eq]
  refine ⟨L, hL, ?_, ?_⟩
  · intro i
    apply (show Function.Injective (fun M => T M) from T.injective)
    simp only [map_add, map_mul, map_nsmul, hd, L, StarAlgEquiv.apply_symm_apply]
    ext k l : 1
    simp only [Matrix.add_apply, diagonal_mul, mul_diagonal, RCLike.ofReal_eq_complex_ofReal,
      Function.comp_apply, B, of_apply, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    by_cases heq : h.eigenvalues k + h.eigenvalues l = 0
    · simp [hz i k l heq]
    have hu : ((h.eigenvalues k + h.eigenvalues l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast heq
    rw [mul_comm _ (h.eigenvalues l : ℂ), ← add_mul, ← Complex.ofReal_add,
      mul_div_cancel₀ _ hu]
  intro i j
  have hs : (((L i * pderiv A x j).trace.re : ℝ) : ℂ) = (L i * pderiv A x j).trace := by
    apply Complex.conj_eq_iff_re.mp
    rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul,
      (hL i).eq, (hD j).eq, trace_mul_comm]
  rw [← hs]
  apply congrArg Complex.ofReal
  rw [qfim, dif_pos h, of_apply, ← ht (L i * pderiv A x j), map_mul]
  simp only [L, StarAlgEquiv.apply_symm_apply, he, trace, diag_apply, Matrix.mul_apply,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hp : 0 < h.eigenvalues k + h.eigenvalues l
  · simp only [if_pos hp, B, of_apply, div_mul_eq_mul_div, mul_assoc, Complex.div_ofReal_re]
    simp [Complex.mul_re, mul_div_assoc]
  · have heq : h.eigenvalues k + h.eigenvalues l = 0 :=
      le_antisymm (not_lt.mp hp) (add_nonneg (hn k) (hn l))
    rw [if_neg hp]
    simp [B, hz i k l heq]

end ZhouSLD

namespace ZhouVar
open Matrix PurifMetrology
open scoped ComplexOrder

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- Attainable second moments of Hermitian observables having prescribed responses. -/
noncomputable def costs (A : EuclideanSpace ℝ ι → Matrix n n ℂ) (x : EuclideanSpace ℝ ι)
    (t : ι → ℝ) : Set ℝ :=
  {z | ∃ X : Matrix n n ℂ, X.IsHermitian ∧
    (∀ j, (X * pderiv A x j).trace = (t j : ℂ)) ∧ z = (A x * X * X).trace.re}

variable {A : EuclideanSpace ℝ ι → Matrix n n ℂ} {x : EuclideanSpace ℝ ι}

/-- The optimal observable combines the symmetric logarithmic derivatives with
coefficients J⁻¹t. Every other feasible observable has excess cost equal to the
second moment of its difference from this one. -/
theorem opt (hp : (A x).PosSemidef) (hq : (qfim A x).PosDef)
    (hL : ∃ L : ι → Matrix n n ℂ, (∀ i, (L i).IsHermitian) ∧
      (∀ i, A x * L i + L i * A x = (2 : ℕ) • pderiv A x i) ∧
      (∀ i j, (L i * pderiv A x j).trace = (qfim A x i j : ℂ)))
    (t : ι → ℝ) :
    IsLeast (costs A x t) (t ⬝ᵥ ((qfim A x)⁻¹ *ᵥ t)) := by
  obtain ⟨L,hherm,hsld,hgram⟩ := hL
  let c := (qfim A x)⁻¹ *ᵥ t
  let Y := ∑ i, c i • L i
  have hY : Y.IsHermitian := by
    simp [IsHermitian, Y, Matrix.conjTranspose_sum, fun i => (hherm i).eq]
  have hc : qfim A x *ᵥ c = t := by
    rw [show c = (qfim A x)⁻¹ *ᵥ t from rfl, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hq.isUnit), one_mulVec]
  have hresp (j : ι) : (Y * pderiv A x j).trace = (t j : ℂ) := by
    rw [← congrFun hc j]
    simp only [Y, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, hgram,
      Complex.real_smul, mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Fintype.sum_congr _ _ fun i => ?_
    have he : qfim A x i j = qfim A x j i := by
      simpa only [star_trivial] using hq.isHermitian.apply j i
    rw [he, mul_comm]
  have cross (X : Matrix n n ℂ) (hX : ∀ j, (X * pderiv A x j).trace = (t j : ℂ)) :
      (A x * Y * X).trace.re + (A x * X * Y).trace.re = 2 * (t ⬝ᵥ c) := by
    have hi (i : ι) : (A x * L i * X).trace.re + (A x * X * L i).trace.re = 2 * t i := by
      rw [← Complex.add_re, trace_mul_cycle (A x) X (L i), ← trace_add,
        ← add_mul, hsld, two_smul, add_mul, trace_add, trace_mul_comm (pderiv A x i) X, hX]
      simp [two_mul]
    simp only [Y, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sum,
      trace_smul, Complex.re_sum, Complex.smul_re, smul_eq_mul, ← Finset.sum_add_distrib,
      dotProduct, Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun i => ?_
    rw [← mul_add, hi]
    ring
  have hv : (A x * Y * Y).trace.re = t ⬝ᵥ c := by linarith [cross Y hresp]
  refine ⟨⟨Y,hY,hresp,hv.symm⟩, ?_⟩
  rintro _ ⟨X,hX,hrespX,rfl⟩
  have hn := (Complex.nonneg_iff.mp (hp.mul_mul_conjTranspose_same (X - Y)).trace_nonneg).1
  rw [(hX.sub hY).eq, Matrix.mul_assoc, trace_mul_comm] at hn
  simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Complex.sub_re] at hn
  change t ⬝ᵥ c ≤ _
  linarith [cross X hrespX]

end ZhouVar

namespace ZhouSupp
open PurifMetrology Matrix

variable {m d r : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}

/-- Projector onto the kernel, expressed in the smooth eigenframe. -/
noncomputable def K (r : ℕ) (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (θ : EuclideanSpace ℝ (Fin m)) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ i : Fin d, if r ≤ i.val then proj (e i θ) else 0

theorem cont (hS : SpectralOn Θ ρ r lam e) : ContinuousOn (K r e) Θ := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro a b
  simp only [Set.domRestrict_apply, K, Matrix.sum_apply]
  apply continuous_finsetSum
  intro i _
  by_cases h : r ≤ i.val
  · simp only [if_pos h, proj, vecMulVec_apply, Pi.star_apply]
    have he (j) := continuousOn_iff_continuous_domRestrict.mp (hS.smooth_e i j).continuousOn
    exact (he a).mul (he b).star
  · simp only [if_neg h]
    exact continuous_const

theorem herm (_hS : SpectralOn Θ ρ r lam e) (_hθ : θ ∈ Θ) :
    (K r e θ).IsHermitian := by
  rw [K, IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp [proj]

lemma frame_ext {n : Type*} (hS : SpectralOn Θ ρ r lam e) (hθ : θ ∈ Θ)
    {X Y : Matrix n (Fin d) ℂ} (h : ∀ i, X *ᵥ e i θ = Y *ᵥ e i θ) : X = Y := by
  let E : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun a j => e j θ a
  have hu : E ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j : 1
    rw [Matrix.one_apply]
    exact hS.orthonormal θ hθ i j
  have hxy : X * E = Y * E := by
    ext a j : 1
    exact congrFun (h j) a
  have ht := congrArg (fun A => A * star E) hxy
  simpa only [Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp hu, Matrix.mul_one] using ht

lemma eigen_K (hS : SpectralOn Θ ρ r lam e) (hθ : θ ∈ Θ) (j : Fin d) :
    K r e θ *ᵥ e j θ = if r ≤ j.val then e j θ else 0 := by
  unfold K
  rw [sum_mulVec, Finset.sum_eq_single j]
  · split
    · rw [proj, ZhouEnv.outer_times, hS.orthonormal θ hθ, if_pos rfl, one_smul]
    · rw [zero_mulVec]
  · intro i _ hij
    split
    · rw [proj, ZhouEnv.outer_times, hS.orthonormal θ hθ, if_neg hij, zero_smul]
    · rw [zero_mulVec]
  · simp

lemma eigen_rho (hS : SpectralOn Θ ρ r lam e) (hθ : θ ∈ Θ) (j : Fin d) :
    ρ θ *ᵥ e j θ = (lam j θ : ℂ) • e j θ := by
  rw [hS.decomp θ hθ, sum_mulVec, Finset.sum_eq_single j]
  · rw [smul_mulVec, ZhouEnv.outer_times, hS.orthonormal θ hθ, if_pos rfl, one_smul]
  · intro i _ hij
    rw [smul_mulVec, ZhouEnv.outer_times, hS.orthonormal θ hθ, if_neg hij, zero_smul, smul_zero]
  · simp

theorem idemp (hS : SpectralOn Θ ρ r lam e) (hθ : θ ∈ Θ) :
    K r e θ * K r e θ = K r e θ := by
  apply frame_ext hS hθ
  intro j
  rw [← mulVec_mulVec, eigen_K hS hθ]
  split
  · exact (eigen_K hS hθ j).trans (if_pos ‹_›)
  · exact mulVec_zero _

theorem zero (hS : SpectralOn Θ ρ r lam e) (hθ : θ ∈ Θ) :
    ρ θ * K r e θ = 0 := by
  apply frame_ext hS hθ
  intro j
  rw [← mulVec_mulVec, eigen_K hS hθ, zero_mulVec]
  split
  · rw [eigen_rho hS hθ, hS.zero θ hθ j ‹_›, Complex.ofReal_zero, zero_smul]
  · exact mulVec_zero _

theorem fix {n : Type*} (hS : SpectralOn Θ ρ r lam e) (hθ : θ ∈ Θ)
    (X : Matrix n (Fin d) ℂ) (hx : X * ρ θ = 0) : X * K r e θ = X := by
  apply frame_ext hS hθ
  intro j
  rw [← mulVec_mulVec, eigen_K hS hθ]
  split
  · rfl
  · rename_i hj
    have hv : (X * ρ θ) *ᵥ e j θ = 0 := by rw [hx, zero_mulVec]
    rw [← mulVec_mulVec, eigen_rho hS hθ, mulVec_smul] at hv
    rw [mulVec_zero]
    exact ((smul_eq_zero.mp hv).resolve_left
      (Complex.ofReal_ne_zero.mpr (hS.pos θ hθ j (lt_of_not_ge hj)).ne')).symm

theorem compress (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e) (hθ : θ ∈ Θ) (i : Fin m) :
    K r e θ * pderiv ρ θ i * K r e θ = 0 := by
  have hz (j) : ρ θ *ᵥ (K r e θ).col j = 0 := by
    rw [← mulVec_single_one, mulVec_mulVec, zero hS hθ, zero_mulVec]
  ext a b : 1
  have hv := (ZhouKernel.mixed hΘo hS hθ).2.2 i _ _ (hz a) (hz b)
  have ha : star ((K r e θ).col a) = K r e θ a := by
    funext k
    exact congrArg (fun A => A a k) (herm hS hθ).eq
  rw [ha] at hv
  rw [Matrix.mul_assoc]
  exact hv

end ZhouSupp

namespace ZhouFeas
open Matrix PurifMetrology Filter
open scoped Topology

variable {m d r : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}

lemma entries {A R n : Type} [TopologicalSpace A] [TopologicalSpace R] {x : A}
    {f : A → Matrix n n R} (h : ∀ i j, ContinuousAt (fun y => f y i j) x) :
    ContinuousAt f x :=
  continuousAt_pi.mpr fun _ => continuousAt_pi.mpr fun _ => h _ _

lemma smooth (ho : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e) {θ} (hθ : θ ∈ Θ)
    (a b : Fin d) : ContDiffAt ℝ 1 (fun x => ρ x a b) θ := by
  have hc : ContDiffAt ℝ 1 (fun x => ∑ i,
      (lam i x : ℂ) * (e i x a * star (e i x b))) θ := by
    apply ContDiffAt.sum
    intro i _
    have hl : ContDiffAt ℝ 1 (lam i) θ :=
      ((hS.smooth_lam i).contDiffAt (ho.mem_nhds hθ)).of_le (by norm_num)
    have he (j) : ContDiffAt ℝ 1 (fun x => e i x j) θ :=
      ((hS.smooth_e i j).contDiffAt (ho.mem_nhds hθ)).of_le (by norm_num)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp θ hl).mul
      ((he a).mul (Complex.conjCLE.contDiff.contDiffAt.comp θ (he b)))
  apply hc.congr_of_eventuallyEq
  filter_upwards [ho.eventually_mem hθ] with x hx
  rw [hS.decomp x hx, Matrix.sum_apply]
  rfl

theorem rho (ho : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e) : ContinuousOn ρ Θ := by
  intro θ hθ
  exact (entries (f := ρ) fun a b => (smooth ho hS hθ a b).continuousAt).continuousWithinAt

theorem der (ho : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e) (i : Fin m) :
    ContinuousOn (fun θ => pderiv ρ θ i) Θ := by
  intro θ hθ
  apply ContinuousAt.continuousWithinAt
  apply entries
  intro a b
  let F := fun x => ρ x a b
  let v := EuclideanSpace.single i (1 : ℝ)
  have hc : ContinuousAt (fun x => fderiv ℝ F x v) θ :=
    ((smooth ho hS hθ a b).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  apply hc.congr
  filter_upwards [ho.eventually_mem hθ] with x hx
  exact ((smooth ho hS hx a b).differentiableAt one_ne_zero).lineDeriv_eq_fderiv.symm

theorem closed (ho : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e) :
    ∀ θ ∈ Θ, ∀ X, ∀ u : ℕ → EuclideanSpace ℝ (Fin m),
      ∀ v : ℕ → (Fin m → Matrix (Fin d) (Fin d) ℂ),
        Tendsto u atTop (𝓝 θ) → Tendsto v atTop (𝓝 X) → (∀ i, u i ∈ Θ) →
        (∀ i, IsHolevoFeasible ρ (u i) (v i)) → IsHolevoFeasible ρ θ X := by
  intro θ hθ X u v hu hv _ hf
  have hX := tendsto_pi_nhds.mp hv
  constructor
  · intro i
    have he : (fun k => star (v k i)) = (fun k => v k i) := funext fun k => (hf k).1 i
    have hh := (hX i).star
    rw [he] at hh
    exact tendsto_nhds_unique hh (hX i)
  · intro i j
    have hd := ((der ho hS j).continuousAt (ho.mem_nhds hθ)).tendsto.comp hu
    have hc : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ => M.trace) :=
      continuous_id.matrix_trace
    have hh : Tendsto (fun k => (v k i * pderiv ρ (u k) j).trace) atTop
        (𝓝 (X i * pderiv ρ θ j).trace) := (hc.tendsto _).comp ((hX i).mul hd)
    exact tendsto_nhds_unique hh (tendsto_const_nhds.congr'
      (Eventually.of_forall fun k => ((hf k).2 i j).symm))

lemma real_pair {X D : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) (hD : D.IsHermitian) :
    ((X * D).trace.re : ℂ) = (X * D).trace := by
  apply Complex.conj_eq_iff_re.mp
  change star (X * D).trace = _
  rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hX.eq, hD.eq, trace_mul_comm]

/-- The response matrix of a fixed feasible tuple is the identity at the base
point. Nearby its inverse supplies continuous real coefficients that enforce
all the response constraints without changing Hermiticity. -/
theorem track (ho : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e) :
    ∀ θ ∈ Θ, ∀ X, IsHolevoFeasible ρ θ X →
      ∃ g : EuclideanSpace ℝ (Fin m) → (Fin m → Matrix (Fin d) (Fin d) ℂ),
        ContinuousAt g θ ∧ g θ = X ∧ ∀ᶠ y in 𝓝 θ, IsHolevoFeasible ρ y (g y) := by
  intro θ hθ X hX
  let R : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ :=
    fun y => Matrix.of fun i j => (X i * pderiv ρ y j).trace.re
  let G : Matrix (Fin m) (Fin m) ℝ → Fin m → Matrix (Fin d) (Fin d) ℂ :=
    fun A i => ∑ k, A i k • X k
  have hr : R θ = 1 := by
    ext i j
    simp only [R, Matrix.of_apply, hX.2 i j, Matrix.one_apply]
    split <;> simp
  have hc : ContinuousAt R θ := by
    apply entries
    intro i j
    have hf : Continuous (fun D : Matrix (Fin d) (Fin d) ℂ => (X i * D).trace.re) :=
      Complex.continuous_re.comp (continuous_const.mul continuous_id).matrix_trace
    exact hf.continuousAt.comp ((der ho hS j).continuousAt (ho.mem_nhds hθ))
  have hdet : (R θ).det ≠ 0 := by simp [hr]
  have hi : ContinuousAt Inv.inv (R θ) := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hdet
  have hg : Continuous G := by
    apply continuous_pi
    intro i
    apply continuous_finsetSum
    intro k _
    exact (continuous_id.matrix_elem i k).smul continuous_const
  refine ⟨fun y => G (R y)⁻¹, hg.continuousAt.comp (hi.comp hc), ?_, ?_⟩
  · funext i
    simp [hr, G, Matrix.one_apply, ite_smul]
  · have hd : ContinuousAt (fun y => (R y).det) θ :=
      continuous_id.matrix_det.continuousAt.comp hc
    filter_upwards [ho.eventually_mem hθ, hd.eventually_ne hdet] with y hy hne
    constructor
    · intro i
      simp [IsHermitian, G, Matrix.conjTranspose_sum, fun k => (hX.1 k).eq]
    · intro i j
      have hv := (ZhouKernel.mixed ho hS hy).2.1 j
      have hs (k) : (X k * pderiv ρ y j).trace = (R y k j : ℂ) :=
        (real_pair (hX.1 k) hv).symm
      calc
        _ = (((R y)⁻¹ * R y) i j : ℂ) := by
          simp only [G, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
            Complex.real_smul, hs, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
        _ = _ := by
          rw [Matrix.nonsing_inv_mul (R y) (isUnit_iff_ne_zero.mpr hne), Matrix.one_apply]
          split <;> simp

end ZhouFeas

namespace ZhouObj
open Matrix PurifMetrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {m d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {θ : EuclideanSpace ℝ (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ}
    {X : Fin m → Matrix (Fin d) (Fin d) ℂ}

lemma trace_abs (M : Matrix (Fin m) (Fin m) ℝ) :
    traceNorm M = (CFC.abs M).trace := by
  rw [ZhouWeight.norm_eq, CFC.abs, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

lemma trace_nonneg (M : Matrix (Fin m) (Fin m) ℝ) : 0 ≤ traceNorm M := by
  rw [trace_abs]
  exact (CFC.abs_nonneg M).posSemidef.trace_nonneg

lemma contTrace : Continuous (traceNorm : Matrix (Fin m) (Fin m) ℝ → ℝ) := by
  simp_rw [funext (trace_abs (m := m))]
  exact CFC.continuous_abs.matrix_trace

lemma cont (hρ : ContinuousOn ρ Θ) (W : Matrix (Fin m) (Fin m) ℝ) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin m) × (Fin m → Matrix (Fin d) (Fin d) ℂ) =>
      holevoObjective ρ p.1 W p.2) (Θ ×ˢ Set.univ) := by
  let T := ↥(Θ ×ˢ (Set.univ : Set (Fin m → Matrix (Fin d) (Fin d) ℂ)))
  have hρ' : Continuous (fun p : T => ρ p.val.1) := by
    have h : ContinuousOn (fun p : EuclideanSpace ℝ (Fin m) × (Fin m → Matrix (Fin d) (Fin d) ℂ) =>
        ρ p.1) (Θ ×ˢ Set.univ) := hρ.comp continuous_fst.continuousOn (fun _ h => h.1)
    exact continuousOn_iff_continuous_domRestrict.mp h
  have hx (i : Fin m) : Continuous (fun p : T => p.val.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
  have cz : Continuous (fun p : T => Zmat ρ p.val.1 p.val.2) := by
    apply continuous_matrix
    intro i j
    exact ((hρ'.mul (hx i)).mul (hx j)).matrix_trace
  have cre := cz.matrix_map Complex.continuous_re
  have cim := cz.matrix_map Complex.continuous_im
  have cw := continuous_const (X := T) (y := psdSqrt W)
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_const.mul cre).matrix_trace.add
    (contTrace.comp ((cw.mul cim).mul cw))

lemma scale (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (θ : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin m) (Fin m) ℝ)
    (X : Fin m → Matrix (Fin d) (Fin d) ℂ) (c : ℝ) :
    holevoObjective ρ θ W (c • X) = c ^ 2 * holevoObjective ρ θ W X := by
  have hz : Zmat ρ θ (c • X) = c ^ 2 • Zmat ρ θ X := by
    ext i j : 1
    simp only [Zmat, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, smul_smul, sq]
  rw [holevoObjective, holevoObjective, hz, Matrix.map_smul _ _ (Complex.smul_re _),
    Matrix.map_smul _ _ (Complex.smul_im _), Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    trace_abs, CFC.abs_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg c), trace_abs,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_add]

lemma gram (hρ : (ρ θ).PosSemidef) (hX : ∀ i, (X i).IsHermitian) :
    ((Zmat ρ θ X).map Complex.re).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    have he : star ((ρ θ * X j * X i).trace) = (ρ θ * X i * X j).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, (hX i).eq,
        (hX j).eq, hρ.isHermitian.eq, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    simpa [Zmat, Complex.star_def] using congrArg Complex.re he
  intro x
  let A := ∑ i, x i • X i
  have ha : A.IsHermitian := by
    have h (i) := (hX i).eq
    simp [IsHermitian, A, conjTranspose_sum, h]
  have hh := (hρ.mul_mul_conjTranspose_same A).trace_nonneg
  rw [ha.eq, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle] at hh
  have he : star x ⬝ᵥ ((Zmat ρ θ X).map Complex.re *ᵥ x) =
      (ρ θ * A * A).trace.re := by
    simp only [A, dotProduct, Matrix.mulVec, Zmat, Matrix.map_apply, of_apply, star_trivial,
      Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Complex.re_sum, Complex.smul_re, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [he]
  exact (Complex.nonneg_iff.mp hh).1

lemma wt (hW : W.PosDef) {Z : Matrix (Fin m) (Fin m) ℝ} (hZ : Z.PosSemidef) :
    0 ≤ (W * Z).trace ∧ ((W * Z).trace = 0 → Z = 0) := by
  have hs := (CFC.sqrt_nonneg W).posSemidef
  have h := hZ.mul_mul_conjTranspose_same (CFC.sqrt W)
  rw [hs.isHermitian.eq] at h
  have he : (CFC.sqrt W * Z * CFC.sqrt W).trace = (W * Z).trace := by
    rw [Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg]
  rw [← he]
  refine ⟨h.trace_nonneg, fun hz => ?_⟩
  have hu := (CFC.isUnit_sqrt_iff W hW.posSemidef.nonneg).mpr hW.isUnit
  apply hu.mul_left_cancel
  apply hu.mul_right_cancel
  rw [h.trace_eq_zero_iff.mp hz, Matrix.mul_zero, Matrix.zero_mul]

lemma nonneg (hW : W.PosDef) (hρ : (ρ θ).PosSemidef) (hX : ∀ i, (X i).IsHermitian) :
    0 ≤ holevoObjective ρ θ W X :=
  add_nonneg (wt hW (gram hρ hX)).1 (trace_nonneg _)

lemma zero (hW : W.PosDef) (hρ : (ρ θ).PosSemidef) (hX : ∀ i, (X i).IsHermitian)
    (hz : holevoObjective ρ θ W X = 0) : ∀ i, X i * ρ θ = 0 := by
  intro i
  have hh := wt hW (gram hρ hX)
  unfold holevoObjective at hz
  have hg := hh.2 ((add_eq_zero_iff_of_nonneg hh.1 (trace_nonneg _)).mp hz).1
  have hi : (ρ θ * X i * X i).trace.re = 0 := congrArg (fun Z => Z i i) hg
  let S := CFC.sqrt (ρ θ)
  have hs : S * S = ρ θ := CFC.sqrt_mul_sqrt_self (ρ θ) hρ.nonneg
  have ht : (X i * S) * (X i * S)ᴴ = X i * ρ θ * X i := by
    have he : Sᴴ = S := (CFC.sqrt_nonneg (ρ θ)).posSemidef.isHermitian.eq
    rw [conjTranspose_mul, he, (hX i).eq, ← Matrix.mul_assoc, Matrix.mul_assoc (X i) S,
      hs]
  have hx : X i * S = 0 := by
    rw [← trace_mul_conjTranspose_self_eq_zero_iff, ht]
    have hp := (hρ.mul_mul_conjTranspose_same (X i)).trace_nonneg
    rw [(hX i).eq, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle] at hp
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
    exact Complex.ext hi (Complex.nonneg_iff.mp hp).2.symm
  rw [← hs, ← Matrix.mul_assoc, hx, Matrix.zero_mul]

end ZhouObj

namespace ZhouReduce
open Matrix PurifMetrology Filter
open scoped Topology ComplexOrder

variable {m d r : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}
    {X : Fin m → Matrix (Fin d) (Fin d) ℂ}

/-- Subtracting the kernel block preserves all derivative pairings
and all entries of the complex Gram matrix. -/
lemma project {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.IsHermitian)
    (hP2 : P * P = P) (hρ : (ρ θ).IsHermitian) (h0 : ρ θ * P = 0)
    (hd : ∀ i, P * pderiv ρ θ i * P = 0)
    (X : Fin m → Matrix (Fin d) (Fin d) ℂ) (hX : IsHolevoFeasible ρ θ X) :
    ∃ V, IsHolevoFeasible ρ θ V ∧ (∀ i, P * V i * P = 0) ∧ Zmat ρ θ V = Zmat ρ θ X := by
  let V (i : Fin m) := X i - P * X i * P
  have h0' : P * ρ θ = 0 := by
    simpa only [conjTranspose_mul, hP.eq, hρ.eq, conjTranspose_zero] using
      congrArg Matrix.conjTranspose h0
  have hv (i) : (V i).IsHermitian :=
    (hX.1 i).sub (by simpa only [hP.eq] using isHermitian_conjTranspose_mul_mul P (hX.1 i))
  have hL (i) : ρ θ * V i = ρ θ * X i := by
    unfold V
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h0, Matrix.zero_mul,
      Matrix.zero_mul, sub_zero]
  have hR (i) : V i * ρ θ = X i * ρ θ := by
    unfold V
    rw [Matrix.sub_mul, Matrix.mul_assoc (P * X i) P, h0', Matrix.mul_zero, sub_zero]
  refine ⟨V, ⟨hv, ?_⟩, ?_, ?_⟩
  · intro i j
    have hz : (P * X i * P * pderiv ρ θ j).trace = 0 := by
      rw [Matrix.mul_assoc (P * X i), trace_mul_comm, ← Matrix.mul_assoc, hd,
        Matrix.zero_mul, trace_zero]
    unfold V
    rw [Matrix.sub_mul, trace_sub, hz, sub_zero, hX.2]
  · intro i
    unfold V
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc P (P * X i),
      ← Matrix.mul_assoc P P, hP2, Matrix.mul_assoc (P * X i), hP2, sub_self]
  · ext i j : 1
    rw [Zmat, Zmat, Matrix.of_apply, Matrix.of_apply, hL, trace_mul_cycle, hR,
      ← trace_mul_cycle]

lemma limit {u : ℕ → Matrix (Fin d) (Fin d) ℂ} {P : Matrix (Fin d) (Fin d) ℂ}
    {v : ℕ → (Fin m → Matrix (Fin d) (Fin d) ℂ)}
    (hu : Tendsto u atTop (𝓝 P)) (hv : Tendsto v atTop (𝓝 X))
    (hh : ∀ n i, (v n i).IsHermitian) (hq : ∀ n i, u n * v n i * u n = 0) :
    (∀ i, (X i).IsHermitian) ∧ ∀ i, P * X i * P = 0 := by
  have h (i) : Tendsto (fun n => v n i) atTop (𝓝 (X i)) :=
    (tendsto_pi_nhds.mp hv) i
  constructor
  · intro i
    exact tendsto_nhds_unique_of_eventuallyEq (h i).star (h i)
      (Eventually.of_forall fun n => (hh n i).eq)
  · intro i
    exact tendsto_nhds_unique_of_eventuallyEq ((hu.mul (h i)).mul hu) tendsto_const_nhds
      (Eventually.of_forall fun n => hq n i)

/-- Fix the freedom of an observable on the kernel of the state. -/
def q (r : ℕ) (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (θ : EuclideanSpace ℝ (Fin m)) (X : Fin m → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ i, (X i).IsHermitian) ∧ ∀ i, ZhouSupp.K r e θ * X i * ZhouSupp.K r e θ = 0

theorem reduce (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e) (hθ : θ ∈ Θ)
    (W : Matrix (Fin m) (Fin m) ℝ) (X : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hX : IsHolevoFeasible ρ θ X) :
    ∃ V, IsHolevoFeasible ρ θ V ∧ q r e θ V ∧
      holevoObjective ρ θ W V = holevoObjective ρ θ W X := by
  obtain ⟨V, hv, hq, he⟩ := project (ZhouSupp.herm hS hθ) (ZhouSupp.idemp hS hθ)
    (ZhouKernel.mixed hΘo hS hθ).1.isHermitian (ZhouSupp.zero hS hθ)
    (ZhouSupp.compress hΘo hS hθ) X hX
  refine ⟨V, hv, ⟨hv.1, hq⟩, ?_⟩
  unfold holevoObjective
  rw [he]

theorem zero (hS : SpectralOn Θ ρ r lam e) (hθ : θ ∈ Θ)
    (hq : q r e θ X) (hz : ∀ i, X i * ρ θ = 0) : X = 0 := by
  funext i
  have hR := ZhouSupp.fix hS hθ (X i) (hz i)
  have hL : ZhouSupp.K r e θ * X i = X i := by
    simpa only [conjTranspose_mul, (ZhouSupp.herm hS hθ).eq, (hq.1 i).eq] using
      congrArg Matrix.conjTranspose hR
  simpa only [hL, hR, Pi.zero_apply] using hq.2 i

theorem smul (hq : q r e θ X) (c : ℝ) : q r e θ (c • X) := by
  refine ⟨fun i => (hq.1 i).smul (show IsSelfAdjoint c from star_trivial c), ?_⟩
  intro i
  rw [Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, hq.2, smul_zero]

theorem closed (hS : SpectralOn Θ ρ r lam e) (θ : EuclideanSpace ℝ (Fin m)) (hθ : θ ∈ Θ)
    (X : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (v : ℕ → (Fin m → Matrix (Fin d) (Fin d) ℂ))
    (hu : Tendsto u atTop (𝓝 θ)) (hv : Tendsto v atTop (𝓝 X)) (huΘ : ∀ i, u i ∈ Θ)
    (hq : ∀ i, q r e (u i) (v i)) : q r e θ X := by
  have hu' : Tendsto u atTop (𝓝[Θ] θ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall huΘ⟩
  have hk : Tendsto (fun i => ZhouSupp.K r e (u i)) atTop (𝓝 (ZhouSupp.K r e θ)) :=
    ((ZhouSupp.cont hS) θ hθ).tendsto.comp hu'
  exact limit hk hv (fun i => (hq i).1) (fun i => (hq i).2)

end ZhouReduce

namespace ZhouMin
open Filter Topology Metric

variable {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    {S : Set X} {p q : X → Y → Prop} {f : X → Y → ℝ}

/-- A strict lower bound on the admissible points of a compact set holds with
a positive margin for all nearby parameters, even if some fibers are empty. -/
private theorem compact_bound {K : Set Y} (hK : IsCompact K)
    {x : X} (hx : x ∈ S) (ho : IsOpen S)
    (hf : ContinuousOn (fun z : X × Y => f z.1 z.2) (S ×ˢ Set.univ))
    (hc : ∀ y : Y, ∀ u : ℕ → X, ∀ v : ℕ → Y,
      Tendsto u atTop (𝓝 x) → Tendsto v atTop (𝓝 y) → (∀ i, u i ∈ S) →
        (∀ i, q (u i) (v i)) → q x y)
    {b : ℝ} (h : ∀ y ∈ K, q x y → b < f x y) :
    ∃ a : ℝ, b < a ∧ ∀ᶠ z in 𝓝 x, ∀ y ∈ K, q z y → a ≤ f z y := by
  refine hK.induction_on (p := fun T => ∃ a : ℝ, b < a ∧
    ∀ᶠ z in 𝓝 x, ∀ y ∈ T, q z y → a ≤ f z y) ?_ ?_ ?_ ?_
  · exact ⟨b + 1, by linarith, by simp⟩
  · rintro s t hst ⟨a,ha,he⟩
    exact ⟨a,ha,he.mono fun _ hz y hy => hz y (hst hy)⟩
  · rintro s t ⟨a,ha,he⟩ ⟨c,hc',he'⟩
    refine ⟨min a c, lt_min ha hc', ?_⟩
    filter_upwards [he, he'] with z hz hz'
    rintro y (hy | hy) hq
    · exact (min_le_left _ _).trans (hz y hy hq)
    · exact (min_le_right _ _).trans (hz' y hy hq)
  · intro y hy
    have aux : ∃ a : ℝ, b < a ∧ ∀ᶠ z in 𝓝 (x,y), q z.1 z.2 → a ≤ f z.1 z.2 := by
      by_cases hq : q x y
      · obtain ⟨a,hba,haf⟩ := exists_between (h y hy hq)
        have ht := hf.continuousAt ((ho.prod isOpen_univ).mem_nhds
          (show (x,y) ∈ S ×ˢ Set.univ from ⟨hx,Set.mem_univ _⟩))
        exact ⟨a,hba, (ht.eventually (lt_mem_nhds haf)).mono fun _ hz _ => hz.le⟩
      · refine ⟨b + 1, by linarith, ?_⟩
        by_contra hh
        have he : ∀ᶠ z in 𝓝 (x,y), z.1 ∈ S :=
          continuousAt_fst.eventually (ho.eventually_mem hx)
        obtain ⟨w,hw,hmem⟩ := frequently_iff_seq_forall.mp ((not_eventually.mp hh).and_eventually he)
        exact hq (hc y _ _ hw.fst_nhds hw.snd_nhds (fun i => (hmem i).2)
          (fun i => (Classical.not_imp.mp (hmem i).1).1))
    obtain ⟨a,ha,hs⟩ := aux
    obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hs
    refine ⟨ball y δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hδ), a,ha, ?_⟩
    filter_upwards [ball_mem_nhds x hδ] with z hz
    intro w hw
    exact hδ' (y := (z,w)) (max_lt hz hw)

variable [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Continuity of the infimum with continuously trackable feasible points and
a normalized representative for each attainable value. -/
theorem cont (ho : IsOpen S)
    (hf : ContinuousOn (fun z : X × Y => f z.1 z.2) (S ×ˢ Set.univ))
    (hp : ∀ x ∈ S, ∀ y : Y, ∀ u : ℕ → X, ∀ v : ℕ → Y,
      Tendsto u atTop (𝓝 x) → Tendsto v atTop (𝓝 y) → (∀ i, u i ∈ S) →
        (∀ i, p (u i) (v i)) → p x y)
    (hq : ∀ x ∈ S, ∀ y : Y, ∀ u : ℕ → X, ∀ v : ℕ → Y,
      Tendsto u atTop (𝓝 x) → Tendsto v atTop (𝓝 y) → (∀ i, u i ∈ S) →
        (∀ i, q (u i) (v i)) → q x y)
    (hn : ∀ x ∈ S, ∀ y, p x y → 0 ≤ f x y)
    (hr : ∀ x ∈ S, ∀ y, p x y → ∃ v, p x v ∧ q x v ∧ f x v = f x y)
    (hs : ∀ x ∈ S, ∀ y, q x y → ∀ c : ℝ, 0 < c →
      q x (c • y) ∧ f x (c • y) = c ^ 2 * f x y)
    (hpos : ∀ x ∈ S, ∀ y, q x y → y ≠ 0 → 0 < f x y)
    (hne : ∀ x ∈ S, ∃ y, p x y)
    (ht : ∀ x ∈ S, ∀ y, p x y → ∃ g : X → Y, ContinuousAt g x ∧ g x = y ∧
      ∀ᶠ z in 𝓝 x, p z (g z)) :
    ContinuousOn (fun x => sInf (f x '' {y | p x y})) S := by
  let V (x : X) := f x '' {y | p x y}
  have ne (x : X) (hx : x ∈ S) : (V x).Nonempty := by
    obtain ⟨y,hy⟩ := hne x hx
    exact ⟨_,y,hy,rfl⟩
  have bd (x : X) (hx : x ∈ S) : BddBelow (V x) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hn x hx y hy
  refine ho.continuousOn_iff.mpr ?_
  intro x hx
  change Tendsto (fun x => sInf (V x)) (𝓝 x) (𝓝 (sInf (V x)))
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨c,hc,he⟩ := compact_bound (isCompact_sphere (0 : Y) 1) hx ho hf (hq x hx)
      (b := 0) (by
        intro y hy hqy
        apply hpos x hx y hqy
        rintro rfl
        simp at hy)
    let R := Real.sqrt (sInf (V x) / c)
    obtain ⟨a,ha,ha'⟩ := compact_bound (isCompact_closedBall (0 : Y) R) hx ho hf
      (q := p) (hp x hx) (b := b) (fun y _ hy => hb.trans_le (csInf_le (bd x hx) ⟨y,hy,rfl⟩))
    filter_upwards [ho.eventually_mem hx,he,ha'] with z hz hcz haz
    refine (lt_min ha hb).trans_le (le_csInf (ne z hz) ?_)
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨v,hpv,hqv,hv⟩ := hr z hz y hy
    rw [← hv]
    by_cases hvR : ‖v‖ ≤ R
    · exact (min_le_left _ _).trans
        (haz v (by rwa [mem_closedBall, dist_zero_right]) hpv)
    have hv0 : 0 < ‖v‖ := (Real.sqrt_nonneg _).trans_lt (lt_of_not_ge hvR)
    obtain ⟨hqu,hu⟩ := hs z hz v hqv ‖v‖⁻¹ (inv_pos.mpr hv0)
    have hunit : ‖v‖⁻¹ • v ∈ sphere (0 : Y) 1 := by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv0),
        inv_mul_cancel₀ hv0.ne']
    have H := hcz _ hunit hqu
    rw [hu, inv_pow, inv_mul_eq_div] at H
    have hR : sInf (V x) / c ≤ ‖v‖ ^ 2 :=
      (Real.sqrt_le_iff.mp (lt_of_not_ge hvR).le).2
    exact (min_le_right _ _).trans (((div_le_iff₀ hc).mp hR).trans
      (by rw [mul_comm]; exact (le_div_iff₀ (pow_pos hv0 _)).mp H))
  · intro b hb
    obtain ⟨_,⟨y,hy,rfl⟩,hb'⟩ := exists_lt_of_csInf_lt (ne x hx) hb
    obtain ⟨g,hg,rfl,he⟩ := ht x hx y hy
    have H := hf.continuousAt ((ho.prod isOpen_univ).mem_nhds
      (show (x,g x) ∈ S ×ˢ Set.univ from ⟨hx,Set.mem_univ _⟩))
    have hc : ContinuousAt (fun z => f z (g z)) x := H.tendsto.comp (tendsto_id.prodMk_nhds hg.tendsto)
    filter_upwards [ho.eventually_mem hx, he, hc.eventually (gt_mem_nhds hb')] with z hz hz' hlt
    exact (csInf_le (bd z hz) ⟨_,hz',rfl⟩).trans_lt hlt

end ZhouMin

namespace ZhouCF
open Matrix PurifMetrology
open scoped ComplexOrder

variable {m d r : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}

noncomputable def frame (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (θ : EuclideanSpace ℝ (Fin m)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a k => e k θ a

noncomputable def D (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (θ : EuclideanSpace ℝ (Fin m)) (i : Fin m) : Matrix (Fin d) (Fin d) ℂ :=
  (frame e θ)ᴴ * pderiv ρ θ i * frame e θ

set_option maxHeartbeats 800000 in
/-- Computing the SLD pairing in the prescribed smooth eigenframe removes
the arbitrary eigenbasis choice in the definition of the QFIM. -/
theorem entry (ho : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (i j : Fin m) :
    qfim ρ θ i j = ∑ k : Fin d, ∑ l : Fin d,
      if k.val < r ∨ l.val < r then
        (2 * (D ρ e θ i k l * D ρ e θ j l k)).re / (lam k θ + lam l θ)
      else 0 := by
  obtain ⟨hp, hh, hk⟩ := ZhouKernel.mixed ho hS hθ
  obtain ⟨L, _, hs, ht⟩ := ZhouSLD.exists_sld hp hh hk
  let U := frame e θ
  have hu : Uᴴ * U = 1 := by
    ext k l : 1
    rw [Matrix.one_apply]
    exact hS.orthonormal θ hθ k l
  have hu' : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  let T := fun M : Matrix (Fin d) (Fin d) ℂ => Uᴴ * M * U
  have hm (M N : Matrix (Fin d) (Fin d) ℂ) : T (M * N) = T M * T N := by
    unfold T
    rw [Matrix.mul_assoc (Uᴴ * M), ← Matrix.mul_assoc U,
      ← Matrix.mul_assoc U, hu', Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have he : T (ρ θ) = diagonal (fun k => (lam k θ : ℂ)) := by
    have hd : ρ θ = U * diagonal (fun k => (lam k θ : ℂ)) * Uᴴ := by
      rw [hS.decomp θ hθ]
      ext a b : 1
      rw [Matrix.sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.vecMulVec_apply]
      change (lam k θ : ℂ) * (e k θ a * star (e k θ b)) =
        e k θ a * (lam k θ : ℂ) * star (e k θ b)
      ring
    unfold T
    rw [hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul,
      Matrix.mul_assoc, hu, Matrix.mul_one]
  have heq (a : Fin m) (k l : Fin d) :
      ((lam k θ + lam l θ : ℝ) : ℂ) * T (L a) k l = 2 * D ρ e θ a k l := by
    have hh' : T (ρ θ * L a) + T (L a * ρ θ) = T (pderiv ρ θ a) + T (pderiv ρ θ a) := by
      have hep := congrArg T (hs a)
      simpa only [T, two_smul, Matrix.mul_add, Matrix.add_mul] using hep
    rw [hm, hm, he] at hh'
    have hf := congrArg (fun M => M k l) hh'
    rw [Complex.ofReal_add, add_mul, mul_comm (lam l θ : ℂ), two_mul]
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hf
    exact hf
  have hc : (T (L i) * D ρ e θ j).trace = (qfim ρ θ i j : ℂ) := by
    change (T (L i) * T (pderiv ρ θ j)).trace = _
    rw [← hm]
    unfold T
    rw [trace_mul_cycle, hu', Matrix.one_mul, ht]
  rw [← Complex.ofReal_re (qfim ρ θ i j), ← hc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hkl : k.val < r ∨ l.val < r
  · have hn (k : Fin d) : 0 ≤ lam k θ := by
      by_cases h : k.val < r
      · exact (hS.pos θ hθ k h).le
      · exact (hS.zero θ hθ k (le_of_not_gt h)).ge
    have hp' : 0 < lam k θ + lam l θ := hkl.elim
      (fun h => add_pos_of_pos_of_nonneg (hS.pos θ hθ k h) (hn l))
      (fun h => add_pos_of_nonneg_of_pos (hn k) (hS.pos θ hθ l h))
    rw [if_pos hkl, ← Complex.div_ofReal_re, ← mul_assoc, ← heq i k l, mul_assoc,
      mul_div_cancel_left₀ _ (by exact_mod_cast hp'.ne')]
  · rw [if_neg hkl]
    push Not at hkl
    have hf := heq j l k
    rw [hS.zero θ hθ l hkl.2, hS.zero θ hθ k hkl.1, add_zero, Complex.ofReal_zero,
      zero_mul] at hf
    have hz : D ρ e θ j l k = 0 := (mul_eq_zero.mp hf.symm).resolve_left (by norm_num)
    rw [hz, mul_zero, Complex.zero_re]

/-- Only pairs with at least one support index contribute on the entire
parameter domain. Each retained denominator stays positive there. -/
theorem qfim_cont (ho : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hd : ∀ i, ContinuousOn (fun θ => pderiv ρ θ i) Θ) :
    ContinuousOn (qfim ρ) Θ := by
  have hu : Continuous (fun θ : Θ => frame e θ.val) := by
    apply continuous_matrix
    intro a k
    exact continuousOn_iff_continuous_domRestrict.mp (hS.smooth_e k a).continuousOn
  have hc (i : Fin m) : Continuous (fun θ : Θ => D ρ e θ.val i) :=
    (hu.matrix_conjTranspose.matrix_mul
      (continuousOn_iff_continuous_domRestrict.mp (hd i))).matrix_mul hu
  have hl (k : Fin d) : Continuous (fun θ : Θ => lam k θ.val) :=
    continuousOn_iff_continuous_domRestrict.mp (hS.smooth_lam k).continuousOn
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro i j
  change Continuous (fun θ : Θ => qfim ρ θ.val i j)
  simp_rw [fun θ : Θ => entry ho hS θ.property i j]
  apply continuous_finsetSum
  intro k _
  apply continuous_finsetSum
  intro l _
  by_cases hkl : k.val < r ∨ l.val < r
  · simp only [if_pos hkl]
    refine Continuous.div ?_ ((hl k).add (hl l)) ?_
    · exact Complex.continuous_re.comp (continuous_const.mul
        (((hc i).matrix_elem k l).mul ((hc j).matrix_elem l k)))
    intro θ
    have hn (a : Fin d) : 0 ≤ lam a θ.val := by
      by_cases h : a.val < r
      · exact (hS.pos _ θ.property a h).le
      · exact (hS.zero _ θ.property a (le_of_not_gt h)).ge
    exact ne_of_gt (hkl.elim
      (fun h => add_pos_of_pos_of_nonneg (hS.pos _ θ.property k h) (hn l))
      (fun h => add_pos_of_nonneg_of_pos (hn k) (hS.pos _ θ.property l h)))
  · simp only [if_neg hkl]
    exact continuous_const

theorem cont (hA : AppendixA Θ ρ r lam e) (W : Matrix (Fin m) (Fin m) ℝ) :
    ContinuousOn (fun θ => Cf ρ θ W) Θ := by
  have hd := ZhouFeas.der hA.isOpen hA.regular.spectral
  have hc : Continuous (fun θ : Θ => qfim ρ θ.val) :=
    continuousOn_iff_continuous_domRestrict.mp (qfim_cont hA.isOpen hA.regular.spectral hd)
  have hi : Continuous (fun θ : Θ => (qfim ρ θ.val)⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro θ
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
      (hA.regular.qfim_posDef _ θ.property).isUnit
    have hri : ContinuousAt Ring.inverse (qfim ρ θ.val).det := by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ hdet.ne_zero
    exact (continuousAt_matrix_inv _ hri).comp (f := fun y : Θ => qfim ρ y.val) hc.continuousAt
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_const.matrix_mul hi).matrix_trace

end ZhouCF

open Matrix PurifMetrology
open scoped ComplexOrder Matrix.Norms.L2Operator

theorem solution {m d r : ℕ}
    (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA Θ ρ r lam e)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef) :
    ContinuousOn (fun θ => Cf ρ θ W) Θ ∧ ContinuousOn (fun θ => hcrb ρ θ W) Θ := by
  have ho := hA.isOpen
  have hS := hA.regular.spectral
  refine ⟨ZhouCF.cont hA W, ?_⟩
  have nonempty (θ) (ht : θ ∈ Θ) : ∃ X, IsHolevoFeasible ρ θ X := by
    obtain ⟨ha, da, ka⟩ := ZhouKernel.mixed ho hS ht
    have opt := ZhouVar.opt ha (hA.regular.qfim_posDef θ ht) (ZhouSLD.exists_sld ha da ka)
    choose X hX hresp _ using fun i : Fin m => (opt (fun j => if i = j then 1 else 0)).1
    refine ⟨X,hX,fun i j => ?_⟩
    simpa only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using hresp i j
  exact ZhouMin.cont (q := ZhouReduce.q r e) (p := IsHolevoFeasible ρ)
    (f := fun θ => holevoObjective ρ θ W) ho
    (ZhouObj.cont (ZhouFeas.rho ho hS) W) (ZhouFeas.closed ho hS) (ZhouReduce.closed hS)
    (fun θ ht X hX => ZhouObj.nonneg hW (ZhouKernel.mixed ho hS ht).1 hX.1)
    (fun θ ht => ZhouReduce.reduce ho hS ht W)
    (fun θ _ X hX c _ => ⟨ZhouReduce.smul hX c, ZhouObj.scale ρ θ W X c⟩)
    (fun θ ht X hX hn => by
      have hp := (ZhouKernel.mixed ho hS ht).1
      exact lt_of_le_of_ne (ZhouObj.nonneg hW hp hX.1) fun hz =>
        hn (ZhouReduce.zero hS ht hX (ZhouObj.zero hW hp hX.1 hz.symm)))
    nonempty (ZhouFeas.track ho hS)
