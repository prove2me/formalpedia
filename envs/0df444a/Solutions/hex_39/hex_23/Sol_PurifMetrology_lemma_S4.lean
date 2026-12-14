-- Prove2me | solution 1 for PurifMetrology.lemma_S4
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:14:44.969453+00:00
-- url     : https://prove2.me/submissions/b10952b1-7e26-42fc-9d90-cc026249bf6e

import Mathlib
import Definitions.hex_ad.hex_ee.Def_PurifMetrology_Regularity
import Definitions.hex_32.hex_60.Def_PurifMetrology_paramC

namespace ZhouTrace
open Matrix
variable {m d r : ℕ}

/-- Summing over the environment contracts the two columns of the unitary. -/
theorem traceColumns (U : Matrix.unitaryGroup (Fin r) ℂ) (X Y : Fin r → ℂ) :
    (∑ c, (∑ j, X j * U.val c j) * star (∑ k, Y k * U.val c k)) =
    ∑ j, X j * star (Y j) := by
  simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun j => ?_
  rw [Finset.sum_comm]
  trans ∑ k, (X k * star (Y j)) * ((1 : Matrix (Fin r) (Fin r) ℂ) j k)
  · rw [← Matrix.UnitaryGroup.star_mul_self U]
    refine Fintype.sum_congr _ _ fun k => ?_
    simp only [Matrix.mul_apply, Matrix.star_apply, Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun c => ?_
    ring
  · simp [Matrix.one_apply]

open PurifMetrology
variable {S : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}

/-- The marginal of the purification is independent of the environmental unitary. -/
theorem partialTrace (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (U : Matrix.unitaryGroup (Fin r) ℂ) (a b : Fin d) :
    (∑ c, purU hrd lam e θ U (a,c) * star (purU hrd lam e θ U (b,c))) = ρ θ a b := by
  let X (x : Fin d) (j : Fin r) :=
    (Real.sqrt (lam (Fin.castLE hrd j) θ) : ℂ) * e (Fin.castLE hrd j) θ x
  refine (traceColumns U (X a) (X b)).trans ?_
  rw [hS.decomp θ hθ, Matrix.sum_apply]
  apply Fintype.sum_of_injective (Fin.castLE hrd) (Fin.castLE_injective hrd)
  · intro i hi
    have hz : r ≤ i.val := by
      by_contra! h
      exact hi ⟨⟨i.val,h⟩,rfl⟩
    simp [hS.zero θ hθ i hz]
  · intro j
    have hpos := hS.pos θ hθ (Fin.castLE hrd j) j.isLt
    have hs : (Real.sqrt (lam (Fin.castLE hrd j) θ) : ℂ) ^ 2 = lam (Fin.castLE hrd j) θ := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
    simp only [X, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [← hs]
    ring

/-- Project onto one eigenvector on the system side to isolate a column of the
environmental coefficient matrix. -/
theorem recover (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (U : Matrix (Fin r) (Fin r) ℂ) (c j : Fin r) :
    (∑ a, star (e (Fin.castLE hrd j) θ a) * purU hrd lam e θ U (a,c)) =
      (Real.sqrt (lam (Fin.castLE hrd j) θ) : ℂ) * U c j := by
  simp only [purU, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ k : Fin r, (Real.sqrt (lam (Fin.castLE hrd k) θ) : ℂ) * U c k *
      (star (e (Fin.castLE hrd j) θ) ⬝ᵥ e (Fin.castLE hrd k) θ)
  · refine Fintype.sum_congr _ _ fun k => ?_
    simp only [dotProduct, Finset.mul_sum, Pi.star_apply]
    refine Fintype.sum_congr _ _ fun a => ?_
    ring
  · simp [hS.orthonormal θ hθ, (Fin.castLE_injective hrd).eq_iff]

/-- The trace condition normalizes the purified vector. -/
theorem norm (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    star (purU hrd lam e θ U) ⬝ᵥ purU hrd lam e θ U = 1 := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine Eq.trans ?_ (hS.trace_one θ hθ)
  refine Fintype.sum_congr _ _ fun a => ?_
  refine Eq.trans ?_ (partialTrace hrd hS hθ U a a)
  refine Fintype.sum_congr _ _ fun c => ?_
  exact mul_comm _ _

end ZhouTrace

namespace ZhouQfi
open Matrix PurifMetrology

/-- In the spectral basis the differentiated projector equation forces every
nonzero entry of the first derivative to have eigenvalue sum exactly one. -/
theorem qfim_eq {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {A : EuclideanSpace ℝ ι → Matrix n n ℂ} {x : EuclideanSpace ℝ ι}
    (h : (A x).IsHermitian) (i j : ι)
    (hi : pderiv A x i * A x + A x * pderiv A x i = pderiv A x i) :
    qfim A x i j = 2 * (pderiv A x i * pderiv A x j).trace.re := by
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
  have ha := congrArg (fun M => T M) hi
  simp only [map_add, map_mul, hd] at ha
  rw [qfim, dif_pos h, of_apply, ← ht (pderiv A x i * pderiv A x j), map_mul]
  simp only [he, trace, diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply congrArg (fun t : ℝ => 2 * t)
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hz : T (pderiv A x i) k l = 0
  · simp [hz]
  have hb := congrArg (fun M => M k l) ha
  simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal] at hb
  have hs : h.eigenvalues k + h.eigenvalues l = 1 := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ hz
    rw [Complex.ofReal_add, Complex.ofReal_one, one_mul, add_mul, add_comm,
      mul_comm (h.eigenvalues l : ℂ)]
    exact hb
  simp [hs]

open Filter Topology

theorem idem_deriv_line {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    (A : EuclideanSpace ℝ ι → Matrix n n ℂ) (x : EuclideanSpace ℝ ι) (i : ι)
    (h : ∀ᶠ y in 𝓝 x, A y * A y = A y)
    (hd : ∀ a b, LineDifferentiableAt ℝ (fun y => A y a b) x (EuclideanSpace.single i 1)) :
    pderiv A x i * A x + A x * pderiv A x i = pderiv A x i := by
  let v := EuclideanSpace.single i (1 : ℝ)
  have h₁ (a b) : HasDerivAt (fun t : ℝ => A (x + t • v) a b) (pderiv A x i a b) 0 :=
    (hd a b).hasLineDerivAt
  ext a b : 1
  have h₂ : HasLineDerivAt ℝ (fun y => (A y * A y) a b)
      ((pderiv A x i * A x + A x * pderiv A x i) a b) x v := by
    simp only [HasLineDerivAt, Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro c _
    simpa only [zero_smul, add_zero] using (h₁ a c).fun_mul (h₁ c b)
  have he : (fun y => A y a b) =ᶠ[𝓝 x] (fun y => (A y * A y) a b) := by
    filter_upwards [h] with y hy
    exact congrArg (fun M => M a b) hy.symm
  exact (h₂.congr_of_eventuallyEq he).lineDeriv.symm

theorem idem_deriv {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    (A : EuclideanSpace ℝ ι → Matrix n n ℂ) (x : EuclideanSpace ℝ ι) (i : ι)
    (h : ∀ᶠ y in 𝓝 x, A y * A y = A y)
    (hd : ∀ a b, DifferentiableAt ℝ (fun y => A y a b) x) :
    pderiv A x i * A x + A x * pderiv A x i = pderiv A x i :=
  idem_deriv_line A x i h fun a b => (hd a b).lineDifferentiableAt

end ZhouQfi

namespace ZhouQfi
open Matrix PurifMetrology
open scoped ComplexOrder

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {A : EuclideanSpace ℝ ι → Matrix n n ℂ} {x : EuclideanSpace ℝ ι}

/-- For a projector model the Fisher quadratic form is a squared Frobenius
norm. Linear independence of the derivative matrices makes it positive. -/
theorem posDef (h : (A x).IsHermitian)
    (hi : ∀ i, pderiv A x i * A x + A x * pderiv A x i = pderiv A x i)
    (hD : ∀ i, (pderiv A x i).IsHermitian)
    (hinj : ∀ c : ι → ℝ, (∑ i, c i • pderiv A x i) = 0 → c = 0) :
    (qfim A x).PosDef := by
  have hq (i j : ι) := qfim_eq h i j (hi i)
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.IsHermitian.ext ?_, ?_⟩
  · intro i j
    rw [hq, hq, star_trivial, trace_mul_comm]
  intro c hc
  let D := ∑ i, c i • pderiv A x i
  have hDne : D ≠ 0 := fun hz => hc (hinj c hz)
  have hDs : Dᴴ = D := by
    simp [D, Matrix.conjTranspose_sum, fun i => (hD i).eq]
  have htr : 0 < (Dᴴ * D).trace :=
    lt_of_le_of_ne (Matrix.posSemidef_conjTranspose_mul_self D).trace_nonneg
      (Ne.symm (mt Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hDne))
  have hpos := Complex.pos_iff.mp htr |>.1
  rw [hDs] at hpos
  suffices he : star c ⬝ᵥ qfim A x *ᵥ c = 2 * (D * D).trace.re by
    rw [he]
    exact mul_pos (by norm_num) hpos
  simp only [D, dotProduct, mulVec, Pi.star_apply, star_trivial, hq, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm, trace_sum, trace_smul, Complex.re_sum,
    Complex.smul_re, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [trace_mul_comm]
  ring

/-- No rank condition is needed in this direction. A linear dependence of
the state derivatives is also a dependence of the columns of the QFIM. -/
theorem injective (hp : (qfim A x).PosDef) (c : ι → ℝ)
    (hc : (∑ i, c i • pderiv A x i) = 0) : c = 0 := by
  by_contra hn
  apply (hp.dotProduct_mulVec_pos hn).ne'
  suffices hz : qfim A x *ᵥ c = 0 by rw [hz, dotProduct_zero]
  by_cases h : (A x).IsHermitian
  · let v := fun k => WithLp.ofLp (h.eigenvectorBasis k)
    have he (k l : n) :
        (∑ j, c j • (star (v l) ⬝ᵥ (pderiv A x j *ᵥ v k))) = 0 := by
      have heq := congrArg (fun M => star (v l) ⬝ᵥ (M *ᵥ v k)) hc
      simpa only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
        zero_mulVec, dotProduct_zero] using heq
    ext i
    rw [qfim, dif_pos h, mulVec, dotProduct]
    simp only [of_apply, Pi.zero_apply,
      mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hs : 0 < h.eigenvalues k + h.eigenvalues l
    · simp only [if_pos hs, div_mul_eq_mul_div, ← Finset.sum_div]
      refine div_eq_zero_iff.mpr (Or.inl ?_)
      have hz := congrArg (fun z => ((star (v k) ⬝ᵥ (pderiv A x i *ᵥ v l)) * z).re) (he k l)
      simp only [Finset.mul_sum, mul_smul_comm, Complex.re_sum, Complex.smul_re,
        smul_eq_mul, mul_zero, Complex.zero_re] at hz
      simpa only [v, mul_comm] using hz
    · simp [hs]
  · simp [qfim, h]

end ZhouQfi

open PurifMetrology Matrix

/-- The environment is orthonormal in a neighborhood. Only at the chosen
point do we require the derivative and basis identities. -/
structure ZhouAt {r : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1))))
    (f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ))
    (H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ)
    (φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))) : Prop where
  isOpen : IsOpen Ω
  orthonormal : ∀ ψ ∈ Ω, ∀ j l, star (f j ψ) ⬝ᵥ f l ψ = if j = l then 1 else 0
  deriv_eq : ∀ i j a,
    HasLineDerivAt ℝ (fun φ' => f j φ' a) ((-Complex.I • (H i φ *ᵥ f j φ)) a) φ
      (EuclideanSpace.single i 1)
  traceless : ∀ i, (H i φ).trace = 0
  linearIndependent : LinearIndependent ℝ (fun i => H i φ)

namespace ZhouDer
open Matrix PurifMetrology Filter
open scoped Topology

variable {m d r : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1)))}
    {f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ)}
    {H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ}
    {θ : EuclideanSpace ℝ (Fin m)} {φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))}

/-- Environmental orthonormality makes the matrix with columns `f` unitary. -/
noncomputable def U
    {ψ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))} (hE : ZhouAt Ω f H ψ) (hφ : φ ∈ Ω) : Matrix.unitaryGroup (Fin r) ℂ :=
  ⟨Matrix.of fun a j => f j φ a, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j : 1
    rw [Matrix.one_apply]
    exact hE.orthonormal φ hφ i j⟩

lemma U_apply
    {ψ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))} (hE : ZhouAt Ω f H ψ) (hφ : φ ∈ Ω) (a j : Fin r) :
    (U hE hφ).val a j = f j φ a := rfl

lemma herm (hrd : r ≤ d) :
    (purFamily hrd lam e f (joinParam θ φ)).IsHermitian := by
  simp only [purFamily, proj, IsHermitian, conjTranspose_vecMulVec, star_star]

lemma idemp (hrd : r ≤ d) (hS : SpectralOn Θ ρ r lam e)
    {ψ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))} (hE : ZhouAt Ω f H ψ)
    (hθ : θ ∈ Θ) (hφ : φ ∈ Ω) :
    purFamily hrd lam e f (joinParam θ φ) * purFamily hrd lam e f (joinParam θ φ) =
      purFamily hrd lam e f (joinParam θ φ) := by
  have hn := ZhouTrace.norm hrd hS hθ (U hE hφ)
  change star (purVec hrd lam e f θ φ) ⬝ᵥ purVec hrd lam e f θ φ = 1 at hn
  change proj (purVec hrd lam e f θ φ) * proj (purVec hrd lam e f θ φ) = _
  unfold proj
  rw [vecMulVec_mul_vecMulVec, hn, one_smul]
  rfl

section Lines
variable {k : ℕ}
lemma inr_line (θ : EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin k))
    (i : Fin k) (t : ℝ) :
    joinParam θ φ + t • EuclideanSpace.single (Sum.inr i) 1 =
      joinParam θ (φ + t • EuclideanSpace.single i 1) := by
  ext j
  cases j <;> simp [joinParam, Pi.single_apply]

lemma inl_line (θ : EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin k))
    (i : Fin m) (t : ℝ) :
    joinParam θ φ + t • EuclideanSpace.single (Sum.inl i) 1 =
      joinParam (θ + t • EuclideanSpace.single i 1) φ := by
  ext j
  cases j <;> simp [joinParam, Pi.single_apply]
end Lines

/-- Joint state vector in the parameter space with system and environment coordinates. -/
noncomputable def V (hrd : r ≤ d)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ))
    (z : EuclideanSpace ℝ (Fin m ⊕ Fin (r ^ 2 - 1))) :=
  purVec hrd lam e f (thetaPart z) (phiPart z)

lemma d_inr (hrd : r ≤ d) (hE : ZhouAt Ω f H φ) (_hφ : φ ∈ Ω)
    (θ : EuclideanSpace ℝ (Fin m)) (i : Fin (r ^ 2 - 1)) (a : Fin d × Fin r) :
    HasLineDerivAt ℝ (fun z => V hrd lam e f z a)
      (purVec hrd lam e (fun j t => -Complex.I • (H i t *ᵥ f j t)) θ φ a)
      (joinParam θ φ) (EuclideanSpace.single (Sum.inr i) 1) := by
  simp only [HasLineDerivAt, inr_line]
  change HasDerivAt (fun t : ℝ =>
    purVec hrd lam e f θ (φ + t • EuclideanSpace.single i 1) a) _ 0
  unfold purVec
  apply HasDerivAt.fun_sum
  intro j _
  exact HasDerivAt.const_mul _ (hE.deriv_eq i j a.2)

lemma d_proj {ι n : Type*} [Fintype ι] [DecidableEq ι]
    {v : EuclideanSpace ℝ ι → n → ℂ} {w : n → ℂ} {z : EuclideanSpace ℝ ι} {i : ι}
    (hd : ∀ a, HasLineDerivAt ℝ (fun x => v x a) (w a) z (EuclideanSpace.single i 1))
    (a b : n) :
    HasLineDerivAt ℝ (fun x => proj (v x) a b)
      ((vecMulVec w (star (v z)) + vecMulVec (v z) (star w)) a b)
      z (EuclideanSpace.single i 1) := by
  unfold HasLineDerivAt at *
  simpa only [zero_smul, add_zero] using! (hd a).fun_mul (hd b).star

lemma pderiv_inr (hrd : r ≤ d) (hE : ZhouAt Ω f H φ) (hφ : φ ∈ Ω)
    (θ : EuclideanSpace ℝ (Fin m)) (i : Fin (r ^ 2 - 1)) :
    pderiv (purFamily hrd lam e f) (joinParam θ φ) (Sum.inr i) =
      vecMulVec (purVec hrd lam e (fun j t => -Complex.I • (H i t *ᵥ f j t)) θ φ)
        (star (purVec hrd lam e f θ φ)) +
      vecMulVec (purVec hrd lam e f θ φ)
        (star (purVec hrd lam e (fun j t => -Complex.I • (H i t *ᵥ f j t)) θ φ)) := by
  ext a b : 1
  exact (d_proj (d_inr (lam := lam) (e := e) hrd hE hφ θ i) a b).lineDeriv


lemma d_V (hrd : r ≤ d) (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω)
    (i : Fin m ⊕ Fin (r ^ 2 - 1)) (a : Fin d × Fin r) :
    HasLineDerivAt ℝ (fun z => V hrd lam e f z a)
      (pderivVec (V hrd lam e f) (joinParam θ φ) i a) (joinParam θ φ)
      (EuclideanSpace.single i 1) := by
  refine LineDifferentiableAt.hasLineDerivAt ?_
  cases i with
  | inr i => exact (d_inr hrd hE hφ θ i a).lineDifferentiableAt
  | inl i =>
    simp only [LineDifferentiableAt, inl_line]
    have hd : DifferentiableAt ℝ (fun y => purVec hrd lam e f y φ a) θ := by
      unfold purVec
      apply DifferentiableAt.fun_sum
      intro j _
      let k := Fin.castLE hrd j
      have hl := ((hS.smooth_lam k).contDiffAt (hΘo.mem_nhds hθ)).differentiableAt (by norm_num)
      have he := ((hS.smooth_e k a.1).contDiffAt (hΘo.mem_nhds hθ)).differentiableAt (by norm_num)
      exact ((Complex.ofRealCLM.differentiableAt.comp θ
        (hl.sqrt (hS.pos _ hθ k j.isLt).ne')).mul he).mul_const _
    exact (hd.lineDifferentiableAt (v := EuclideanSpace.single i 1))

lemma d_purFamily (hrd : r ≤ d) (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω)
    (i : Fin m ⊕ Fin (r ^ 2 - 1)) (a b : Fin d × Fin r) :
    HasLineDerivAt ℝ (fun z => purFamily hrd lam e f z a b)
      (pderiv (purFamily hrd lam e f) (joinParam θ φ) i a b)
      (joinParam θ φ) (EuclideanSpace.single i 1) :=
  (d_proj (d_V hrd hΘo hS hE hθ hφ i) a b).lineDifferentiableAt.hasLineDerivAt

lemma pderiv_eq (hrd : r ≤ d) (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω)
    (i : Fin m ⊕ Fin (r ^ 2 - 1)) :
    pderiv (purFamily hrd lam e f) (joinParam θ φ) i =
      vecMulVec (pderivVec (V hrd lam e f) (joinParam θ φ) i)
        (star (purVec hrd lam e f θ φ)) +
      vecMulVec (purVec hrd lam e f θ φ)
        (star (pderivVec (V hrd lam e f) (joinParam θ φ) i)) := by
  ext a b : 1
  exact (d_proj (d_V hrd hΘo hS hE hθ hφ i) a b).lineDeriv

lemma hermD (hrd : r ≤ d) (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω)
    (i : Fin m ⊕ Fin (r ^ 2 - 1)) :
    (pderiv (purFamily hrd lam e f) (joinParam θ φ) i).IsHermitian := by
  rw [pderiv_eq hrd hΘo hS hE hθ hφ i]
  simp only [IsHermitian, conjTranspose_add, conjTranspose_vecMulVec, star_star, add_comm]

/-- Differentiate the projection identity entrywise. The identity need only hold
locally on the line itself, so joint differentiability is unnecessary. -/
lemma diff_idempotent {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    {P : EuclideanSpace ℝ ι → Matrix n n ℂ} {z : EuclideanSpace ℝ ι} {i : ι}
    (hd : ∀ a b, HasLineDerivAt ℝ (fun x => P x a b)
      (pderiv P z i a b) z (EuclideanSpace.single i 1))
    (hp : ∀ᶠ t : ℝ in 𝓝 0, P (z + t • EuclideanSpace.single i 1) *
      P (z + t • EuclideanSpace.single i 1) = P (z + t • EuclideanSpace.single i 1)) :
    pderiv P z i * P z + P z * pderiv P z i = pderiv P z i := by
  unfold HasLineDerivAt at hd
  ext a b : 1
  have hmul : HasDerivAt (fun t : ℝ => (P (z + t • EuclideanSpace.single i 1) *
      P (z + t • EuclideanSpace.single i 1)) a b)
      ((pderiv P z i * P z + P z * pderiv P z i) a b) 0 := by
    simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro j _
    simpa only [zero_smul, add_zero] using (hd a j).fun_mul (hd j b)
  apply hmul.unique
  apply (hd a b).congr_of_eventuallyEq
  filter_upwards [hp] with t ht
  exact congrArg (fun M => M a b) ht

lemma idempD (hrd : r ≤ d) (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω)
    (i : Fin m ⊕ Fin (r ^ 2 - 1)) :
    pderiv (purFamily hrd lam e f) (joinParam θ φ) i * purFamily hrd lam e f (joinParam θ φ) +
      purFamily hrd lam e f (joinParam θ φ) * pderiv (purFamily hrd lam e f) (joinParam θ φ) i =
      pderiv (purFamily hrd lam e f) (joinParam θ φ) i := by
  apply diff_idempotent (d_purFamily hrd hΘo hS hE hθ hφ i)
  cases i with
  | inl j =>
    have ho : ∀ᶠ t : ℝ in 𝓝 0, θ + t • EuclideanSpace.single j 1 ∈ Θ :=
      (show Continuous (fun t : ℝ => θ + t • EuclideanSpace.single j 1) by fun_prop).continuousAt
        (hΘo.mem_nhds (by simpa using hθ))
    filter_upwards [ho] with t ht
    rw [inl_line]
    exact idemp hrd hS hE ht hφ
  | inr j =>
    have ho : ∀ᶠ t : ℝ in 𝓝 0, φ + t • EuclideanSpace.single j 1 ∈ Ω :=
      (show Continuous (fun t : ℝ => φ + t • EuclideanSpace.single j 1) by fun_prop).continuousAt
        (hE.isOpen.mem_nhds (by simpa using hφ))
    filter_upwards [ho] with t ht
    rw [inr_line]
    exact idemp hrd hS hE hθ ht

end ZhouDer

namespace ZhouEnv
open Matrix PurifMetrology

variable {m d r : ℕ}
variable {S : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}
    {Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1)))}
    {f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ)}
    {H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ}
    {φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))}

lemma outer_times {n : Type*} [Fintype n] (u v w : n → ℂ) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [vecMulVec_mulVec]
  funext j
  exact mul_comm _ _

/-- A real linear combination of vector variations which kills the projector
is parallel to the original normalized vector. -/
lemma parallel {n ι : Type*} [Fintype n] [Fintype ι] (v : n → ℂ)
    (hn : star v ⬝ᵥ v = 1) (w : ι → n → ℂ) (c : ι → ℝ)
    (h : (∑ i, c i • (vecMulVec (w i) (star v) + vecMulVec v (star (w i)))) = 0) :
    ∃ z : ℂ, (∑ i, c i • w i) = z • v := by
  have he := congrArg (fun M => M *ᵥ v) h
  simp only [sum_mulVec, smul_mulVec, add_mulVec, outer_times, hn, one_smul,
    smul_add, Finset.sum_add_distrib, zero_mulVec] at he
  refine ⟨-(∑ i, c i • (star (w i) ⬝ᵥ v)), ?_⟩
  rw [neg_smul, Finset.sum_smul]
  simp_rw [smul_assoc]
  exact eq_neg_of_add_eq_zero_left he

lemma recover_scalar (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    {U V : Matrix (Fin r) (Fin r) ℂ} {z : ℂ}
    (h : purU hrd lam e θ U = z • purU hrd lam e θ V) : U = z • V := by
  apply Matrix.ext
  intro a j
  have hpos := hS.pos θ hθ (Fin.castLE hrd j) j.isLt
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hpos).ne')
  rw [← ZhouTrace.recover hrd hS hθ U a j, h, Matrix.smul_apply, smul_eq_mul,
    mul_left_comm, ← ZhouTrace.recover hrd hS hθ V a j]
  simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Fintype.sum_congr _ _ fun x => ?_
  ring

lemma columns_unitary (hE : ZhouAt Ω f H φ) (hφ : φ ∈ Ω) :
    (Matrix.of fun a j => f j φ a) ∈ Matrix.unitaryGroup (Fin r) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  apply Matrix.ext
  intro j k
  rw [Matrix.one_apply]
  exact hE.orthonormal φ hφ j k

lemma sum_variation (hrd : r ≤ d) (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (θ : EuclideanSpace ℝ (Fin m))
    (f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ))
    (H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ)
    (φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))) (c : Fin (r ^ 2 - 1) → ℝ) :
    (∑ i, c i • purVec hrd lam e (fun j x => -Complex.I • (H i x *ᵥ f j x)) θ φ) =
      purU hrd lam e θ ((-Complex.I • (∑ i, c i • H i φ)) * (Matrix.of fun a j => f j φ a)) := by
  funext p
  simp only [Matrix.smul_mul, Matrix.sum_mul]
  simp only [purVec, purU, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, Pi.smul_apply,
    Finset.sum_apply, Complex.real_smul, smul_eq_mul, Finset.mul_sum, mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun j => ?_
  refine Fintype.sum_congr _ _ fun i => ?_
  refine Fintype.sum_congr _ _ fun a => ?_
  ring

lemma traceless_scalar {A : Matrix (Fin r) (Fin r) ℂ} (ht : A.trace = 0)
    {U : Matrix (Fin r) (Fin r) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ)
    {z : ℂ} (h : (-Complex.I • A) * U = z • U) : A = 0 := by
  by_cases hr : r = 0
  · subst r
    ext i
    exact Fin.elim0 i
  have he := congrArg (fun M => M * star U) h
  have hmul : U * star U = 1 := hU.2
  simp only [Matrix.mul_assoc, Matrix.smul_mul, hmul, Matrix.mul_one] at he
  have htr := congrArg Matrix.trace he
  rw [Matrix.trace_smul, ht, smul_zero, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul] at htr
  have hz := (mul_eq_zero.mp htr.symm).resolve_right (by exact_mod_cast hr)
  rw [hz, zero_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

lemma inj_of_inr (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (hE : ZhouAt Ω f H φ) (hφ : φ ∈ Ω)
    (c : Fin (r ^ 2 - 1) → ℝ)
    (h : (∑ i, c i • (vecMulVec
        (purVec hrd lam e (fun j x => -Complex.I • (H i x *ᵥ f j x)) θ φ)
        (star (purVec hrd lam e f θ φ)) +
      vecMulVec (purVec hrd lam e f θ φ) (star
        (purVec hrd lam e (fun j x => -Complex.I • (H i x *ᵥ f j x)) θ φ)))) = 0) : c = 0 := by
  have hu := columns_unitary hE hφ
  have hn : star (purVec hrd lam e f θ φ) ⬝ᵥ purVec hrd lam e f θ φ = 1 :=
    ZhouTrace.norm hrd hS hθ ⟨_, hu⟩
  obtain ⟨z, hz⟩ := parallel _ hn
    (fun i => purVec hrd lam e (fun j x => -Complex.I • (H i x *ᵥ f j x)) θ φ) c h
  rw [sum_variation hrd lam e θ f H φ c] at hz
  have ht : (∑ i, c i • H i φ).trace = 0 := by
    simp [Matrix.trace_sum, Matrix.trace_smul, hE.traceless]
  have he := traceless_scalar ht hu (z := z) (recover_scalar hrd hS hθ hz)
  exact funext (Fintype.linearIndependent_iff.mp (hE.linearIndependent) c he)

/-- The traceless environmental generators have independent projector derivatives. -/
theorem injective (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (hE : ZhouAt Ω f H φ) (hφ : φ ∈ Ω) (c : Fin (r ^ 2 - 1) → ℝ)
    (h : (∑ i, c i • pderiv (purFamily hrd lam e f) (joinParam θ φ) (Sum.inr i)) = 0) :
    c = 0 := by
  apply inj_of_inr hrd hS hθ hE hφ c
  simp only [ZhouDer.pderiv_inr hrd hE hφ θ] at h
  exact h

end ZhouEnv

namespace ZhouMarginal
open Matrix PurifMetrology Topology Filter

variable {m d r : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1)))}
    {f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ)}
    {H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ}
    {θ : EuclideanSpace ℝ (Fin m)}
    {φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))}

/-- The derivative of the reduced state in a coordinate of the joint model.
Only the system coordinates survive the partial trace. -/
theorem derivative (hrd : r ≤ d) (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω)
    (hD : ∀ (i : Fin m ⊕ Fin (r ^ 2 - 1)) (a b : Fin d × Fin r),
      HasLineDerivAt ℝ (fun x => purFamily hrd lam e f x a b)
        (pderiv (purFamily hrd lam e f) (joinParam θ φ) i a b)
        (joinParam θ φ) (EuclideanSpace.single i 1))
    (i : Fin m ⊕ Fin (r ^ 2 - 1)) (a b : Fin d) :
    (∑ j, pderiv (purFamily hrd lam e f) (joinParam θ φ) i (a,j) (b,j)) =
      Sum.elim (fun k => pderiv ρ θ k a b) (fun _ => (0 : ℂ)) i := by
  let z (t : ℝ) := joinParam θ φ + t • EuclideanSpace.single i 1
  have hz : Tendsto z (𝓝 0) (𝓝 (joinParam θ φ)) := by
    simpa [z] using (show Continuous z by unfold z; fun_prop).tendsto 0
  have hsys : Tendsto (fun t => thetaPart (z t)) (𝓝 0) (𝓝 θ) := by
    have h : Continuous (thetaPart (m := m) (k := r ^ 2 - 1)) := by
      unfold thetaPart
      fun_prop
    exact (h.tendsto _).comp hz
  have henv : Tendsto (fun t => phiPart (z t)) (𝓝 0) (𝓝 φ) := by
    have h : Continuous (phiPart (m := m) (k := r ^ 2 - 1)) := by
      unfold phiPart
      fun_prop
    exact (h.tendsto _).comp hz
  have hsum : HasDerivAt (fun t => ∑ j, purFamily hrd lam e f (z t) (a,j) (b,j))
      (∑ j, pderiv (purFamily hrd lam e f) (joinParam θ φ) i (a,j) (b,j)) 0 :=
    HasDerivAt.fun_sum (fun j _ => hD i (a,j) (b,j))
  have heq : (fun t => ρ (thetaPart (z t)) a b) =ᶠ[𝓝 (0 : ℝ)]
      fun t => ∑ j, purFamily hrd lam e f (z t) (a,j) (b,j) := by
    filter_upwards [hsys.eventually (hΘo.eventually_mem hθ),
      henv.eventually (hE.isOpen.eventually_mem hφ)] with t ht hu
    let U : Matrix.unitaryGroup (Fin r) ℂ := ⟨Matrix.of (fun a j => f j (phiPart (z t)) a), by
      apply Matrix.mem_unitaryGroup_iff'.mpr
      ext j l : 1
      rw [Matrix.one_apply]
      exact hE.orthonormal _ hu j l⟩
    exact (ZhouTrace.partialTrace hrd hS ht U a b).symm
  refine (hsum.congr_of_eventuallyEq heq).deriv.symm.trans ?_
  dsimp only [z]
  cases i with
  | inl i =>
    have he (t : ℝ) :
        thetaPart (joinParam θ φ + t • EuclideanSpace.single (.inl i) 1) =
          θ + t • EuclideanSpace.single i 1 := by
      ext j
      simp [thetaPart, joinParam]
    simp only [he]
    rfl
  | inr i =>
    have he (t : ℝ) :
        thetaPart (joinParam θ φ + t • EuclideanSpace.single (.inr i) 1) = θ := by
      ext j
      simp [thetaPart, joinParam]
    simp only [he]
    exact (hasDerivAt_const (0 : ℝ) (ρ θ a b)).deriv

theorem mixed (hrd : r ≤ d) (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω)
    (hD : ∀ (i : Fin m ⊕ Fin (r ^ 2 - 1)) (a b : Fin d × Fin r),
      HasLineDerivAt ℝ (fun x => purFamily hrd lam e f x a b)
        (pderiv (purFamily hrd lam e f) (joinParam θ φ) i a b)
        (joinParam θ φ) (EuclideanSpace.single i 1))
    (c : (Fin m ⊕ Fin (r ^ 2 - 1)) → ℝ)
    (hc : (∑ i, c i • pderiv (purFamily hrd lam e f) (joinParam θ φ) i) = 0) :
    (∑ i, c (.inl i) • pderiv ρ θ i) = 0 := by
  ext a b : 1
  have h := congrArg (fun A : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ =>
    ∑ j : Fin r, A (a,j) (b,j)) hc
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, Finset.sum_const_zero] at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.smul_sum, derivative hrd hΘo hS hE hθ hφ hD] at h
  rw [Fintype.sum_sum_type] at h
  simpa [Matrix.sum_apply] using h

end ZhouMarginal

namespace ZhouPoint

/-- The reduced derivative kills the system coefficients first. The remaining
environmental coefficients vanish because a traceless scalar is zero. -/
theorem positive {m d r : ℕ} (hrd : r ≤ d)
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    {Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1)))}
    {f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ)}
    {H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ}
    {θ : EuclideanSpace ℝ (Fin m)} {φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))}
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω) (hp : (qfim ρ θ).PosDef) :
    (qfim (purFamily hrd lam e f) (joinParam θ φ)).PosDef := by
  apply ZhouQfi.posDef (ZhouDer.herm hrd) (ZhouDer.idempD hrd hΘo hS hE hθ hφ)
    (ZhouDer.hermD hrd hΘo hS hE hθ hφ)
  intro c hc
  have hleft := ZhouQfi.injective hp (fun i => c (.inl i))
    (ZhouMarginal.mixed hrd hΘo hS hE hθ hφ (ZhouDer.d_purFamily hrd hΘo hS hE hθ hφ) c hc)
  have hl (i) : c (.inl i) = 0 := congrFun hleft i
  rw [Fintype.sum_sum_type] at hc
  simp only [hl, zero_smul, Finset.sum_const_zero, zero_add] at hc
  have hr := ZhouEnv.injective hrd hS hθ hE hφ (fun i => c (.inr i)) hc
  funext i
  cases i with
  | inl j => exact hl j
  | inr j => exact congrFun hr j

end ZhouPoint

namespace ZhouSmooth
open Matrix PurifMetrology NormedSpace Filter
open scoped Topology Matrix.Norms.L2Operator
noncomputable section

variable {m d r : ℕ}
abbrev Param (r : ℕ) := EuclideanSpace ℝ (Fin (r ^ 2 - 1))
abbrev Sys (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Both (m r : ℕ) := EuclideanSpace ℝ (Fin m ⊕ Fin (r ^ 2 - 1))
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ
abbrev Gen (r : ℕ) := Fin (r ^ 2 - 1) → Mat r

variable {S : Set (Sys m)}
    {ρ : Sys m → Mat d}
    {lam : Fin d → Sys m → ℝ}
    {e : Fin d → Sys m → (Fin d → ℂ)}
    {θ : Sys m}
    {H : Gen r}

lemma unitaryExp (hH : IsTracelessHermitianBasis H) (φ : Param r) :
    expChart H φ ∈ Matrix.unitaryGroup (Fin r) ℂ := by
  let X := -Complex.I • ∑ i, (φ i : ℂ) • H i
  have hX : star X = -X := by
    have hb (i) := (hH.1 i).eq
    rw [Matrix.star_eq_conjTranspose]
    simp [X, Matrix.conjTranspose_sum, hb]
  change exp X ∈ unitary (Mat r)
  rw [Unitary.mem_iff, star_exp, hX, ← Matrix.exp_add_of_commute _ _
    (Commute.refl X).neg_left, ← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right]
  simp

lemma hermitian (hrd : r ≤ d) (lam : Fin d → Sys m → ℝ)
    (e : Fin d → Sys m → (Fin d → ℂ))
    (H : Gen r) (U : Matrix.unitaryGroup (Fin r) ℂ) (θ : Sys m) :
    (purCFamily hrd lam e H U (joinParam θ 0)).IsHermitian := by
  simp only [purCFamily, proj, IsHermitian, conjTranspose_vecMulVec, star_star]

lemma idem (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hH : IsTracelessHermitianBasis H)
    (U : Matrix.unitaryGroup (Fin r) ℂ) {x : Both m r} (hx : thetaPart x ∈ S) :
    purCFamily hrd lam e H U x * purCFamily hrd lam e H U x =
      purCFamily hrd lam e H U x := by
  let V : Matrix.unitaryGroup (Fin r) ℂ := ⟨expChart H (phiPart x), unitaryExp hH _⟩
  have hn := ZhouTrace.norm hrd hS hx (V * U)
  change star (purC hrd lam e H U (thetaPart x) (phiPart x)) ⬝ᵥ
    purC hrd lam e H U (thetaPart x) (phiPart x) = 1 at hn
  simp only [purCFamily, proj, Matrix.vecMulVec_mul_vecMulVec, hn, one_smul]

lemma ctTheta : ContDiff ℝ 1 (thetaPart : Both m r → Sys m) := by
  apply (contDiff_piLp 2).mpr
  intro j
  exact (EuclideanSpace.proj (Sum.inl j) : Both m r →L[ℝ] ℝ).contDiff

lemma ctPhi : ContDiff ℝ 1 (phiPart : Both m r → Param r) := by
  apply (contDiff_piLp 2).mpr
  intro j
  exact (EuclideanSpace.proj (Sum.inr j) : Both m r →L[ℝ] ℝ).contDiff

lemma ctJoin : ContDiff ℝ 1 (fun θ : Sys m => (joinParam θ (0 : Param r))) := by
  apply (contDiff_piLp 2).mpr
  rintro (j|j)
  · exact (EuclideanSpace.proj j : Sys m →L[ℝ] ℝ).contDiff
  · exact contDiff_const

lemma ctChart (H : Gen r) : ContDiff ℝ 1 (expChart H) := by
  have expC : ContDiff ℝ 1 (exp : Mat r → Mat r) :=
    contDiff_iff_contDiffAt.mpr fun x => (exp_analytic x).contDiffAt
  unfold expChart
  apply expC.comp
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro i _
  exact (Complex.ofRealCLM.contDiff.comp
    (EuclideanSpace.proj i : Param r →L[ℝ] ℝ).contDiff).smul contDiff_const

set_option maxHeartbeats 800000 in
lemma ctPur (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hSo : IsOpen S)
    (H : Gen r) (z : Both m r × Mat r) (hz : thetaPart z.1 ∈ S) (a : Fin d × Fin r) :
    ContDiffAt ℝ 1 (fun p : Both m r × Mat r =>
      purC hrd lam e H p.2 (thetaPart p.1) (phiPart p.1) a) z := by
  have cθ : ContDiff ℝ 1 (fun p : Both m r × Mat r => thetaPart p.1) :=
    ctTheta.comp contDiff_fst
  have cφ : ContDiff ℝ 1 (fun p : Both m r × Mat r => phiPart p.1) :=
    ctPhi.comp contDiff_fst
  have cM : ContDiff ℝ 1 (fun p : Both m r × Mat r => expChart H (phiPart p.1) * p.2) :=
    ((ctChart H).comp cφ).mul contDiff_snd
  unfold purC purU
  apply ContDiffAt.sum
  intro j _
  let k := Fin.castLE hrd j
  have cl : ContDiffAt ℝ 1 (lam k) (thetaPart z.1) :=
    ((hS.smooth_lam k).contDiffAt (hSo.mem_nhds hz)).of_le (by norm_num)
  have ce : ContDiffAt ℝ 1 (fun θ => e k θ a.1) (thetaPart z.1) :=
    ((hS.smooth_e k a.1).contDiffAt (hSo.mem_nhds hz)).of_le (by norm_num)
  have csq := (cl.sqrt (hS.pos _ hz k j.isLt).ne').comp z cθ.contDiffAt
  have cM' := (Matrix.entryLinearMap ℝ ℂ a.2 j).toContinuousLinearMap.contDiff.comp cM
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp z csq).mul
    (ce.comp z cθ.contDiffAt)).mul cM'.contDiffAt

lemma ctFamily (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hSo : IsOpen S)
    (H : Gen r) (z : Both m r × Mat r) (hz : thetaPart z.1 ∈ S) (a b : Fin d × Fin r) :
    ContDiffAt ℝ 1 (fun p : Both m r × Mat r =>
      purCFamily hrd lam e H p.2 p.1 a b) z := by
  exact (ctPur hrd hS hSo H z hz a).mul
    (Complex.conjCLE.contDiff.contDiffAt.comp z (ctPur hrd hS hSo H z hz b))


lemma fixedLine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E × F → ℂ) (x : E) (U : F)
    (h : ContDiffAt ℝ 1 g (x,U)) (v : E) :
    lineDeriv ℝ (fun y => g (y,U)) x v = fderiv ℝ g (x,U) (v,0) := by
  apply HasLineDerivAt.lineDeriv
  have hd := (h.differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt (v,0)
  simpa [HasLineDerivAt, Prod.mk_add_mk] using hd

set_option maxHeartbeats 800000 in
lemma cont (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hSo : IsOpen S)
    (H : Gen r) (i : Fin m ⊕ Fin (r ^ 2 - 1)) :
    ContinuousOn (fun p : Sys m × Matrix.unitaryGroup (Fin r) ℂ =>
      pderiv (purCFamily hrd lam e H p.2) (joinParam p.1 0) i) (S ×ˢ Set.univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro a b
  let f : Both m r × Mat r → ℂ := fun p => purCFamily hrd lam e H p.2 p.1 a b
  let T := ↥(S ×ˢ (Set.univ : Set (Matrix.unitaryGroup (Fin r) ℂ)))
  let j : T → Both m r × Mat r := fun p => (joinParam p.val.1 0, p.val.2.val)
  have cj : Continuous j :=
    (ctJoin.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have hf (p : T) : ContDiffAt ℝ 1 f (j p) :=
    ctFamily hrd hS hSo H (j p) p.property.1 a b
  let v : Both m r := EuclideanSpace.single i 1
  change Continuous (fun p : T => lineDeriv ℝ (fun y => f (y,(j p).2)) (j p).1 v)
  have heq (p : T) : lineDeriv ℝ (fun y => f (y,(j p).2)) (j p).1 v =
      fderiv ℝ f (j p) (v,0) := fixedLine f _ _ (hf p) v
  simp_rw [heq]
  rw [continuous_iff_continuousAt]
  intro p
  exact ((hf p).continuousAt_fderiv one_ne_zero |>.comp cj.continuousAt).clm_apply
    continuousAt_const

/-- Every parameter derivative of the purification is tangent to the projector locus. -/
lemma deriv (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hSo : IsOpen S)
    (hH : IsTracelessHermitianBasis H) (U : Matrix.unitaryGroup (Fin r) ℂ)
    (hθ : θ ∈ S) (i : Fin m ⊕ Fin (r ^ 2 - 1)) :
    let A := purCFamily hrd lam e H U
    let x := joinParam θ (0 : Param r)
    pderiv A x i * A x + A x * pderiv A x i = pderiv A x i := by
  let x := joinParam θ (0 : Param r)
  apply ZhouQfi.idem_deriv
  · have hx : thetaPart x ∈ S := hθ
    have he : ∀ᶠ y in 𝓝 x, thetaPart y ∈ S := ctTheta.continuous.continuousAt
      (hSo.mem_nhds hx)
    filter_upwards [he] with y hy using idem hrd hS hH U hy
  intro a b
  have hf := ctFamily hrd hS hSo H (x,U.val) hθ a b
  have hj : DifferentiableAt ℝ (fun y => (y,U.val)) x :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  exact (hf.differentiableAt one_ne_zero).comp x hj

end
end ZhouSmooth

namespace ZhouZero
open Matrix PurifMetrology NormedSpace
open scoped Matrix.Norms.L2Operator

variable {r : ℕ}

noncomputable def col (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) (j : Fin r)
    (φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))) (a : Fin r) : ℂ :=
  (expChart H φ * U.val) a j

lemma orthonormal {H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ}
    (hH : IsTracelessHermitianBasis H) (U : Matrix.unitaryGroup (Fin r) ℂ)
    (φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))) (j l : Fin r) :
    star (col H U j φ) ⬝ᵥ col H U l φ = if j = l then 1 else 0 := by
  let V : Matrix.unitaryGroup (Fin r) ℂ := ⟨expChart H φ, ZhouSmooth.unitaryExp hH φ⟩
  have he := congrArg (fun A : Matrix (Fin r) (Fin r) ℂ => A j l)
    (Matrix.UnitaryGroup.star_mul_self (V * U))
  rw [Matrix.one_apply] at he
  exact he

lemma chart_deriv (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ)
    (i : Fin (r ^ 2 - 1)) :
    HasLineDerivAt ℝ (expChart H) (-Complex.I • H i) 0 (EuclideanSpace.single i 1) := by
  have h (t : ℝ) :
      expChart H (0 + t • EuclideanSpace.single i 1) = exp (t • (-Complex.I • H i)) := by
    unfold expChart
    simp [PiLp.single_apply, ite_smul, smul_comm t]
  unfold HasLineDerivAt
  simp_rw [h]
  simpa only [zero_smul, exp_zero, Matrix.one_mul] using
    hasDerivAt_exp_smul_const (-Complex.I • H i) (0 : ℝ)

lemma deriv (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) (i : Fin (r ^ 2 - 1)) (j a : Fin r) :
    HasLineDerivAt ℝ (fun φ => col H U j φ a) ((-Complex.I • (H i *ᵥ col H U j 0)) a)
      0 (EuclideanSpace.single i 1) := by
  have hd := chart_deriv H i
  unfold HasLineDerivAt at hd
  have hd' := (Matrix.entryLinearMap ℝ ℂ a j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) (hd.mul_const U.val)
  have hc : col H U j 0 = fun b => U.val b j := by
    funext b
    simp [col, expChart]
  rw [hc]
  rw [Matrix.smul_mul] at hd'
  exact hd'

end ZhouZero

namespace ZhouPos
open PurifMetrology Matrix
theorem center {m d r : ℕ} (hrd : r ≤ d)
    (Θ Θd : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA_Thm2 Θ Θd ρ r lam e)
    (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ) (hH : IsTracelessHermitianBasis H) :
    ∀ U : Matrix.unitaryGroup (Fin r) ℂ, ∀ θ ∈ closure Θ,
      (qfim (purCFamily hrd lam e H U) (joinParam θ 0)).PosDef := by
  intro U θ hθ
  have h : ZhouAt Set.univ (ZhouZero.col H U) (fun i _ => H i) 0 :=
    ⟨isOpen_univ, fun φ _ => ZhouZero.orthonormal hH U φ, ZhouZero.deriv H U, hH.2.1, hH.2.2⟩
  have ht := hA.closure_subset hθ
  have heq : purCFamily hrd lam e H U = purFamily hrd lam e (ZhouZero.col H U) := by
    rfl
  rw [heq]
  exact ZhouPoint.positive hrd hA.isOpen_ext hA.regular.spectral h ht
    (Set.mem_univ _) (hA.regular.qfim_posDef θ ht)
end ZhouPos

namespace ZhouCompact
open Matrix
open scoped Matrix.Norms.L2Operator

theorem unitaryCompact (r : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin r) ℂ) := by
  let M := Matrix (Fin r) (Fin r) ℂ
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : M) (‖(1 : M)‖ + 1)).of_isClosed_subset
    isClosed_unitary ?_
  intro U hU
  rw [Metric.mem_closedBall, dist_zero_right]
  have h : star U * U = 1 := hU.1
  have e : ‖star U * U‖ = ‖U‖ * ‖U‖ := CStarRing.norm_star_mul_self
  rw [h] at e
  change ‖U‖ ≤ ‖(1 : Matrix (Fin r) (Fin r) ℂ)‖ + 1
  nlinarith [sq_nonneg (‖U‖ - 1)]

end ZhouCompact

namespace ZhouUpper
open Matrix PurifMetrology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {m d r : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}
    {H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ}

/-- The pure-state formula makes continuity independent of any choice of eigenbasis. -/
lemma contQ (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hSo : IsOpen S)
    (hH : IsTracelessHermitianBasis H) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin m) × Matrix.unitaryGroup (Fin r) ℂ =>
      qfim (purCFamily hrd lam e H p.2) (joinParam p.1 0)) (S ×ˢ Set.univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro i j
  have hd k := continuousOn_iff_continuous_domRestrict.mp (ZhouSmooth.cont hrd hS hSo H k)
  have C := Complex.continuous_re.comp ((hd i).mul (hd j)).matrix_trace
  refine (continuous_const (y := (2 : ℝ)) |>.mul C).congr ?_
  intro p
  exact (ZhouQfi.qfim_eq (ZhouSmooth.hermitian hrd lam e H p.val.2 p.val.1) i j
    (ZhouSmooth.deriv hrd hS hSo hH p.val.2 p.property.1 i)).symm

end ZhouUpper

namespace ZhouLower
open Matrix PurifMetrology
open scoped RealInnerProductSpace

/-- A compact family of real positive definite matrices has a common strictly
positive lower bound. The uniform minimum argument also covers empty spheres. -/
lemma lower {n X : Type} [Fintype n] [DecidableEq n] [TopologicalSpace X]
    {K : Set X} (hk : IsCompact K) {A : X → Matrix n n ℝ} (hc : ContinuousOn A K)
    (hp : ∀ p ∈ K, (A p).PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ K, (A p - ε • (1 : Matrix n n ℝ)).PosSemidef := by
  let B := Metric.sphere (0 : EuclideanSpace ℝ n) 1
  let Q : X × EuclideanSpace ℝ n → ℝ := fun p =>
    p.2.ofLp ⬝ᵥ A p.1 *ᵥ p.2.ofLp
  have hq : ContinuousOn Q (K ×ˢ B) := by
    have hc' : ContinuousOn (fun p : X × EuclideanSpace ℝ n => A p.1) (K ×ˢ B) :=
      hc.comp continuous_fst.continuousOn (fun _ hx => hx.1)
    rw [continuousOn_iff_continuous_domRestrict] at hc' ⊢
    have cv : Continuous (fun p : ↥(K ×ˢ B) => p.val.2.ofLp) :=
      (EuclideanSpace.equiv n ℝ).continuous.comp (continuous_snd.comp continuous_subtype_val)
    exact cv.dotProduct (hc'.matrix_mulVec cv)
  have hqpos (p : X × EuclideanSpace ℝ n) (h : p ∈ K ×ˢ B) : 0 < Q p := by
    have hn : ‖p.2‖ = 1 := by simpa [B, Metric.mem_sphere] using h.2
    have hv : p.2.ofLp ≠ 0 := by
      intro hv
      have h0 : p.2 = 0 := (EuclideanSpace.equiv n ℝ).injective hv
      simp [h0] at hn
    simpa [Q] using (hp p.1 h.1).dotProduct_mulVec_pos hv
  obtain ⟨ε,hε,hb⟩ := (hk.prod (isCompact_sphere _ _)).exists_forall_le' hq hqpos
  refine ⟨ε,hε,?_⟩
  intro p hp'
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact (hp p hp').isHermitian.sub
      (Matrix.isHermitian_one.smul (show IsSelfAdjoint ε from star_trivial _))
  intro x
  by_cases hx : x = 0
  · simp [hx]
  let v := (EuclideanSpace.equiv n ℝ).symm x
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (fun h => hx (congrArg WithLp.ofLp h))
  have hu : ‖v‖⁻¹ • v ∈ B := by
    simp [B, norm_smul, hv.ne']
  have h := hb (p, ‖v‖⁻¹ • v) ⟨hp', hu⟩
  change ε ≤ (‖v‖⁻¹ • x) ⬝ᵥ A p *ᵥ (‖v‖⁻¹ • x) at h
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← mul_inv, ← sq, inv_mul_eq_div,
    le_div_iff₀ (sq_pos_of_pos hv)] at h
  have hn : x ⬝ᵥ x = ‖v‖ ^ 2 := by
    have he := real_inner_self_eq_norm_sq v
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at he
    exact he
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg, star_trivial, hn]
  exact h

theorem s4 {m d r : ℕ} (hrd : r ≤ d)
    (Θ Θd : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA_Thm2 Θ Θd ρ r lam e)
    (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ) (hH : IsTracelessHermitianBasis H)
    (hp : ∀ Uc : Matrix.unitaryGroup (Fin r) ℂ, ∀ θ ∈ closure Θ,
      (qfim (purCFamily hrd lam e H Uc) (joinParam θ 0)).PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Uc : Matrix.unitaryGroup (Fin r) ℂ, ∀ θ ∈ closure Θ,
      (qfim (purCFamily hrd lam e H Uc) (joinParam θ 0) -
        ε • (1 : Matrix (Fin m ⊕ Fin (r ^ 2 - 1)) (Fin m ⊕ Fin (r ^ 2 - 1)) ℝ)).PosSemidef := by
  have := ZhouCompact.unitaryCompact r
  have hk := hA.isBounded.isCompact_closure.prod
    (isCompact_univ (X := Matrix.unitaryGroup (Fin r) ℂ))
  have hc := ZhouUpper.contQ hrd hA.regular.spectral hA.isOpen_ext hH
  obtain ⟨ε,hε,hb⟩ := lower hk (hc.mono (Set.prod_mono hA.closure_subset
    (Set.Subset.refl _))) (fun p h => hp p.2 p.1 h.1)
  exact ⟨ε,hε,fun U θ hθ => hb (θ,U) ⟨hθ, Set.mem_univ _⟩⟩

end ZhouLower

open PurifMetrology Matrix

theorem solution {m d r : ℕ} (hrd : r ≤ d)
    (Θ Θd : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA_Thm2 Θ Θd ρ r lam e)
    (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ) (hH : IsTracelessHermitianBasis H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Uc : Matrix.unitaryGroup (Fin r) ℂ, ∀ θ ∈ closure Θ,
      (qfim (purCFamily hrd lam e H Uc) (joinParam θ 0) -
        ε • (1 : Matrix (Fin m ⊕ Fin (r ^ 2 - 1)) (Fin m ⊕ Fin (r ^ 2 - 1)) ℝ)).PosSemidef := by
  exact ZhouLower.s4 hrd Θ Θd ρ lam e hA H hH
    (ZhouPos.center hrd Θ Θd ρ lam e hA H hH)
