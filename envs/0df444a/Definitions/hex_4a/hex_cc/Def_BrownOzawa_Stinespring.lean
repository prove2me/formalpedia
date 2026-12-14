-- Prove2me | Definitions.hex_4a.hex_cc.Def_BrownOzawa_Stinespring
-- name    : BrownOzawa_Stinespring
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T21:56:11.619381+00:00
-- url     : https://prove2.me/theorems/4accec62-4095-5387-9f92-cec7c70a8eae
-- title:
--   Stinespring dilation of a completely positive map $\varphi\colon A\to\mathbb B(H)$
-- statement:
--   Let $A$ be a unital C$^*$-algebra, $H$ a complex Hilbert space and $\varphi\colon A\to\mathbb B(H)$ a completely positive map. This bundle carries out the construction in the proof of Stinespring's theorem (Brown–Ozawa, Theorem 1.5.3).
--
--   1. `kernel φ` is the kernel $K\big((a,\xi),(b,\eta)\big)=\langle \xi,\varphi(a^*b)\eta\rangle$ on $A\times H$.
--   2. `PreStinespring φ` is the free vector space on $A\times H$ (the algebraic tensor product $A\odot H$ before identifications), with the semi-inner product
--   $$\Big\langle \sum_i c_i\,(a_i,\xi_i),\ \sum_j d_j\,(b_j,\eta_j)\Big\rangle=\sum_{i,j}\overline{c_i}\,d_j\,\langle \xi_i,\varphi(a_i^*b_j)\eta_j\rangle,$$
--   which is positive semidefinite because $\varphi$ is completely positive.
--   3. `Stinespring φ` is the Hilbert space $\widehat H$ obtained by separating and completing.
--   4. `stinespringRep φ` is the unital $*$-representation $\pi\colon A\to\mathbb B(\widehat H)$ with $\pi(a)\,(b,\xi)^\wedge=(ab,\xi)^\wedge$.
--   5. `stinespringV φ` is the operator $V\colon H\to\widehat H$, $V\xi=(1_A,\xi)^\wedge$.
--   6. `toContinuousLinearMap φ` is $\varphi$ regarded as a bounded linear map $A\to\mathbb B(H)$.
--
--   Along the way the bundle proves $\varphi(a)=V^*\pi(a)V$ for all $a\in A$, $\|V\|^2=\|\varphi(1)\|$ and $\|\varphi(a)\|\le\|\varphi(1)\|\,\|a\|$, since these are needed to define $\pi$ and the bounded map.
--
--   These objects are the dilation that the theorems on Stinespring's theorem, the Schwarz inequality and multiplicative domains refer to.
--
--   **Formalization Note** Completely positive maps are Mathlib's `CompletelyPositiveMap` (`A →CP B`): $\varphi$ is linear and, for every $n$, the inflation $\varphi_n=\mathrm{id}_{M_n}\otimes\varphi$ sends positive elements of $M_n(A)$ (as `CStarMatrix`) to positive elements of $M_n(B)$. The order on $A$ is any `StarOrderedRing` order, which on a C$^*$-algebra is the usual one.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Theorem 1.5.3 and its proof, p. 10. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Mathlib

/-!
# Stinespring's dilation theorem (Brown–Ozawa, Theorem 1.5.3)

Let `A` be a unital C⋆-algebra, `H` a Hilbert space and `φ : A → 𝔹(H)` a completely positive map.
Then there are a Hilbert space `K`, a unital ⋆-representation `π : A → 𝔹(K)` and a bounded operator
`V : H → K` with `φ a = V† π(a) V` for every `a`. Moreover `‖V‖² = ‖φ 1‖`, and so
`‖φ a‖ ≤ ‖φ 1‖ ‖a‖`.

## Construction

The space `K` is built as in the GNS construction. Start from the free vector space
`PreStinespring φ := (A × H) →₀ ℂ` (in the book: the algebraic tensor product `A ⊙ H`) with the
semi-inner product determined by

  `⟪(a, ξ), (b, η)⟫ = ⟪ξ, φ (a⋆ b) η⟫`.

Complete positivity is exactly what makes this positive semidefinite. Its Hilbert space completion
(`UniformSpace.Completion` identifies null vectors) is `K`. The representation is left
multiplication `π(a) (b, η) = (a b, η)`, and `V ξ = (1, ξ)`.

Using the free vector space rather than `A ⊗ H` means the tensor relations only hold up to null
vectors, so additivity in `a` and `ξ` is proved after passing to the completion.
-/

open scoped ComplexOrder InnerProductSpace CStarAlgebra
open Complex ContinuousLinearMap UniformSpace Completion

noncomputable section

namespace BrownOzawa

universe u v

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Complete positivity gives a positive kernel -/

/-- If `N` is a positive operator matrix, then `∑ᵢⱼ ⟪ξᵢ, Nᵢⱼ ξⱼ⟫ ≥ 0`. -/
lemma sum_inner_nonneg_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : CStarMatrix ι ι (H →L[ℂ] H)) (hN : 0 ≤ N) (ξ : ι → H) :
    0 ≤ ∑ i, ∑ j, ⟪ξ i, N i j (ξ j)⟫_ℂ := by
  rw [StarOrderedRing.nonneg_iff] at hN
  induction hN using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨S, rfl⟩ := hx
    have h1 : ∀ i j, ⟪ξ i, (star S * S) i j (ξ j)⟫_ℂ = ∑ k, ⟪S k i (ξ i), S k j (ξ j)⟫_ℂ := by
      intro i j
      rw [CStarMatrix.mul_apply, sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [CStarMatrix.star_apply]
      change ⟪ξ i, star (S k i) (S k j (ξ j))⟫_ℂ = _
      rw [star_eq_adjoint, adjoint_inner_right]
    have key : ∑ i, ∑ j, ⟪ξ i, (star S * S) i j (ξ j)⟫_ℂ =
        ∑ k, ⟪∑ i, S k i (ξ i), ∑ j, S k j (ξ j)⟫_ℂ := by
      simp_rw [h1, sum_inner, inner_sum]
      exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
    rw [key]
    refine Finset.sum_nonneg fun k _ => ?_
    exact RCLike.nonneg_iff.mpr ⟨inner_self_nonneg, inner_self_im _⟩
  | zero =>
    change 0 ≤ ∑ i, ∑ j, ⟪ξ i, (0 : H →L[ℂ] H) (ξ j)⟫_ℂ
    simp
  | add x y _ _ hx hy =>
    have : ∑ i, ∑ j, ⟪ξ i, (x + y) i j (ξ j)⟫_ℂ =
        ∑ i, ∑ j, ⟪ξ i, x i j (ξ j)⟫_ℂ + ∑ i, ∑ j, ⟪ξ i, y i j (ξ j)⟫_ℂ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← inner_add_right]
      rfl
    rw [this]
    exact add_nonneg hx hy

variable (φ : A →CP (H →L[ℂ] H))

/-- Complete positivity, in the form used for Stinespring: `∑ᵢⱼ ⟪ξᵢ, φ(bᵢ⋆ bⱼ) ξⱼ⟫ ≥ 0`. -/
lemma sum_inner_map_star_mul_nonneg {ι : Type*} [Fintype ι] (b : ι → A) (ξ : ι → H) :
    0 ≤ ∑ i, ∑ j, ⟪ξ i, φ (star (b i) * b j) (ξ j)⟫_ℂ := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp
  let R : CStarMatrix ι ι A := fun k j => if k = i₀ then b j else 0
  let M : CStarMatrix ι ι A := fun i j => star (b i) * b j
  have hM : M = star R * R := by
    ext i j
    rw [CStarMatrix.mul_apply]
    simp only [CStarMatrix.star_apply]
    simp [M, R]
  have hM0 : 0 ≤ M := hM ▸ star_mul_self_nonneg R
  exact sum_inner_nonneg_of_nonneg _ (φ.map_cstarMatrix_nonneg M hM0) ξ

/-! ### The pre-Hilbert space -/

/-- The kernel `((a, ξ), (b, η)) ↦ ⟪ξ, φ (a⋆ b) η⟫`. -/
def kernel (p q : A × H) : ℂ := ⟪p.2, φ (star p.1 * q.1) q.2⟫_ℂ

set_option linter.unusedVariables false in
/-- The Stinespring pre-Hilbert space: the free vector space on `A × H`, with the semi-inner
product coming from `kernel φ`. -/
@[nolint unusedArguments]
def PreStinespring (φ : A →CP (H →L[ℂ] H)) := (A × H) →₀ ℂ

instance : AddCommGroup (PreStinespring φ) := inferInstanceAs (AddCommGroup ((A × H) →₀ ℂ))
instance : Module ℂ (PreStinespring φ) := inferInstanceAs (Module ℂ ((A × H) →₀ ℂ))

namespace PreStinespring

/-- The generator `c • (a, ξ)`. -/
def single (p : A × H) (c : ℂ) : PreStinespring φ := Finsupp.single p c

/-- The raw semi-inner product, as a double sum. -/
def innerAux (x y : (A × H) →₀ ℂ) : ℂ :=
  Finsupp.sum (M := ℂ) x fun p c => Finsupp.sum (M := ℂ) y fun q d =>
    starRingEnd ℂ c * d * kernel φ p q

variable {φ}

lemma innerAux_add_left (x y z : (A × H) →₀ ℂ) :
    innerAux φ (x + y) z = innerAux φ x z + innerAux φ y z := by
  unfold innerAux
  refine Finsupp.sum_add_index' (fun _ => by simp [Finsupp.sum]) fun p c₁ c₂ => ?_
  simp only [map_add, add_mul]
  exact Finsupp.sum_add

lemma innerAux_add_right (x y z : (A × H) →₀ ℂ) :
    innerAux φ x (y + z) = innerAux φ x y + innerAux φ x z := by
  unfold innerAux
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun p _ => ?_
  exact Finsupp.sum_add_index' (fun _ => by simp) fun q d₁ d₂ => by ring

lemma innerAux_smul_left (r : ℂ) (x y : (A × H) →₀ ℂ) :
    innerAux φ (r • x) y = starRingEnd ℂ r * innerAux φ x y := by
  unfold innerAux
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun p _ => ?_
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun q _ => ?_
  simp only [smul_eq_mul, map_mul]
  ring



@[simp]
lemma innerAux_single_single (p q : A × H) (c d : ℂ) :
    innerAux φ (single φ p c) (single φ q d) = starRingEnd ℂ c * d * kernel φ p q := by
  by_cases hc : c = 0
  · subst hc
    simp [innerAux, single]
  by_cases hd : d = 0
  · subst hd
    simp [innerAux, single]
  simp [innerAux, single, Finsupp.sum_single_index]

lemma kernel_conj (p q : A × H) : starRingEnd ℂ (kernel φ q p) = kernel φ p q := by
  simp only [kernel]
  rw [inner_conj_symm, ← adjoint_inner_right, ← star_eq_adjoint, ← map_star, star_mul, star_star]

lemma innerAux_conj (x y : (A × H) →₀ ℂ) :
    starRingEnd ℂ (innerAux φ y x) = innerAux φ x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp [innerAux, Finsupp.sum]
  | add x₁ x₂ h₁ h₂ =>
    rw [innerAux_add_right, innerAux_add_left, map_add, h₁, h₂]
  | single p c =>
    induction y using Finsupp.induction_linear with
    | zero => simp [innerAux, Finsupp.sum]
    | add y₁ y₂ h₁ h₂ =>
      rw [innerAux_add_right, innerAux_add_left, map_add, h₁, h₂]
    | single q d =>
      change starRingEnd ℂ (innerAux φ (single φ q d) (single φ p c)) =
        innerAux φ (single φ p c) (single φ q d)
      simp only [innerAux_single_single, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
        kernel_conj]
      ring

lemma innerAux_self_nonneg (x : (A × H) →₀ ℂ) : 0 ≤ innerAux φ x x := by
  classical
  have h : innerAux φ x x = ∑ p : x.support, ∑ q : x.support,
      ⟪x p • (p : A × H).2, φ (star (p : A × H).1 * (q : A × H).1) (x q • (q : A × H).2)⟫_ℂ := by
    simp only [innerAux, Finsupp.sum, kernel, inner_smul_left, inner_smul_right, map_smul]
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [h]
  exact sum_inner_map_star_mul_nonneg φ (fun p : x.support => (p : A × H).1)
    (fun p : x.support => x p • (p : A × H).2)

variable (φ) in
/-- The semi-inner product on `PreStinespring φ`. -/
abbrev core : PreInnerProductSpace.Core ℂ (PreStinespring φ) where
  inner x y := innerAux φ x y
  conj_inner_symm x y := innerAux_conj x y
  re_inner_nonneg x := (RCLike.nonneg_iff.mp (innerAux_self_nonneg x)).1
  add_left := innerAux_add_left
  smul_left x y r := innerAux_smul_left r x y

instance : SeminormedAddCommGroup (PreStinespring φ) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := core φ)
instance : InnerProductSpace ℂ (PreStinespring φ) := InnerProductSpace.ofCore (core φ)

lemma inner_def (x y : PreStinespring φ) : ⟪x, y⟫_ℂ = innerAux φ x y := rfl

end PreStinespring

/-! ### The Hilbert space and the operators -/

/-- The Stinespring Hilbert space. -/
abbrev Stinespring := UniformSpace.Completion (PreStinespring φ)

namespace PreStinespring

variable {φ}

/-- A vector of the pre-Hilbert space whose inner products with everything vanish becomes zero in
the completion. -/
lemma coe_eq_zero_of_inner {u : PreStinespring φ} (h : ∀ y, ⟪u, y⟫_ℂ = 0) :
    (u : Stinespring φ) = 0 := by
  have h0 : ‖u‖ ^ 2 = 0 := by
    rw [@norm_sq_eq_re_inner ℂ, h u]
    simp
  rw [← norm_eq_zero, Completion.norm_coe]
  exact (pow_eq_zero_iff two_ne_zero).mp h0

lemma coe_eq_coe_of_inner {u w : PreStinespring φ} (h : ∀ y, ⟪u, y⟫_ℂ = ⟪w, y⟫_ℂ) :
    (u : Stinespring φ) = w := by
  rw [← sub_eq_zero, ← Completion.coe_sub]
  exact coe_eq_zero_of_inner fun y => by rw [inner_sub_left, h, sub_self]

lemma kernel_add_left (a : A) (ξ η : H) (q : A × H) :
    kernel φ (a, ξ + η) q = kernel φ (a, ξ) q + kernel φ (a, η) q := by
  simp [kernel, inner_add_left]

lemma kernel_smul_left (a : A) (c : ℂ) (ξ : H) (q : A × H) :
    kernel φ (a, c • ξ) q = starRingEnd ℂ c * kernel φ (a, ξ) q := by
  simp [kernel, inner_smul_left, mul_comm]

/-- `⟪(a, ξ), y⟫` as a sum over `y`. -/
lemma inner_single_left (p : A × H) (y : PreStinespring φ) :
    ⟪single φ p 1, y⟫_ℂ = Finsupp.sum (M := ℂ) y fun q d => d * kernel φ p q := by
  rw [inner_def]
  unfold innerAux single
  rw [Finsupp.sum_single_index (by simp [Finsupp.sum])]
  simp

/-! #### The map `V` -/

/-- `V₀ ξ = (1, ξ)`, as a linear map into the completion. -/
def V₀ : H →ₗ[ℂ] Stinespring φ where
  toFun ξ := (single φ (1, ξ) 1 : PreStinespring φ)
  map_add' ξ η := by
    rw [← Completion.coe_add]
    refine coe_eq_coe_of_inner fun y => ?_
    rw [inner_add_left, inner_single_left, inner_single_left, inner_single_left]
    simp only [kernel_add_left, mul_add]
    exact Finsupp.sum_add
  map_smul' c ξ := by
    simp only [RingHom.id_apply]
    rw [← Completion.coe_smul]
    refine coe_eq_coe_of_inner fun y => ?_
    rw [inner_smul_left, inner_single_left, inner_single_left]
    simp only [kernel_smul_left, mul_left_comm _ (starRingEnd ℂ c)]
    exact (Finsupp.mul_sum _ _).symm

lemma norm_V₀_sq (ξ : H) : ‖V₀ (φ := φ) ξ‖ ^ 2 = (⟪ξ, φ 1 ξ⟫_ℂ).re := by
  change ‖((single φ (1, ξ) 1 : PreStinespring φ) : Stinespring φ)‖ ^ 2 = _
  rw [Completion.norm_coe, @norm_sq_eq_re_inner ℂ, inner_def, innerAux_single_single]
  simp [kernel]

lemma norm_V₀_le (ξ : H) : ‖V₀ (φ := φ) ξ‖ ≤ √‖φ 1‖ * ‖ξ‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (V₀ ξ)), norm_V₀_sq, ← Real.sqrt_sq (norm_nonneg ξ),
    ← Real.sqrt_mul (norm_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc (⟪ξ, φ 1 ξ⟫_ℂ).re ≤ ‖⟪ξ, φ 1 ξ⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖ξ‖ * ‖φ 1 ξ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ξ‖ * (‖φ 1‖ * ‖ξ‖) := by gcongr; exact le_opNorm _ _
    _ = ‖φ 1‖ * ‖ξ‖ ^ 2 := by ring

/-! #### Left multiplication -/

/-- Left multiplication by `a` on generators: `(b, η) ↦ (a b, η)`. -/
def lmul (a : A) : PreStinespring φ →ₗ[ℂ] PreStinespring φ :=
  Finsupp.lmapDomain ℂ ℂ fun q : A × H => (a * q.1, q.2)

@[simp]
lemma lmul_single (a : A) (q : A × H) (d : ℂ) :
    lmul a (single φ q d) = single φ (a * q.1, q.2) d := by
  exact Finsupp.mapDomain_single

/-- Induction on the generators of `PreStinespring φ`. -/
lemma induction {P : PreStinespring φ → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hs : ∀ p c, P (single φ p c)) (x : PreStinespring φ) :
    P x :=
  Finsupp.induction_linear (motive := P) x h0 hadd hs



/-- Induction principle on both arguments of an identity that is additive in each. -/
lemma induction₂ {P : PreStinespring φ → PreStinespring φ → Prop}
    (h0l : ∀ y, P 0 y) (h0r : ∀ x, P x 0)
    (haddl : ∀ x₁ x₂ y, P x₁ y → P x₂ y → P (x₁ + x₂) y)
    (haddr : ∀ x y₁ y₂, P x y₁ → P x y₂ → P x (y₁ + y₂))
    (hs : ∀ p c q d, P (single φ p c) (single φ q d)) (x y : PreStinespring φ) : P x y := by
  induction x using induction with
  | h0 => exact h0l y
  | hadd x₁ x₂ h₁ h₂ => exact haddl _ _ _ h₁ h₂
  | hs p c =>
    induction y using induction with
    | h0 => exact h0r _
    | hadd y₁ y₂ h₁ h₂ => exact haddr _ _ _ h₁ h₂
    | hs q d => exact hs p c q d

lemma inner_lmul_left (a : A) (x y : PreStinespring φ) :
    ⟪lmul a x, y⟫_ℂ = ⟪x, lmul (star a) y⟫_ℂ := by
  refine induction₂ (P := fun x y => ⟪lmul a x, y⟫_ℂ = ⟪x, lmul (star a) y⟫_ℂ)
    (fun y => by simp) (fun x => by simp) (fun x₁ x₂ y h₁ h₂ => ?_) (fun x y₁ y₂ h₁ h₂ => ?_)
    (fun p c q d => ?_) x y
  · rw [map_add, inner_add_left, inner_add_left, h₁, h₂]
  · rw [map_add, inner_add_right, inner_add_right, h₁, h₂]
  · simp only [lmul_single, inner_def, innerAux_single_single, kernel, star_mul,
      mul_assoc]

/-- The inner product `⟪x, π(a) y⟫` is additive in `a`. -/
lemma inner_lmul_add (a b : A) (x y : PreStinespring φ) :
    ⟪x, lmul (a + b) y⟫_ℂ = ⟪x, lmul a y⟫_ℂ + ⟪x, lmul b y⟫_ℂ := by
  refine induction₂ (P := fun x y => ⟪x, lmul (a + b) y⟫_ℂ = ⟪x, lmul a y⟫_ℂ + ⟪x, lmul b y⟫_ℂ)
    (fun y => by simp) (fun x => by simp) (fun x₁ x₂ y h₁ h₂ => ?_) (fun x y₁ y₂ h₁ h₂ => ?_)
    (fun p c q d => ?_) x y
  · rw [inner_add_left, inner_add_left, inner_add_left, h₁, h₂]; ring
  · rw [map_add, map_add, map_add, inner_add_right, inner_add_right, inner_add_right, h₁, h₂]
    ring
  · simp only [lmul_single, inner_def, innerAux_single_single, kernel, add_mul, mul_add, map_add]
    simp [inner_add_right, mul_add]

lemma inner_lmul_smul (r : ℂ) (a : A) (x y : PreStinespring φ) :
    ⟪x, lmul (r • a) y⟫_ℂ = r * ⟪x, lmul a y⟫_ℂ := by
  refine induction₂ (P := fun x y => ⟪x, lmul (r • a) y⟫_ℂ = r * ⟪x, lmul a y⟫_ℂ)
    (fun y => by simp) (fun x => by simp) (fun x₁ x₂ y h₁ h₂ => ?_) (fun x y₁ y₂ h₁ h₂ => ?_)
    (fun p c q d => ?_) x y
  · rw [inner_add_left, inner_add_left, h₁, h₂]; ring
  · rw [map_add, map_add, inner_add_right, inner_add_right, h₁, h₂]; ring
  · simp only [lmul_single, inner_def, innerAux_single_single, kernel, smul_mul_assoc,
      mul_smul_comm, map_smul]
    simp [inner_smul_right]
    ring

lemma lmul_mul (a b : A) (x : PreStinespring φ) : lmul (a * b) x = lmul a (lmul b x) := by
  induction x using induction with
  | h0 => simp
  | hadd x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | hs q d => simp [mul_assoc]

lemma lmul_one (x : PreStinespring φ) : lmul (1 : A) x = x := by
  induction x using induction with
  | h0 => simp
  | hadd x₁ x₂ h₁ h₂ => rw [map_add, h₁, h₂]
  | hs q d => simp

lemma inner_lmul_lmul (a : A) (x : PreStinespring φ) :
    ⟪lmul a x, lmul a x⟫_ℂ = ⟪x, lmul (star a * a) x⟫_ℂ := by
  rw [inner_lmul_left, lmul_mul]

/-- `‖π(a) x‖ ≤ ‖a‖ ‖x‖`. -/
lemma norm_lmul_le (a : A) (x : PreStinespring φ) : ‖lmul a x‖ ≤ ‖a‖ * ‖x‖ := by
  obtain ⟨c, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (sub_nonneg.mpr (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := a)))
  have hd : algebraMap ℝ A (‖a‖ ^ 2) - star a * a =
      ((‖a‖ ^ 2 : ℝ) : ℂ) • (1 : A) + (-1 : ℂ) • (star a * a) := by
    rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul, neg_one_smul, sub_eq_add_neg]
  have h1 : ⟪lmul c x, lmul c x⟫_ℂ =
      ((‖a‖ ^ 2 : ℝ) : ℂ) * ⟪x, x⟫_ℂ - ⟪lmul a x, lmul a x⟫_ℂ := by
    rw [inner_lmul_lmul, inner_lmul_lmul, ← hc, hd, inner_lmul_add, inner_lmul_smul,
      inner_lmul_smul, lmul_one]
    ring
  have h2 : ‖lmul a x‖ ^ 2 ≤ (‖a‖ * ‖x‖) ^ 2 := by
    have e := congrArg Complex.re h1
    have hc0 := inner_self_nonneg (𝕜 := ℂ) (x := lmul c x)
    rw [mul_pow, norm_sq_eq_re_inner (𝕜 := ℂ) (lmul a x), norm_sq_eq_re_inner (𝕜 := ℂ) x]
    simp only [RCLike.re_to_complex, Complex.sub_re, Complex.re_ofReal_mul] at e hc0 ⊢
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

lemma coe_lmul_smul (r : ℂ) (a : A) (x : PreStinespring φ) :
    ((lmul (r • a) x : PreStinespring φ) : Stinespring φ) = r • ((lmul a x : PreStinespring φ) : Stinespring φ) := by
  rw [← Completion.coe_smul]
  refine coe_eq_coe_of_inner fun y => ?_
  rw [inner_lmul_left, inner_smul_left, inner_lmul_left, star_smul, inner_lmul_smul]
  rfl

/-- Left multiplication as a bounded operator on the pre-Hilbert space. -/
def lmulL (a : A) : PreStinespring φ →L[ℂ] PreStinespring φ :=
  (lmul a).mkContinuous ‖a‖ (norm_lmul_le a)

@[simp] lemma lmulL_apply (a : A) (x : PreStinespring φ) : lmulL a x = lmul a x := rfl

end PreStinespring

open PreStinespring

/-- The Stinespring representation `π : A → 𝔹(K)`. -/
def stinespringRep : A →⋆ₐ[ℂ] (Stinespring φ →L[ℂ] Stinespring φ) where
  toFun a := (lmulL (φ := φ) a).completion
  map_one' := by
    ext x
    induction x using induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x => simp [lmul_one]
  map_mul' a b := by
    ext x
    induction x using induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x => simp [lmul_mul]
  map_zero' := by
    ext x
    induction x using induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x =>
      simp only [completion_apply_coe, lmulL_apply, zero_apply]
      rw [show (0 : A) = (0 : ℂ) • (0 : A) by simp, coe_lmul_smul, zero_smul]
  map_add' a b := by
    ext x
    induction x using induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x =>
      simp only [completion_apply_coe, lmulL_apply, add_apply, ← Completion.coe_add]
      refine coe_eq_coe_of_inner fun y => ?_
      rw [inner_add_left, inner_lmul_left, inner_lmul_left, inner_lmul_left, star_add,
        inner_lmul_add]
  commutes' r := by
    ext x
    induction x using induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x =>
      rw [Algebra.algebraMap_eq_smul_one, completion_apply_coe, lmulL_apply, coe_lmul_smul,
        lmul_one, Algebra.algebraMap_eq_smul_one (A := Stinespring φ →L[ℂ] Stinespring φ)]
      rfl
  map_star' a := by
    refine (eq_adjoint_iff (lmulL (φ := φ) (star a)).completion
      (lmulL (φ := φ) a).completion).mpr ?_
    intro x y
    induction x, y using induction_on₂ with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x y => simp [inner_lmul_left]

/-- The operator `V : H → K`, `V ξ = (1 ⊗ ξ)^`. -/
def stinespringV : H →L[ℂ] Stinespring φ :=
  (V₀ (φ := φ)).mkContinuous (√‖φ 1‖) norm_V₀_le

lemma stinespringV_apply (ξ : H) :
    stinespringV φ ξ = ((single φ (1, ξ) 1 : PreStinespring φ) : Stinespring φ) := rfl

lemma stinespringRep_apply_coe (a : A) (x : PreStinespring φ) :
    stinespringRep φ a (x : Stinespring φ) = ((lmul a x : PreStinespring φ) : Stinespring φ) := by
  change (lmulL (φ := φ) a).completion x = _
  rw [completion_apply_coe, lmulL_apply]

/-- **Stinespring's dilation**: `φ(a) = V⋆ π(a) V`. -/
theorem map_eq_adjoint_comp (a : A) :
    φ a = adjoint (stinespringV φ) ∘L stinespringRep φ a ∘L stinespringV φ := by
  ext ξ
  refine ext_inner_left ℂ fun η => ?_
  rw [comp_apply, comp_apply, adjoint_inner_right, stinespringV_apply, stinespringV_apply,
    stinespringRep_apply_coe, Completion.inner_coe, lmul_single, inner_def,
    innerAux_single_single]
  simp [kernel]

/-- `‖V‖² = ‖φ(1)‖`. -/
theorem norm_stinespringV_sq : ‖stinespringV φ‖ ^ 2 = ‖φ 1‖ := by
  rw [map_eq_adjoint_comp φ 1, map_one, one_def, id_comp, norm_adjoint_comp_self, sq]

/-- `‖φ(a)‖ ≤ ‖φ(1)‖ ‖a‖`, i.e. `‖φ‖ = ‖φ(1)‖`. -/
theorem norm_map_le (a : A) : ‖φ a‖ ≤ ‖φ 1‖ * ‖a‖ := by
  rw [map_eq_adjoint_comp φ a, ← norm_stinespringV_sq φ]
  calc ‖adjoint (stinespringV φ) ∘L stinespringRep φ a ∘L stinespringV φ‖
      ≤ ‖adjoint (stinespringV φ)‖ * (‖stinespringRep φ a‖ * ‖stinespringV φ‖) :=
        (opNorm_comp_le _ _).trans (by gcongr; exact opNorm_comp_le _ _)
    _ ≤ ‖stinespringV φ‖ * (‖a‖ * ‖stinespringV φ‖) := by
        rw [LinearIsometryEquiv.norm_map]
        gcongr
        exact NonUnitalStarAlgHom.norm_apply_le (stinespringRep φ) a
    _ = ‖stinespringV φ‖ ^ 2 * ‖a‖ := by ring





/-- A completely positive map is bounded, as a continuous linear map of norm `‖φ(1)‖`. -/
def toContinuousLinearMap : A →L[ℂ] (H →L[ℂ] H) :=
  (φ.toLinearMap).mkContinuous ‖φ 1‖ (norm_map_le φ)



end BrownOzawa


