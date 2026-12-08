-- Prove2me | Definitions.hex_a4.hex_51.Def_GaussConstCopies_Hilbert
-- name    : GaussConstCopies_Hilbert
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:50:32.154477+00:00
-- url     : https://prove2.me/theorems/a451fa7d-df9d-5073-b34d-aef874612c24
-- title:
--   Hilbert spaces $\ell^2(\iota)$, tensor products of vectors and operators, $N$-copy tests and the fidelity $F_G$
-- statement:
--   Every Hilbert space is modelled as $\ell^2(\iota)=\ell^2(\iota;\mathbb C)$ for an index type $\iota$ (an orthonormal basis), so quantifying over all $\iota$ covers every Hilbert space, finite- or infinite-dimensional. The tensor product $\ell^2(\alpha)\otimes\ell^2(\beta)$ is $\ell^2(\alpha\times\beta)$ with $(u\otimes v)(a,b)=u(a)v(b)$; the $n$-fold tensor product of $\ell^2(\kappa)$ is $\ell^2(\kappa^n)$ with $(u_0\otimes\cdots\otimes u_{n-1})(x)=\prod_j u_j(x_j)$, and $\psi^{\otimes n}$ is the tensor power. The swap of two copies is the relabelling $(i,j)\mapsto(j,i)$.
--
--   - $I\otimes|\psi\rangle:x\mapsto x\otimes\psi$ is a bounded operator; its adjoint is the partial inner product $I\otimes\langle\psi|$.
--   - For a set $s$, $\mathrm{projOntoSet}\,s$ is the orthogonal projection onto the closed linear span of $s$; every set to which it is applied below is already a closed subspace, so it is the projection onto $s$.
--   - $C=A\otimes B$ on $\ell^2(\alpha\times\beta)$ means $C(u\otimes v)=Au\otimes Bv$ for all $u,v$, and $E=A^{\otimes n}$ means $E(u_0\otimes\cdots\otimes u_{n-1})=Au_0\otimes\cdots\otimes Au_{n-1}$. Elementary tensors are total, so a bounded operator with this property is unique, and the Hilbert-space tensor product of bounded operators has it.
--   - $\mathrm{gapSet}\,\alpha=[0,\alpha]\cup\{1\}\subseteq\mathbb C$ expresses the spectral condition $\mathrm{spec}\subseteq[0,\alpha]\cup\{1\}$.
--   - The fidelity with a set $G$ of unit vectors is $F_G(\psi)=\sup_{\phi\in G}|\langle\phi|\psi\rangle|$ (Eq. (3.2)); it is used only for nonempty $G$.
--   - An $N$-copy test is an operator $E$ on $\ell^2(\iota)^{\otimes N}$ with $0\le E\le I$; its acceptance probability on $\psi$ is $\langle\psi^{\otimes N},E\psi^{\otimes N}\rangle$ (pp. 1, 12).
--
--   **Formalization Note** A real supremum of an empty set is $0$ in Lean; every fidelity in the mission is taken over a nonempty set of unit vectors, where it is bounded by $\|\psi\|$.
-- source:
--   Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Section 2 (p. 4), Eq. (3.2) (p. 5), tests (pp. 1, 12)

import Mathlib

namespace GaussConstCopies

/-!
# Hilbert spaces `ℓ²(ι)`, tensor products of vectors and operators, tests

Briët, Castro-Silva, Walter, Witteveen, *Testing bosonic and fermionic Gaussian states with a
constant number of copies*, arXiv:2610.06794v2, Section 2 (p. 4), Section 3 (p. 5) and the
notion of a test (pp. 1, 12).

* `Ell2 ι = ℓ²(ι; ℂ)`. Every Hilbert space is `ℓ²(ι)` for an orthonormal basis indexed by `ι`, so
  quantifying over all types `ι` covers every Hilbert space, finite- or infinite-dimensional.
* The tensor product `ℓ²(α) ⊗ ℓ²(β)` is `ℓ²(α × β)`, with `(u ⊗ v)(a, b) = u(a) v(b)`
  (`tensorVec`); the `n`-fold tensor product of `ℓ²(κ)` is `ℓ²(Fin n → κ)`, with
  `(u₀ ⊗ ⋯ ⊗ u_{n-1})(x) = ∏ⱼ uⱼ(xⱼ)` (`piTensor`) and `ψ^{⊗n} = tpow n ψ`.
* `ketRight ψ : x ↦ x ⊗ ψ` is the bounded operator `I ⊗ |ψ⟩`; its adjoint is `I ⊗ ⟨ψ|`.
* `projOntoSet s` is the orthogonal projection onto the closed linear span of `s`
  (for a set `s` that is already a closed subspace, the projection onto `s` itself).
* `IsTensorOp A B C` says that `C = A ⊗ B` on `ℓ²(α × β)`: `C (u ⊗ v) = A u ⊗ B v` for all `u, v`.
  Elementary tensors span a dense subspace, so a bounded `C` with this property is unique; it exists
  for all bounded `A, B` (the Hilbert-space tensor product of operators).
* `IsTensorPowOp A n E` says `E = A^{⊗n}` on `ℓ²(Fin n → κ)`, in the same sense.
* `gapSet α = [0, α] ∪ {1} ⊆ ℂ`, the spectral condition `spec ⊆ [0, α] ∪ {1}`.
* `fid G ψ = sup_{ϕ ∈ G} |⟨ϕ|ψ⟩|`, the fidelity `F_G(ψ)` of Eq. (3.2) (real supremum; it is used
  only for nonempty sets `G` of unit vectors, where the set of values is nonempty and bounded
  by `‖ψ‖`).
* An `N`-copy test on `ℓ²(ι)` is an operator `E` on `ℓ²(Fin N → ι)` with `0 ≤ E ≤ I`
  (`IsTest`); its acceptance probability on `ψ` is `⟨ψ^{⊗N}, E ψ^{⊗N}⟩` (`acc`).
-/

/-- The Hilbert space `ℓ²(ι) = ℓ²(ι; ℂ)`. -/
noncomputable abbrev Ell2 (ι : Type*) := lp (fun _ : ι => ℂ) 2

/-- Membership in `ℓ²` is square-summability. -/
theorem memℓp_two_iff {ι : Type*} (f : ι → ℂ) :
    Memℓp f 2 ↔ Summable (fun i => ‖f i‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp

/-- Relabelling the basis along a bijection `e : α ≃ β`: `(reindexVec e f)(a) = f(e a)`. -/
noncomputable def reindexVec {α β : Type*} (e : α ≃ β) (f : Ell2 β) : Ell2 α :=
  ⟨fun a => f (e a), by
    refine (memℓp_two_iff _).2 ?_
    have h : Summable (fun b => ‖f b‖ ^ 2) := (memℓp_two_iff _).1 f.2
    exact (e.summable_iff (f := fun b => ‖f b‖ ^ 2)).2 h⟩

/-- The elementary tensor `u ⊗ v ∈ ℓ²(α × β)`: `(u ⊗ v)(a, b) = u(a) v(b)`. -/
noncomputable def tensorVec {α β : Type*} (u : Ell2 α) (v : Ell2 β) : Ell2 (α × β) :=
  ⟨fun p => u p.1 * v p.2, by
    refine (memℓp_two_iff _).2 ?_
    have hu := (memℓp_two_iff _).1 u.2
    have hv := (memℓp_two_iff _).1 v.2
    simpa [norm_mul, mul_pow] using
      hu.mul_of_nonneg hv (fun _ => by positivity) (fun _ => by positivity)⟩

/-- The swap of the two tensor factors of `ℓ²(ι × ι)`: `(swapVec Φ)(i, j) = Φ(j, i)`. -/
noncomputable def swapVec {ι : Type*} (Φ : Ell2 (ι × ι)) : Ell2 (ι × ι) :=
  reindexVec (Equiv.prodComm ι ι) Φ

/-- Helper: the coefficients of `u₀ ⊗ ⋯ ⊗ u_{n-1}` are square-summable. -/
theorem summable_prod_sq_family {κ : Type*} :
    ∀ (n : ℕ) (u : Fin n → Ell2 κ), Summable (fun x : Fin n → κ => ∏ j, ‖u j (x j)‖ ^ 2)
  | 0, _ => by
    simpa using (summable_of_hasFiniteSupport (Set.toFinite _) :
      Summable (fun _ : Fin 0 → κ => (1 : ℝ)))
  | k + 1, u => by
    have h1 := (memℓp_two_iff _).1 (u 0).2
    have h2 := summable_prod_sq_family k (fun j => u j.succ)
    have h3 := h1.mul_of_nonneg h2 (fun _ => by positivity)
      (fun _ => Finset.prod_nonneg (fun _ _ => by positivity))
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => κ)).summable_iff]
    convert h3 using 1
    ext p
    simp [Fin.prod_univ_succ, Fin.consEquiv]

/-- The elementary tensor `u₀ ⊗ ⋯ ⊗ u_{n-1} ∈ ℓ²(Fin n → κ)`, `x ↦ ∏ⱼ uⱼ(xⱼ)`. -/
noncomputable def piTensor {κ : Type*} {n : ℕ} (u : Fin n → Ell2 κ) : Ell2 (Fin n → κ) :=
  ⟨fun x => ∏ j, u j (x j), by
    refine (memℓp_two_iff _).2 ?_
    simpa [norm_prod, Finset.prod_pow] using summable_prod_sq_family n u⟩

/-- The tensor power `ψ^{⊗n} ∈ ℓ²(Fin n → κ)`, `x ↦ ψ(x₀) ⋯ ψ(x_{n-1})`. -/
noncomputable def tpow {κ : Type*} (n : ℕ) (ψ : Ell2 κ) : Ell2 (Fin n → κ) :=
  piTensor (fun _ => ψ)

/-- `‖f‖² = ∑ᵢ |f(i)|²` in `ℓ²`. -/
theorem norm_sq_eq_tsum {ι : Type*} (f : Ell2 ι) : ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ENNReal)) (by norm_num) f
  have h2 : ((2 : ENNReal).toReal) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2] at h
  simpa [Real.rpow_natCast] using h

/-- `‖u ⊗ v‖ = ‖u‖ ‖v‖`. -/
theorem norm_tensorVec {α β : Type*} (u : Ell2 α) (v : Ell2 β) :
    ‖tensorVec u v‖ = ‖u‖ * ‖v‖ := by
  have hu := (memℓp_two_iff _).1 u.2
  have hv := (memℓp_two_iff _).1 v.2
  have key : ‖tensorVec u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [norm_sq_eq_tsum, mul_pow, norm_sq_eq_tsum u, norm_sq_eq_tsum v,
      tsum_mul_tsum_of_summable_norm (by simpa using hu) (by simpa using hv)]
    refine tsum_congr (fun p => ?_)
    show ‖u p.1 * v p.2‖ ^ 2 = _
    rw [norm_mul, mul_pow]
  have h1 : 0 ≤ ‖tensorVec u v‖ := norm_nonneg _
  have h2 : 0 ≤ ‖u‖ * ‖v‖ := by positivity
  nlinarith [sq_nonneg (‖tensorVec u v‖ - ‖u‖ * ‖v‖), sq_nonneg (‖tensorVec u v‖ + ‖u‖ * ‖v‖)]

/-- The bounded operator `I ⊗ |ψ⟩ : ℓ²(α) → ℓ²(α × β)`, `x ↦ x ⊗ ψ`. Its adjoint
`(ketRight ψ)†` is the partial inner product `I ⊗ ⟨ψ|`. -/
noncomputable def ketRight {α β : Type*} (ψ : Ell2 β) : Ell2 α →L[ℂ] Ell2 (α × β) :=
  LinearMap.mkContinuous
    { toFun := fun x => tensorVec x ψ
      map_add' := fun x y => by
        ext p
        simp [tensorVec, add_mul]
        rfl
      map_smul' := fun c x => by
        ext p
        simp [tensorVec, mul_assoc] }
    ‖ψ‖ (fun x => by
      show ‖tensorVec x ψ‖ ≤ ‖ψ‖ * ‖x‖
      rw [norm_tensorVec, mul_comm])

/-- The orthogonal projection onto a closed subspace `K` of a Hilbert space. -/
noncomputable def projOnto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (K : ClosedSubmodule ℂ E) : E →L[ℂ] E :=
  (K : Submodule ℂ E).starProjection

/-- The orthogonal projection onto the closed linear span of a set `s`. When `s` is already a
closed linear subspace (as for every use in this mission), this is the projection onto `s`. -/
noncomputable def projOntoSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (s : Set E) : E →L[ℂ] E :=
  projOnto (Submodule.span ℂ s).closure

/-- `C = A ⊗ B` on `ℓ²(α × β)`: `C (u ⊗ v) = (A u) ⊗ (B v)` for all `u, v`. -/
def IsTensorOp {α β : Type*} (A : Ell2 α →L[ℂ] Ell2 α) (B : Ell2 β →L[ℂ] Ell2 β)
    (C : Ell2 (α × β) →L[ℂ] Ell2 (α × β)) : Prop :=
  ∀ (u : Ell2 α) (v : Ell2 β), C (tensorVec u v) = tensorVec (A u) (B v)

/-- `E = A^{⊗n}` on `ℓ²(Fin n → κ)`: `E (u₀ ⊗ ⋯ ⊗ u_{n-1}) = A u₀ ⊗ ⋯ ⊗ A u_{n-1}`. This is
the test that applies the two-outcome measurement `{A, I − A}` to each of `n` blocks and accepts
iff every block accepts. -/
def IsTensorPowOp {κ : Type*} (A : Ell2 κ →L[ℂ] Ell2 κ) (n : ℕ)
    (E : Ell2 (Fin n → κ) →L[ℂ] Ell2 (Fin n → κ)) : Prop :=
  ∀ u : Fin n → Ell2 κ, E (piTensor u) = piTensor (fun j => A (u j))

/-- `[0, α] ∪ {1} ⊆ ℂ` (real points of `[0, α]` and the point `1`). -/
def gapSet (α : ℝ) : Set ℂ := ((fun r : ℝ => (r : ℂ)) '' Set.Icc 0 α) ∪ {1}

/-- The fidelity `F_G(ψ) = sup_{ϕ ∈ G} |⟨ϕ|ψ⟩|` with a set `G` of unit vectors (Eq. (3.2)). -/
noncomputable def fid {ι : Type*} (G : Set (Ell2 ι)) (ψ : Ell2 ι) : ℝ :=
  sSup ((fun ϕ => ‖inner ℂ ϕ ψ‖) '' G)

/-- An `N`-copy test on `ℓ²(ι)`: an operator `E` on `ℓ²(ι)^{⊗N}` with `0 ≤ E ≤ I`. -/
def IsTest {κ : Type*} (E : Ell2 κ →L[ℂ] Ell2 κ) : Prop :=
  E.IsPositive ∧ (1 - E).IsPositive

/-- The acceptance probability `⟨Ψ, E Ψ⟩` of a test `E` on the input vector `Ψ`
(for an `N`-copy test, `Ψ = ψ^{⊗N}`). -/
noncomputable def acc {κ : Type*} (E : Ell2 κ →L[ℂ] Ell2 κ) (Ψ : Ell2 κ) : ℝ :=
  (inner ℂ Ψ (E Ψ)).re

end GaussConstCopies


