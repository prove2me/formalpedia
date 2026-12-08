-- Prove2me | Definitions.hex_7c.hex_a2.Def_FebitNonlocal_Basic
-- name    : FebitNonlocal_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:01:20.422262+00:00
-- url     : https://prove2.me/theorems/7ca27af1-8d74-5c95-8395-6244f15a3dea
-- title:
--   Outcomes $0,1_\pm,2$; $\ell^2(\alpha)$, operators on one tensor factor, supports of reduced states, PVMs, unitaries between subspaces
-- statement:
--   Common objects of the rewiring game.
--
--   - **Outcomes** $a\in\{0,1_-,1_+,2\}$ with token numbers $0\mapsto0$, $1_\pm\mapsto1$, $2\mapsto2$ (the coarse graining $1_\pm\mapsto1$); $1_+$/$1_-$ are written $1_s$ with $s=\mathrm{true}/\mathrm{false}$.
--   - **Hilbert spaces** $\ell^2(\alpha)$ of square-summable complex families on an arbitrary index type $\alpha$; $\ell^2(\alpha)\hat\otimes\ell^2(\beta)=\ell^2(\alpha\times\beta)$ and $\ell^2(\prod_jZ_j)=\hat\bigotimes_j\ell^2(Z_j)$ for finitely many factors.
--   - **Local operators**: for a bounded operator $O$ on $\ell^2(Z_i)$, $(1\otimes\cdots\otimes O\otimes\cdots\otimes1)v$ is computed slice by slice, $((O)_iv)(f)=\big(O\,[z\mapsto v(f[i\mapsto z])]\big)(f_i)$; $(O_0\otimes\cdots\otimes O_{N-1})v$ applies these in turn; $(A\otimes B)v$ for $A:\ell^2(\alpha)\to\ell^2(\alpha')$, $B:\ell^2(\beta)\to\ell^2(\beta')$ likewise.
--   - **Supports of reduced states**: for $\zeta\in\ell^2(\alpha\times\beta)$, $\operatorname{supp}\operatorname{Tr}_\beta|\zeta\rangle\langle\zeta|$ is the closed span of the slices $a\mapsto\zeta(a,b)$ (and symmetrically); for $\Psi\in\ell^2(\prod_jZ_j)$, the support of the reduced state of factor $i$ is the closed span of $z\mapsto\Psi(f[i\mapsto z])$.
--   - **PVM**: four orthogonal projections indexed by the outcomes summing to $1$.
--   - **Unitary between closed subspaces** $K\to K'$: $T$ maps $K$ isometrically into $K'$, $T^{-1}$ maps $K'$ into $K$, and they are mutually inverse there ($T^\dagger=T^{-1}$ on $K'$).
--
--   **Formalization Note** `toL2 f` is the $\ell^2$ vector with coordinates $f$; it is applied only to square-summable families (finite products and slices of $\ell^2$ vectors and images of bounded operators), so its fallback value $0$ is never used. Every complex Hilbert space is isometric to some $\ell^2(\alpha)$.
-- source:
--   arXiv:2606.12363v1, Sections A.1, B and F, pp. 13-14, 18-19, 31-34

import Mathlib

open scoped ENNReal ComplexConjugate

namespace FebitNonlocal

/-- The four outcomes `0, 1₋, 1₊, 2` of a party in the rewiring game (arXiv:2606.12363v1,
Step 4, p. 18). -/
inductive Outcome
  | zero
  | oneMinus
  | onePlus
  | two
  deriving DecidableEq

instance : Fintype Outcome where
  elems := {.zero, .oneMinus, .onePlus, .two}
  complete := by intro x; cases x <;> simp

/-- Number of tokens (particles) an outcome reports: `0 ↦ 0`, `1± ↦ 1`, `2 ↦ 2`
(the coarse graining of Proposition B.1). -/
def Outcome.tokens : Outcome → ℕ
  | .zero => 0
  | .oneMinus => 1
  | .onePlus => 1
  | .two => 2

/-- The outcome `1₊` (`true`) or `1₋` (`false`). -/
def Outcome.one : Bool → Outcome
  | true => .onePlus
  | false => .oneMinus

/-- `ℓ²(α)`: the Hilbert space of square-summable complex families on an arbitrary index type
`α`. Every complex Hilbert space is isometric to `ℓ²(α)` for an orthonormal basis indexed by `α`,
and `ℓ²(α) ⊗̂ ℓ²(β) = ℓ²(α × β)`. -/
noncomputable abbrev L2 (α : Type*) := lp (fun _ : α => ℂ) 2

/-- The vector of `ℓ²(α)` with coordinates `f`. Every family to which it is applied below is
square-summable (finite products and slices of `ℓ²` families, images of bounded operators), so the
`else` branch is never used. -/
noncomputable def toL2 {α : Type*} (f : α → ℂ) : L2 α := by
  classical exact if h : Memℓp f 2 then ⟨f, h⟩ else 0

/-- `(1 ⊗ ⋯ ⊗ O ⊗ ⋯ ⊗ 1) v`: the bounded operator `O` on `ℓ²(Z i)` applied to the `i`-th factor
of a vector `v` of `ℓ²(∏ j, Z j) = ⊗̂ⱼ ℓ²(Z j)`, slice by slice. -/
noncomputable def liftAt {ι : Type*} [DecidableEq ι] {Z : ι → Type*} (i : ι)
    (O : L2 (Z i) →L[ℂ] L2 (Z i)) (v : (∀ j, Z j) → ℂ) : (∀ j, Z j) → ℂ :=
  fun f => O (toL2 fun z => v (Function.update f i z)) (f i)

/-- `(O₀ ⊗ O₁ ⊗ ⋯ ⊗ O_{N-1}) v` for operators `Oᵢ` on the factors `ℓ²(Z i)` of
`ℓ²(∏ i, Z i)`. -/
noncomputable def applyParties {N : ℕ} {Z : Fin N → Type*} (O : ∀ i, L2 (Z i) →L[ℂ] L2 (Z i))
    (v : (∀ i, Z i) → ℂ) : (∀ i, Z i) → ℂ :=
  (List.finRange N).foldr (fun i w => liftAt (Z := Z) i (O i) w) v

/-- `(A ⊗ B) v` for bounded operators `A : ℓ²(α) → ℓ²(α')`, `B : ℓ²(β) → ℓ²(β')` and
`v ∈ ℓ²(α × β)`. -/
noncomputable def tensorApply {α β α' β' : Type*} (A : L2 α →L[ℂ] L2 α') (B : L2 β →L[ℂ] L2 β')
    (v : α × β → ℂ) : α' × β' → ℂ :=
  fun p => A (toL2 fun a => B (toL2 fun b => v (a, b)) p.2) p.1

/-- Support of the reduced state on the first factor of a vector `ζ ∈ ℓ²(α × β)`:
`supp Tr_β |ζ⟩⟨ζ|`, the closed span of the slices `a ↦ ζ(a, b)`. -/
noncomputable def leftSupport {α β : Type*} (ζ : α × β → ℂ) : Submodule ℂ (L2 α) :=
  (Submodule.span ℂ (Set.range fun b : β => toL2 fun a => ζ (a, b))).topologicalClosure

/-- Support of the reduced state on the second factor of `ζ ∈ ℓ²(α × β)`:
`supp Tr_α |ζ⟩⟨ζ|`, the closed span of the slices `b ↦ ζ(a, b)`. -/
noncomputable def rightSupport {α β : Type*} (ζ : α × β → ℂ) : Submodule ℂ (L2 β) :=
  (Submodule.span ℂ (Set.range fun a : α => toL2 fun b => ζ (a, b))).topologicalClosure

/-- Support of the reduced state of factor `i` of a vector `Ψ ∈ ℓ²(∏ j, Z j)`: the closed span of
the slices `z ↦ Ψ(f[i ↦ z])`. -/
noncomputable def factorSupport {ι : Type*} [DecidableEq ι] {Z : ι → Type*} (i : ι)
    (Ψ : (∀ j, Z j) → ℂ) : Submodule ℂ (L2 (Z i)) :=
  (Submodule.span ℂ (Set.range fun f : (∀ j, Z j) =>
    toL2 fun z => Ψ (Function.update f i z))).topologicalClosure

/-- A four-outcome projection-valued measure: orthogonal projections summing to the identity. -/
def IsPVM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : Outcome → E →L[ℂ] E) : Prop :=
  (∀ a, IsStarProjection (P a)) ∧ ∑ a, P a = 1

/-- `T` restricts to a unitary from the closed subspace `K` onto the closed subspace `K'`, with
inverse (= adjoint of the restriction) `Tinv` on `K'`. -/
def UnitaryBetween {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : E →L[ℂ] F) (Tinv : F →L[ℂ] E) (K : Submodule ℂ E) (K' : Submodule ℂ F) : Prop :=
  (∀ v ∈ K, T v ∈ K' ∧ ‖T v‖ = ‖v‖ ∧ Tinv (T v) = v) ∧ (∀ w ∈ K', Tinv w ∈ K ∧ T (Tinv w) = w)

end FebitNonlocal


