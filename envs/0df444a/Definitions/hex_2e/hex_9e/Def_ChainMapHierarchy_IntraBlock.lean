-- Prove2me | Definitions.hex_2e.hex_9e.Def_ChainMapHierarchy_IntraBlock
-- name    : ChainMapHierarchy_IntraBlock
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:32:36.299272+00:00
-- url     : https://prove2.me/theorems/2e9e2cce-e257-5c89-a1f9-8bebb5477247
-- title:
--   Constrained and symmetric subcomplexes, $\mathbb Z_4$ lifts, and the intra-block gates $V^{\tilde\varphi}$, $V^\varphi_\ell$, $V^\varphi_{CNOT}$
-- statement:
--   * The **constrained subcomplex** $C^A_\bullet$ (Definition III.24): $C^A_0=\bigcap_j\ker A_j$, $C^A_{-j}=C_{-j}$, $C^A_j=\partial_j^{-1}(C^A_{j-1})$ for $j>0$ (constraints given as linear functionals).
--   * A **$\mathbb Z_4$-lift** of $C$ (Definition III.25): a based $\mathbb Z_4$-complex on the same basis with $\tilde\partial\bmod2=\partial$; it is **nice** if every cycle and every cocycle of $C$ is the reduction mod 2 of a cycle, resp. cocycle, of the lift. Over $\mathbb Z_4$ the chain map complex is that of Definition B.2, $[\tilde C^\bullet,\tilde C_\bullet]$, and the **symmetric subcomplex** $[\tilde C^\bullet,\tilde C_\bullet]^S$ is the constrained subcomplex for $\varphi_0^{\rho\sigma}=\varphi_0^{\sigma\rho}$ (Eq. (96)).
--   * $V^{\tilde\varphi}=\exp(\tfrac{i\pi}2n_\alpha\tilde\varphi_0^{\alpha\beta}n_\beta)$ (Eq. (98)); $V^\varphi_\ell=\exp(i\pi\varphi^{\alpha\cdots\gamma}n_\alpha\cdots n_\gamma)$ on one block (Eq. (113)); for block off-diagonal $\varphi_0$ (disjoint controls and targets), $V^\varphi_{CNOT}=\prod_{e\in B_C(C_0)}\mathrm{CNOT}_{e,\varphi_0(e)}$ (Eq. (116)).
--   * The **symmetrized logical form** $\varphi^S_*(u_1,\dots,u_\ell)=\sum_{\sigma\in S_\ell}\varphi_*(u_{\sigma(1)},\dots,u_{\sigma(\ell)})$ (Eq. (114)) and the $m$-fold finite difference $D_{u_1}\cdots D_{u_m}P(s)=\sum_{T\subseteq[m]}P(s+\sum_{i\in T}u_i)$ over $\mathbb F_2$.
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Definitions III.24-III.25, Eqs. (96)-(117), pp. 29-32

import Mathlib
import Definitions.hex_89.hex_c2.Def_ChainMapHierarchy_RingComplexes
import Definitions.hex_49.hex_96.Def_ChainMapHierarchy_CSSCode

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

/-!
# Intra-block gates: constrained subcomplexes, `ℤ₄` lifts and the gates `V^φ̃`, `V^φ_ℓ`, `V^φ_CNOT`

arXiv:2609.02999v1, Section III D, Definitions III.24-III.25, Eqs. (96)-(100), (113)-(117),
pp. 29-32.

* `constrained X A j` is the constrained subcomplex `C^A_•` of Definition III.24 for a set `A` of
  linear constraints on `0`-chains (each constraint is a linear functional; `C^A_0` is the joint
  kernel): `C^A_0 = ⋂ ker A_j`, `C^A_{-j} = C_{-j}`, `C^A_j = ∂_j^{-1}(C^A_{j-1})` for `j > 0`.
* A `ℤ₄`-lift of a binary complex `C` (Definition III.25) is a based `ℤ₄`-complex on the same
  basis whose boundary matrix reduces mod 2 to that of `C`; it is nice if every (co)cycle of `C` is
  the reduction of a (co)cycle of the lift.
* Over `ℤ₄` the chain map complex is that of Appendix B (`ihomR`, Definition B.2), and
  `[C̃^•, C̃_•] = ihomR C̃.dual C̃`; its `0`-cycles are the chain maps `∂φ = φ d` (Eq. (B9)).
* The symmetric subcomplex `[C̃^•, C̃_•]^S` is the constrained subcomplex for the constraints
  `S·φ_0 = 0`, `φ_0^{ρσ} = φ_0^{σρ}` (Eq. (96)).
-/

open BasedComplex

/-- The positive-degree part of the constrained subcomplex (Definition III.24). -/
def constrPos {R : Type} [CommRing R] (X : BasedComplex R) (A : Set ((X.ι → R) →ₗ[R] R)) :
    ℕ → Submodule R (X.ι → R)
  | 0 => X.degSubmodule 0 ⊓ ⨅ a ∈ A, LinearMap.ker a
  | n + 1 => X.degSubmodule ((n : ℤ) + 1) ⊓ (constrPos X A n).comap X.bdMap

/-- The constrained subcomplex `C^A_•` of Definition III.24: `C^A_0` = the `0`-chains satisfying
every constraint, `C^A_{-j} = C_{-j}` and `C^A_j = ∂_j^{-1}(C^A_{j-1})` for `j > 0`. -/
def constrained {R : Type} [CommRing R] (X : BasedComplex R) (A : Set ((X.ι → R) →ₗ[R] R)) :
    ℤ → Submodule R (X.ι → R)
  | Int.ofNat n => constrPos X A n
  | Int.negSucc n => X.degSubmodule (Int.negSucc n)

/-- Reduction mod 2, `ℤ₄ → 𝔽₂`. -/
def red2 (t : ZMod 4) : ZMod 2 := ZMod.castHom (by norm_num : (2 : ℕ) ∣ 4) (ZMod 2) t

/-- The naive lift `𝔽₂ → ℤ₄`, `0 ↦ 0`, `1 ↦ 1`. -/
def naive4 (t : ZMod 2) : ZMod 4 := (t.val : ZMod 4)

/-- The based `ℤ₄`-complex on the basis of `C` with boundary matrix `bd4`. -/
def liftComplex (C : F2Complex) (bd4 : Matrix C.ι C.ι (ZMod 4)) : BasedComplex (ZMod 4) where
  ι := C.ι
  deg := C.deg
  bd := bd4

/-- `bd4` defines a `ℤ₄`-lift of `C` (Definition III.25): `C̃` is a `ℤ₄`-chain complex on the same
basis (so `C_j = C̃_j / 2C̃_j`) and `∂_j = ∂̃_j mod 2` as matrices. -/
def IsZ4Lift (C : F2Complex) (bd4 : Matrix C.ι C.ι (ZMod 4)) : Prop :=
  (liftComplex C bd4).IsChainComplex ∧ ∀ x y, red2 (bd4 x y) = C.bd x y

/-- The lift is nice (Definition III.25): every cycle and every cocycle of `C` (in every degree) is
the reduction mod 2 of a cycle, resp. cocycle, of the lift. -/
def IsNiceLift (C : F2Complex) (bd4 : Matrix C.ι C.ι (ZMod 4)) : Prop :=
  (∀ j, ∀ c ∈ C.cycles j, ∃ c' ∈ (liftComplex C bd4).cycles j, (fun x => red2 (c' x)) = c) ∧
    (∀ j, ∀ a ∈ C.cocycles j, ∃ a' ∈ (liftComplex C bd4).cocycles j, (fun x => red2 (a' x)) = a)

/-- A chain `f` of `[X, Y]` over `R` (Definition B.2), read as a map and applied to `v`. -/
def applyMapR {R : Type} [CommRing R] {X Y : BasedComplex R} (f : (ihomR X Y).ι → R)
    (v : X.ι → R) : Y.ι → R :=
  fun y => ∑ x, f (x, y) * v x

/-- The symmetry constraints `S·φ_0 = 0` of Eq. (96) on `0`-chains of `[C̃^•, C̃_•]`:
`φ_0^{ρσ} - φ_0^{σρ} = 0` for all qubits `ρ, σ ∈ B(C_0)`. -/
def symConstraints (Ct : BasedComplex (ZMod 4)) :
    Set (((ihomR Ct.dual Ct).ι → ZMod 4) →ₗ[ZMod 4] ZMod 4) :=
  {a | ∃ ρ σ : Ct.ι, Ct.deg ρ = 0 ∧ Ct.deg σ = 0 ∧
    a = LinearMap.proj (R := ZMod 4) (φ := fun _ : (ihomR Ct.dual Ct).ι => ZMod 4) (ρ, σ) -
      LinearMap.proj (R := ZMod 4) (φ := fun _ : (ihomR Ct.dual Ct).ι => ZMod 4) (σ, ρ)}

/-- The symmetric subcomplex `[C̃^•, C̃_•]^S` (Definition III.24 with `S` of Eq. (96)). -/
def symSubcomplex (Ct : BasedComplex (ZMod 4)) : ℤ → Submodule (ZMod 4) ((ihomR Ct.dual Ct).ι → ZMod 4) :=
  constrained (ihomR Ct.dual Ct) (symConstraints Ct)

/-- The intra-block diagonal Clifford gate `V^φ̃ = exp(iπ/2 · n_α φ̃_0^{αβ} n_β)` of Eq. (98) on the
qubits of `C`, for a chain `φ̃` of `[C̃^•, C̃_•]`: phase `i^{Σ_{α,β} y_α φ̃_0^{αβ} y_β}` (computed in
`ℤ₄` with the naive lift of `y`) on `|y⟩`. -/
def vS (C : F2Complex) (bd4 : Matrix C.ι C.ι (ZMod 4))
    (φt : (ihomR (liftComplex C bd4).dual (liftComplex C bd4)).ι → ZMod 4) : Op C.Qubit :=
  Matrix.diagonal fun y =>
    iPow4 (∑ a : C.Qubit, ∑ b : C.Qubit, naive4 (y a) * φt (b.1, a.1) * naive4 (y b))

/-- The intra-block gate `V^φ_ℓ = exp(iπ φ^{α⋯γ} n_α ⋯ n_γ)` of Eq. (113) for a chain `φ` of
`[C[ℓ]] = [C^•, [⋯, C_•]]` with all `ℓ = n + 1` legs equal to the same code `C`, acting on the one
block of qubits of `C` (coinciding indices give lower-level gates, `n_e n_e = n_e`). -/
def vEll (n : ℕ) (C : F2Complex) (φ : (iterHom n fun _ => C).ι → ZMod 2) : Op C.Qubit :=
  phaseOp fun y => ∑ x, physTensor n (fun _ => C) φ x * ∏ j, C.ofQ y (tupleOf n (fun _ => C) x j)

/-- `φ_0` is block off-diagonal (p. 32): there are disjoint sets of controls and targets with
`(φ_0)^{e}_{e'} ≠ 0 ⇒ e ∈ B_C(C_0)` and `e' ∈ B_T(C_0)`. -/
def BlockOffDiagonal (C : F2Complex) (φ : (ihom C.dual C.dual).ι → ZMod 2) : Prop :=
  ∃ Ctrl Targ : Set C.Qubit, Disjoint Ctrl Targ ∧
    ∀ e e' : C.Qubit, φ (e.1, e'.1) ≠ 0 → e ∈ Ctrl ∧ e' ∈ Targ

/-- The intra-block CNOT circuit `V^φ_CNOT = ∏_{e ∈ B_C(C_0)} CNOT_{e, φ_0(e)}` of Eq. (116) for a
block off-diagonal `φ`: `|y⟩ ↦ |y + φ_0(y)⟩`. -/
def vCNOT (C : F2Complex) (φ : (ihom C.dual C.dual).ι → ZMod 2) : Op C.Qubit :=
  Matrix.of fun y' y => if y' = y + (fun e' => ∑ e : C.Qubit, φ (e.1, e'.1) * y e) then 1 else 0

/-- The symmetrization `φ^S_*(u_1, …, u_ℓ) = Σ_{σ ∈ S_ℓ} φ_*(u_{σ(1)}, …, u_{σ(ℓ)})` (Eq. (114)) of the
logical tensor of a chain `φ` of `[C^•, [⋯, C_•]]` (all legs the code `C`, logical basis `LB`),
viewed as a multilinear form on `ℓ`-tuples of logical classes `u_j ∈ 𝔽₂^k`. -/
def symLogForm (n : ℕ) (C : F2Complex) (LB : LogicalBasis C) (φ : (iterHom n fun _ => C).ι → ZMod 2)
    (u : Fin (n + 1) → Fin LB.k → ZMod 2) : ZMod 2 :=
  ∑ σ : Equiv.Perm (Fin (n + 1)), ∑ α : (Fin (n + 1) → Fin LB.k),
    logTensor n (fun _ => C) (fun _ => LB) φ α * ∏ j, u (σ j) (α j)

/-- The `m`-fold finite difference `D_{u_1} ⋯ D_{u_m} P (s) = Σ_{T ⊆ [m]} P(s + Σ_{i ∈ T} u_i)` of an
`𝔽₂`-valued function (over `𝔽₂` the signs of the alternating sum vanish). For a diagonal gate
`(-1)^{P}` it is the exponent of the `m`-fold repeated group commutator with `X_{u_1}, …, X_{u_m}`
(Eq. (115)). -/
def iterDiff {k m : ℕ} (P : (Fin k → ZMod 2) → ZMod 2) (u : Fin m → Fin k → ZMod 2)
    (s : Fin k → ZMod 2) : ZMod 2 :=
  ∑ T : Finset (Fin m), P (s + ∑ i ∈ T, u i)

end ChainMapHierarchy


