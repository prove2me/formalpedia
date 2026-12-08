-- Prove2me | Definitions.hex_ab.hex_c4.Def_DCPSim_Stab
-- name    : DCPSim_Stab
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:07.552476+00:00
-- url     : https://prove2.me/theorems/abc4b07d-6903-5734-9aaf-a8856d186d29
-- title:
--   Fixed spaces, $D(\psi)$, DCP states, stabilizing closure, DCP-stabilizer groups, $\pi$, $X(G)$, $\Delta(G)$, $\Sigma_\Delta(G)$, atomic states, $\psi_x$ and the DCP rank $\zeta$
-- statement:
--   * $\mathrm{Fix}(S)=\{v: Uv=v\ \forall U\in S\}$ (4.5)-(4.6); $D(\psi)=\{g\in D_n: g\psi=\psi\}$ (4.7).
--   * A DCP state (Definition 9): a state with $\dim\mathrm{Fix}(D(\psi))=1$.
--   * The stabilizing closure $\bar G=\{g\in D_n:\mathrm{Fix}(G)\subseteq\mathrm{Fix}(g)\}$ (Definition 10); $G\le D_n$ is a DCP-stabilizer group of $\psi$ if $\mathrm{Fix}(G)=\mathbb C\psi$ (Definition 11).
--   * $\pi(\omega_8^kD(s,M)X(x))=x$ (4.15), $X(G)=\pi(G)$, $\Delta(G)=G\cap\ker\pi$ (the diagonal elements of $G$) (4.16); $\Sigma_\Delta(G)=\{v:\delta|v\rangle=|v\rangle\ \forall\delta\in\Delta(G)\}$ (4.33).
--   * An atomic state for $G$ (Definition 13): a state in $\mathrm{Fix}(G)$ whose support is one coset of $X(G)$; for lifts $g_v\in G$ with $\pi(g_v)=v$, $g_0=I$: $\psi_x=|X(G)|^{-1/2}\sum_{v\in X(G)}g_v|x\rangle$ (4.46).
--   * The DCP rank (Definition 15): the least $\zeta$ with $\psi=\sum_{i\le\zeta}c_i\varphi_i$, $\varphi_i$ DCP states.
--
--   **Formalization Note** $\pi$ is read off the unique normal form (Proposition 2) and is unspecified off $D_n$; every statement using it assumes $G\le D_n$. $X(G)$ is the $\mathbb F_2$-span of $\pi(G)$, equal to $\pi(G)$ for $G\le D_n$. $\Delta(G)$ is $G$ intersected with the invertible diagonal matrices, which is $\ker\pi|_G$ for $G\le D_n$. The DCP rank is an infimum over $\mathbb N$ of a set that is nonempty for every vector (basis states are DCP states), so it is attained.
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Section IV B-D, Definitions 9-11, 13, Eqs. (4.5)-(4.7), (4.12), (4.15)-(4.16), (4.33), (4.46), pp. 8-12; Definition 15, p. 22

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups

namespace DCPSim

/-!
# Fixed spaces, DCP stabilizer groups, DCP states, `π`, `Δ(G)`, `X(G)`, `Σ_Δ(G)`, atomic states and
the DCP rank

arXiv:2610.06811v1, Section IV B–D (pp. 8–12), Definitions 9–11, 13, 15, Eqs. (4.5)–(4.7),
(4.12), (4.15)–(4.16), (4.33), (4.46); Section VIII (p. 22).

* `FixSet S = {v : Uv = v ∀ U ∈ S}` ((4.5)–(4.6)); `FixG G` for a group of units.
* `fixerOf W = {g : gv = v ∀ v ∈ W}`, a subgroup of `(Mat n)ˣ`.
* `Dstab ψ = D(ψ) = {g ∈ D_n : gψ = ψ}` ((4.7)).
* `IsDCPState ψ` (Definition 9): `ψ` is a unit vector and `dim Fix(D(ψ)) = 1`.
* `stabClosure G = Ḡ = {g ∈ D_n : Fix(G) ⊆ Fix(g)}` (Definition 10, (4.12)).
* `IsDCPStabGroup G ψ` (Definition 11): `G ≤ D_n` and `Fix(G) = ℂψ`.
* `piX U = π(U) = x` for `U = ω₈^k D(s, M) X(x)` ((4.15)); for a DCP operator the normal form
  is unique (Proposition 2), so `x` is well defined; on other matrices the value is unspecified.
* `XG G = X(G)`: the `𝔽₂`-span of `π(G)`. For `G ≤ D_n`, `π` is a homomorphism
  (Proposition D.1), so `π(G)` is already a subspace and the span equals `π(G)` ((4.16)).
* `DiagUnits n`: the subgroup of invertible diagonal matrices (the closure of the set of
  diagonal units, which is already a group); `DeltaG G = Δ(G) = G ∩ DiagUnits n`. For
  `G ≤ D_n`, an element is diagonal iff its `X` part is `0`, so this is `ker π|_G` ((4.16)).
* `SigmaDelta G = Σ_Δ(G) = {v ∈ 𝔽₂ⁿ : δ|v⟩ = |v⟩ ∀ δ ∈ Δ(G)}` ((4.33)).
* `IsAtomic G ψ` (Definition 13): `ψ ∈ Fix(G)` is a state whose support is one coset
  `x + X(G)`.
* `IsLiftChoice G g`: `g_v ∈ G` with `π(g_v) = v` for every `v ∈ X(G)`, and `g_0 = I`;
  `psiX G g x = |X(G)|^{-1/2} ∑_{v ∈ X(G)} g_v|x⟩` ((4.46)).
* `dcpRank ψ = ζ(ψ)` (Definition 15): the least `ζ` with `ψ = ∑_{i ≤ ζ} cᵢφᵢ`, `φᵢ` DCP states.
  The set is nonempty for every `ψ` (basis states are DCP states), so the infimum is attained.
-/

variable {n : ℕ}

/-- `Fix(S) = {v ∈ ℂ^{2ⁿ} : Uv = v for all U ∈ S}`. -/
def FixSet (S : Set (Mat n)) : Submodule ℂ (Bits n → ℂ) where
  carrier := {v | ∀ U ∈ S, U.mulVec v = v}
  zero_mem' := by intro U _; simp
  add_mem' := by
    intro a b ha hb U hU
    rw [Matrix.mulVec_add, ha U hU, hb U hU]
  smul_mem' := by
    intro c a ha U hU
    rw [Matrix.mulVec_smul, ha U hU]

/-- `Fix(G)` for a group of invertible matrices. -/
def FixG (G : Subgroup (Mat n)ˣ) : Submodule ℂ (Bits n → ℂ) :=
  FixSet ((fun g : (Mat n)ˣ => (g : Mat n)) '' (G : Set (Mat n)ˣ))

/-- The subgroup of invertible matrices fixing every vector of `W`. -/
def fixerOf (W : Set (Bits n → ℂ)) : Subgroup (Mat n)ˣ where
  carrier := {g | ∀ v ∈ W, (g : Mat n).mulVec v = v}
  one_mem' := by intro v _; simp
  mul_mem' := by
    intro a b ha hb v hv
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hb v hv, ha v hv]
  inv_mem' := by
    intro a ha v hv
    conv_lhs => rw [← ha v hv]
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

/-- The maximal DCP stabilizer group `D(ψ) = {g ∈ D_n : gψ = ψ}` (Definition 9). -/
def Dstab (ψ : Bits n → ℂ) : Subgroup (Mat n)ˣ := DCPGroup n ⊓ fixerOf {ψ}

/-- A DCP state (Definition 9): a state with `dim Fix(D(ψ)) = 1`. -/
def IsDCPState (ψ : Bits n → ℂ) : Prop :=
  IsUnitVec ψ ∧ Module.finrank ℂ (FixG (Dstab ψ)) = 1

/-- The stabilizing closure `Ḡ = {g ∈ D_n : Fix(G) ⊆ Fix(g)}` (Definition 10). -/
def stabClosure (G : Subgroup (Mat n)ˣ) : Subgroup (Mat n)ˣ :=
  DCPGroup n ⊓ fixerOf (FixG G : Set (Bits n → ℂ))

/-- `G ≤ D_n` is a DCP-stabilizer group of `ψ`: `Fix(G) = ℂψ` (Definition 11). -/
def IsDCPStabGroup (G : Subgroup (Mat n)ˣ) (ψ : Bits n → ℂ) : Prop :=
  G ≤ DCPGroup n ∧ FixG G = Submodule.span ℂ {ψ}

/-- `π(ω₈^k D(s, M) X(x)) = x` ((4.15)). -/
noncomputable def piX (U : Mat n) : Bits n :=
  Classical.epsilon fun x => ∃ (k : ZMod 8) (s : Fin n → ZMod 4)
    (M : Matrix (Fin n) (Fin n) (ZMod 2)), IsSymZD M ∧ U = nfOp k s M x

/-- `X(G) = π(G)` (as the span of `π(G)`, equal to `π(G)` for `G ≤ D_n`). -/
noncomputable def XG (G : Subgroup (Mat n)ˣ) : Submodule (ZMod 2) (Bits n) :=
  Submodule.span (ZMod 2) ((fun g : (Mat n)ˣ => piX (g : Mat n)) '' (G : Set (Mat n)ˣ))

/-- The invertible diagonal matrices. -/
def DiagUnits (n : ℕ) : Subgroup (Mat n)ˣ :=
  Subgroup.closure {u | (u : Mat n).IsDiag}

/-- `Δ(G)`: the diagonal elements of `G` (`= ker π|_G` for `G ≤ D_n`). -/
def DeltaG (G : Subgroup (Mat n)ˣ) : Subgroup (Mat n)ˣ := G ⊓ DiagUnits n

/-- `Σ_Δ(G) = {v : δ|v⟩ = |v⟩ for all δ ∈ Δ(G)}` ((4.33)). -/
def SigmaDelta (G : Subgroup (Mat n)ˣ) : Set (Bits n) :=
  {v | ∀ δ ∈ DeltaG G, (δ : Mat n).mulVec (ket v) = ket v}

/-- `ψ` is atomic for `G` (Definition 13): a state in `Fix(G)` supported on one coset of `X(G)`. -/
def IsAtomic (G : Subgroup (Mat n)ˣ) (ψ : Bits n → ℂ) : Prop :=
  ψ ∈ FixG G ∧ IsUnitVec ψ ∧ ∃ x : Bits n, supp ψ = {y | y - x ∈ XG G}

/-- A choice of lifts `g_v ∈ G`, `π(g_v) = v` for `v ∈ X(G)`, with `g_0 = I`. -/
def IsLiftChoice (G : Subgroup (Mat n)ˣ) (g : Bits n → (Mat n)ˣ) : Prop :=
  g 0 = 1 ∧ ∀ v ∈ XG G, g v ∈ G ∧ piX (g v : Mat n) = v

/-- `|ψ_x⟩ = |X(G)|^{-1/2} ∑_{v ∈ X(G)} g_v|x⟩` ((4.46)). -/
noncomputable def psiX (G : Subgroup (Mat n)ˣ) (g : Bits n → (Mat n)ˣ) (x : Bits n) :
    Bits n → ℂ := by
  classical
  exact ((Real.sqrt ((Finset.univ.filter (· ∈ XG G)).card : ℝ))⁻¹ : ℂ) •
    ∑ v ∈ Finset.univ.filter (· ∈ XG G), (g v : Mat n).mulVec (ket x)

/-- The DCP rank `ζ(ψ)` (Definition 15). -/
noncomputable def dcpRank (ψ : Bits n → ℂ) : ℕ :=
  sInf {r : ℕ | ∃ (c : Fin r → ℂ) (φ : Fin r → Bits n → ℂ),
    (∀ j, IsDCPState (φ j)) ∧ ψ = ∑ j, c j • φ j}

end DCPSim


