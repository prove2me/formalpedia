-- Prove2me | Definitions.hex_8d.hex_09.Def_QSimSec_Quantum
-- name    : QSimSec_Quantum
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:39.130393+00:00
-- url     : https://prove2.me/theorems/8d090ae8-b9ab-5d34-a9d6-423c03399a91
-- title:
--   Quantum formalism on $\mathbb C^X$: positive trace-class kernels, superoperators, $E\otimes 1$, computational-basis measurements, state preparation and MOVE
-- statement:
--   Every Hilbert space of the paper is $\mathbb C^X=\ell^2(X)$ with computational basis $\{|x\rangle\}$. An operator is represented by its matrix $K(x,y)=\langle x|K|y\rangle$ (a **kernel** $X\to X\to\mathbb C$).
--
--   * $K$ is a **positive trace-class operator** (`IsPosTC`) if it is Hermitian, $\sum_{x,y\in s}\overline{v_x}K(x,y)v_y\ge0$ for every finite $s$ and every $v$, and its diagonal is summable; $\operatorname{tr}K=\sum_xK(x,x)$. A **density operator** has in addition trace $1$. A **trace-class operator** is $A-B+i(C-D)$ with $A,B,C,D$ positive trace-class.
--   * $(E\otimes 1)\rho$ on $X\times Z$ is defined block-wise: its $(z,w)$ block is $E$ applied to the $(z,w)$ block of $\rho$ (`tensorId`); `idTensor` and `tensorK` $=(E_1\otimes1)(1\otimes E_2)$ likewise.
--   * A **superoperator on $\mathbb C^S$** ($S\subseteq X$, `IsSuperopOn`) is linear on trace-class operators supported in $S\times S$, completely positive ($E\otimes 1_{\mathbb C^n}$ maps positive trace-class operators on $\mathbb C^S\otimes\mathbb C^n$ to such operators for every $n$), and satisfies $\operatorname{tr}E(\rho)\le\operatorname{tr}\rho$ for positive $\rho$; **trace preserving** (`IsTPSuperopOn`) if equality holds.
--   * A von Neumann measurement in the computational basis of a function $f:X\to V$ with outcome $v$ gives the unnormalized post-measurement state $P_v\rho P_v$ (`restrictK`); `measureThen f op` applies `op v` on outcome $v$ and sums over $v$ (the outcome is not recorded).
--   * For a subsystem addressed by a lens $L$ (read/overwrite one coordinate of the basis label), `prepK L w` prepares $|w\rangle\langle w|$: $\rho\mapsto|w\rangle\langle w|\otimes\operatorname{tr}_L\rho$. `moveK` is the paper's MOVE on $H_p\otimes H_q$: $\rho\mapsto|\varepsilon\rangle\langle\varepsilon|\otimes\operatorname{tr}_2\rho$, i.e. prepare $|\varepsilon\rangle$ in $H_q$ and swap. `mapK T` is $\rho\mapsto V\rho V^\dagger$ for $V|a\rangle=|T(a)\rangle$ (used for maps injective on the relevant subspace).
--
--   **Formalization Note** The label type $X$ may be uncountable: a positive semidefinite kernel with summable diagonal has countable support, so it is exactly a positive trace-class operator on $\ell^2(X)$. A convex-linear map on density operators (the paper's definition) extends uniquely to a linear map on trace-class operators, which is what `IsSuperopOn` constrains; values on non-trace-class kernels are irrelevant. The published Hilbert-space density-operator definitions are not reused because the run needs partial traces, swaps and $E\otimes1$ on explicit tensor products of $\ell^2$ spaces, which have no published substrate; the kernel encoding provides them directly.
-- source:
--   D. Unruh, Simulatable Security for Quantum Protocols, arXiv:quant-ph/0409125v2, Section 1.15 (p. 21); Definition 6, Step 11 and footnote 11 (p. 29)

import Mathlib

open scoped ENNReal NNReal

noncomputable section

namespace QSimSec

open Classical

/-!
# Quantum formalism of Section 1.15 on `ℂ^X`

D. Unruh, *Simulatable Security for Quantum Protocols*, arXiv:quant-ph/0409125v2, Section 1.15
(p. 21).

Every Hilbert space of the paper is `ℂ^X = ℓ²(X)` for a set `X` of basis labels, with the
computational basis `{|x⟩ : x ∈ X}`. An operator on `ℓ²(X)` is represented by its matrix in the
computational basis, a **kernel** `K : X → X → ℂ` (`K x y = ⟨x|K|y⟩`).

* A **positive trace-class operator** is a kernel that is Hermitian, positive semidefinite on every
  finite set of basis vectors, and has a summable diagonal (`IsPosTC`); its trace is
  `trK K = Σ_x K x x`. For a positive semidefinite kernel the summable diagonal forces a countable
  support, so this is exactly a positive trace-class operator on `ℓ²(X)` even when the label type `X`
  is uncountable. A **density operator** is a positive trace-class kernel of trace `1`.
* A trace-class kernel is a complex combination of four positive trace-class kernels (`IsTC`).
* A **superoperator** on `ℂ^S` (`S ⊆ X`) is a map on kernels that is linear on trace-class kernels
  supported in `S × S`, completely positive, and trace non-increasing (`IsSuperopOn`); trace
  preserving in addition: `IsTPSuperopOn`. Its extension `E ⊗ 1` to `X × Z` acts block-wise
  (`tensorId`): the `(z, w)` block of `(E ⊗ 1) ρ` is `E` applied to the `(z, w)` block of `ρ`.
* A von Neumann measurement in the computational basis of a classical function `f : X → V` has the
  projections `P_v` onto `span {|x⟩ : f x = v}`; the post-measurement state for outcome `v` is
  `P_v ρ P_v` (`restrictK f v ρ`, unnormalized, of trace `Pr[v]`). `measureThen f op` measures `f`
  and applies the outcome-dependent operation `op v`, summing over the outcomes (the outcome is not
  recorded).
* `prepK L w` prepares `|w⟩⟨w|` in the subsystem addressed by the lens `L` (trace out the subsystem,
  then tensor with `|w⟩⟨w|`); `moveK Lp Lq ε` is the paper's `MOVE` (Definition 6, Step 11, footnote
  11): prepare `|ε⟩` in the second subsystem, then swap the two. `mapK T` is `ρ ↦ V ρ V†` for the
  partial isometry `V |a⟩ = |T a⟩` (used with maps `T` injective on the relevant subspace).
-/

/-- An operator on `ℂ^X`, given by its matrix `K x y = ⟨x|K|y⟩` in the computational basis. -/
abbrev Kernel (X : Type*) := X → X → ℂ

variable {X Z V W : Type*}

/-- `K` is a positive trace-class operator on `ℂ^X`: Hermitian, positive semidefinite on every finite
set of basis vectors, with summable diagonal. -/
def IsPosTC (K : Kernel X) : Prop :=
  (∀ x y, K y x = star (K x y)) ∧
  (∀ (s : Finset X) (v : X → ℂ), 0 ≤ (∑ x ∈ s, ∑ y ∈ s, star (v x) * K x y * v y).re) ∧
  Summable (fun x => (K x x).re)

/-- The trace `tr K = Σ_x ⟨x|K|x⟩` (real part). -/
def trK (K : Kernel X) : ℝ := ∑' x, (K x x).re

/-- A density operator: a positive trace-class operator of trace `1`. -/
def IsDensity (K : Kernel X) : Prop := IsPosTC K ∧ trK K = 1

/-- A trace-class operator: a complex combination `A − B + i (C − D)` of positive trace-class
operators. -/
def IsTC (K : Kernel X) : Prop :=
  ∃ A B C D : Kernel X, IsPosTC A ∧ IsPosTC B ∧ IsPosTC C ∧ IsPosTC D ∧
    K = A - B + Complex.I • (C - D)

/-- `K` lives on `ℂ^S ⊆ ℂ^X`: its matrix vanishes outside `S × S`. -/
def SuppIn (S : Set X) (K : Kernel X) : Prop := ∀ x y, K x y ≠ 0 → x ∈ S ∧ y ∈ S

/-- The extension `E ⊗ 1` of a map `E` on operators on `ℂ^X` to `ℂ^X ⊗ ℂ^Z`, block-wise: the
`(z, w)` block of the result is `E` applied to the `(z, w)` block of `ρ`. -/
def tensorId (E : Kernel X → Kernel X) (ρ : Kernel (X × Z)) : Kernel (X × Z) :=
  fun p q => E (fun a b => ρ (a, p.2) (b, q.2)) p.1 q.1

/-- The extension `1 ⊗ E` of a map `E` on operators on `ℂ^Z` to `ℂ^X ⊗ ℂ^Z`, block-wise. -/
def idTensor (E : Kernel Z → Kernel Z) (ρ : Kernel (X × Z)) : Kernel (X × Z) :=
  fun p q => E (fun a b => ρ (p.1, a) (q.1, b)) p.2 q.2

/-- The tensor product `E₁ ⊗ E₂ = (E₁ ⊗ 1) ∘ (1 ⊗ E₂)` of two maps on operators. -/
def tensorK (E₁ : Kernel X → Kernel X) (E₂ : Kernel Z → Kernel Z) (ρ : Kernel (X × Z)) :
    Kernel (X × Z) :=
  tensorId E₁ (idTensor E₂ ρ)

/-- Section 1.15: `E` is a superoperator on `ℂ^S` (`S ⊆ X`): linear on trace-class operators on
`ℂ^S`, completely positive (for every `n`, `E ⊗ 1_{ℂ^n}` maps positive trace-class operators on
`ℂ^S ⊗ ℂ^n` to positive trace-class operators on `ℂ^S ⊗ ℂ^n`), and `0 ≤ tr E(ρ) ≤ tr ρ` for every
positive `ρ`. -/
structure IsSuperopOn (S : Set X) (E : Kernel X → Kernel X) : Prop where
  linear : ∀ (K L : Kernel X) (z : ℂ), IsTC K → IsTC L → SuppIn S K → SuppIn S L →
    E (K + z • L) = E K + z • E L
  cp : ∀ (n : ℕ) (ρ : Kernel (X × Fin n)), IsPosTC ρ → SuppIn (S ×ˢ Set.univ) ρ →
    IsPosTC (tensorId E ρ) ∧ SuppIn (S ×ˢ Set.univ) (tensorId E ρ)
  trace_le : ∀ ρ : Kernel X, IsPosTC ρ → SuppIn S ρ → trK (E ρ) ≤ trK ρ

/-- A trace-preserving superoperator on `ℂ^S`. -/
def IsTPSuperopOn (S : Set X) (E : Kernel X → Kernel X) : Prop :=
  IsSuperopOn S E ∧ ∀ ρ : Kernel X, IsPosTC ρ → SuppIn S ρ → trK (E ρ) = trK ρ

/-- Projective measurement of the classical function `f` in the computational basis, outcome `v`:
the unnormalized post-measurement state `P_v ρ P_v`. -/
def restrictK (f : X → V) (v : V) (ρ : Kernel X) : Kernel X :=
  fun x y => if f x = v ∧ f y = v then ρ x y else 0

/-- Measure `f` and apply `op v` on outcome `v`, without recording the outcome:
`ρ ↦ Σ_v op v (P_v ρ P_v)`. -/
def measureThen (f : X → V) (op : V → Kernel X → Kernel X) (ρ : Kernel X) : Kernel X :=
  fun x y => ∑' v, op v (restrictK f v ρ) x y

/-- A subsystem of `ℂ^X = ℂ^W ⊗ ℂ^{rest}`, addressed by reading (`get`) and overwriting (`set`)
the `W`-coordinate of a basis label. -/
structure Lens (X W : Type*) where
  get : X → W
  set : X → W → X

/-- Prepare `|w⟩⟨w|` in the subsystem `L`: `ρ ↦ |w⟩⟨w| ⊗ tr_L ρ`. -/
def prepK (L : Lens X W) (w : W) (ρ : Kernel X) : Kernel X :=
  fun x y => if L.get x = w ∧ L.get y = w then ∑' u, ρ (L.set x u) (L.set y u) else 0

/-- `MOVE` on `H_p ⊗ H_q` (Definition 6, Step 11 and footnote 11): `ρ ↦ |ε⟩⟨ε| ⊗ tr₂ ρ`, i.e.
the second subsystem is prepared in `|ε⟩` and the subsystems are swapped. Afterwards `p` holds `ε`
and `q` holds the former content of `p`. -/
def moveK (Lp Lq : Lens X W) (ε : W) (ρ : Kernel X) : Kernel X :=
  fun x y =>
    if Lp.get x = ε ∧ Lp.get y = ε then
      ∑' u, ρ (Lq.set (Lp.set x (Lq.get x)) u) (Lq.set (Lp.set y (Lq.get y)) u)
    else 0

/-- `ρ ↦ V ρ V†` for `V |a⟩ = |T a⟩` (a basis map; an isometry when `T` is injective on the
support of `ρ`). -/
def mapK (T : X → X) (ρ : Kernel X) : Kernel X :=
  fun x y => ∑' a, ∑' b, if T a = x ∧ T b = y then ρ a b else 0

end QSimSec


