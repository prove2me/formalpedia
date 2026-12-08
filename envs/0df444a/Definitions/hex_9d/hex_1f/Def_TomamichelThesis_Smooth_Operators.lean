-- Prove2me | Definitions.hex_9d.hex_1f.Def_TomamichelThesis_Smooth_Operators
-- name    : TomamichelThesis_Smooth_Operators
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:38.743862+00:00
-- url     : https://prove2.me/theorems/9d1ff933-ed00-560d-9686-4fad1f22afe3
-- title:
--   Sub-normalized and normalized states, trace norm, isometries, Kraus CPMs (trace non-increasing, trace preserving, sub-unital), the generalized fidelity and the purified distance
-- statement:
--   A finite-dimensional Hilbert space $\mathcal H_A$ is $\mathbb C^a$ for a finite index type $a$; a multipartite operator is a matrix indexed by the product of the index types (Kronecker order). $X\le Y$ means $Y-X$ is positive semi-definite.
--
--   * **States** (p. 35): $\mathcal S_\le(\mathcal H)=\{\rho\ge0:0<\operatorname{tr}\rho\le1\}$ and $\mathcal S_=(\mathcal H)=\{\rho\ge0:\operatorname{tr}\rho=1\}$.
--   * $\sqrt A$ is the positive square root of $A\ge0$ (spectral calculus); $\|X\|_1=\operatorname{tr}\sqrt{X^\dagger X}$ is the trace norm.
--   * An **isometry** (embedding) $V:\mathcal H\to\mathcal H'$ satisfies $V^\dagger V=1$; the embedded operator is $V\rho V^\dagger$.
--   * **Generalized fidelity** (Definition 3.2, p. 48): $F(\rho,\tau)=\sup\|\sqrt{\bar\rho}\sqrt{\bar\tau}\|_1$ over all embeddings $V$ of $\mathcal H$ into finite-dimensional $\mathcal H'$ and all $\bar\rho,\bar\tau\in\mathcal S_=(\mathcal H')$ with $V^\dagger\bar\rho V=\rho$, $V^\dagger\bar\tau V=\tau$ (root fidelity, not squared).
--   * **Purified distance** (Definition 3.3, p. 49): $P(\rho,\tau)=\sqrt{1-F(\rho,\tau)^2}$.
--   * A **CPM** from $\mathcal H$ to $\mathcal H'$ is given by Kraus operators $\{E_k\}$: $E[X]=\sum_kE_kXE_k^\dagger$ (Lemma 2.3). It is **trace non-increasing** if $\operatorname{tr}E[M]\le\operatorname{tr}M$ for all $M\ge0$, **trace preserving** if $\operatorname{tr}E[M]=\operatorname{tr}M$ for all $M$, and **sub-unital** if $E[1]\le1$ (Table 4.1 vi).
--   * The product CPM $E\otimes F\otimes G$ on $\mathcal H_A\otimes\mathcal H_B\otimes\mathcal H_C$ (Kraus operators $E_k\otimes F_l\otimes G_m$) is $\mathcal G\circ\mathcal F\circ\mathcal E$ with each map acting on its own system.
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Section 2.1 (pp. 31–33), Section 2.2.1 (p. 35), Definition 3.2 (p. 48), Definition 3.3 (p. 49), Table 4.1 vi (p. 66)

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_dd.hex_1e.Def_TomamichelThesis_MinMax_Operators
import Definitions.hex_51.hex_f9.Def_TomamichelThesis_PurDist_IsSubNormalized

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.Smooth

/-!
# States, Kraus CPMs, isometries, the generalized fidelity and the purified distance

M. Tomamichel, *A Framework for Non-Asymptotic Quantum Information Theory*, arXiv:1203.2142v2,
Section 2.1 (pp. 31–33), Section 2.2.1 (p. 35), Definition 3.2 (p. 48), Definition 3.3 (p. 49),
Table 4.1 vi (p. 66).

* A finite-dimensional Hilbert space `H_A` is `ℂ^a` for a finite index type `a`; operators on it
  are `Matrix a a ℂ`. A bipartite operator on `H_A ⊗ H_B` is indexed by `a × b` (Mathlib's
  Kronecker convention `⊗ₖ`). The partial traces are the published `WildeQIT.partialTraceRight`
  (`tr_B`) and `WildeQIT.partialTraceLeft` (`tr_A`).
* The operator inequality `X ≤ Y` is `(Y - X).PosSemidef`.
* A completely positive map (CPM, Definition 2.2) from `H` to `H'` is given by a finite family of
  Kraus operators `E : κ → Matrix n' n ℂ`, `E[X] = ∑ₖ Eₖ X Eₖ†` (Lemma 2.3: every CPM has such a
  representation and every such map is a CPM).
-/

/-- The image `V ρ V†` of an operator under a linear map `V : H → H′` (for an isometry `V`, the
embedded state). -/
def conjBy {n n' : Type} [Fintype n] (V : Matrix n' n ℂ) (ρ : Matrix n n ℂ) : Matrix n' n' ℂ :=
  V * ρ * Vᴴ

/-- **Definition 3.2** (p. 48, Eq. (3.5)): the generalized fidelity
`F(ρ, τ) := sup_{H′} sup_{ρ̄, τ̄ ∈ S=(H′)} ‖√ρ̄ √τ̄‖₁`, the supremum taken over all embeddings
`V : H → H′` (`V† V = 1`) and all normalized `ρ̄, τ̄` on `H′` with `V† ρ̄ V = ρ` and
`V† τ̄ V = τ`. `H′ = ℂ^k` ranges over all finite index types `k`. This is the root (unsquared)
fidelity. -/
noncomputable def genFidelity {n : Type} [Fintype n] [DecidableEq n] (ρ τ : Matrix n n ℂ) : ℝ :=
  sSup {f : ℝ | ∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (V : Matrix k n ℂ)
    (ρb τb : Matrix k k ℂ), TomamichelThesis.MinMax.IsIsometry V ∧ TomamichelThesis.PurDist.IsNormalized ρb ∧ TomamichelThesis.PurDist.IsNormalized τb ∧
      Vᴴ * ρb * V = ρ ∧ Vᴴ * τb * V = τ ∧ f = TomamichelThesis.MinMax.traceNorm (TomamichelThesis.MinMax.msqrt ρb * TomamichelThesis.MinMax.msqrt τb)}

/-- **Definition 3.3** (p. 49): the purified distance `P(ρ, τ) := √(1 − F(ρ, τ)²)`. -/
noncomputable def purifiedDist {n : Type} [Fintype n] [DecidableEq n] (ρ τ : Matrix n n ℂ) : ℝ :=
  Real.sqrt (1 - genFidelity ρ τ ^ 2)

/-- Trace preserving (p. 32): `tr E[M] = tr M` for all `M ∈ L(H)`. -/
def IsTracePreserving {n n' κ : Type} [Fintype n] [Fintype n'] [Fintype κ]
    (E : κ → Matrix n' n ℂ) : Prop :=
  ∀ M : Matrix n n ℂ, (TomamichelThesis.MinMax.krausMap E M).trace = M.trace

/-- The product CPM `E ⊗ F ⊗ G` from `H_A ⊗ H_B ⊗ H_C` (index `(a × b) × c`) to
`H_{A′} ⊗ H_{B′} ⊗ H_{C′}`, i.e. `G ∘ F ∘ E` with each map acting on its own factor; its Kraus
operators are `Eₖ ⊗ F_l ⊗ G_m`. -/
def tripleKraus {a b c a' b' c' κE κF κG : Type} (E : κE → Matrix a' a ℂ)
    (F : κF → Matrix b' b ℂ) (G : κG → Matrix c' c ℂ) :
    κE × κF × κG → Matrix ((a' × b') × c') ((a × b) × c) ℂ :=
  fun k => (E k.1 ⊗ₖ F k.2.1) ⊗ₖ G k.2.2

end TomamichelThesis.Smooth


