-- Prove2me | Definitions.hex_f0.hex_86.Def_WeldedTreeHard_PermOracle
-- name    : WeldedTreeHard_PermOracle
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:28.947667+00:00
-- url     : https://prove2.me/theorems/f0868f60-37cc-5fe7-9da4-0c63253320de
-- title:
--   Permutation oracles over a finite set: injective databases, cpO with answer map g, purified realizations, and pC with a general superposition set
-- statement:
--   For a finite set $S$:
--   - $\mathcal I_S$ = partial injections $S\rightharpoonup S$ (`InjS S = PEquiv S S`), $|I|$, $I[x\to y]$ (record added when $x\notin\mathrm{Dom}(I)$, $y\notin\mathrm{Im}(I)$).
--   - $|+_{x,I}\rangle=(|S|-|I|)^{-1/2}\sum_{y\in S\setminus\mathrm{Im}(I)}|I[x\to y]\rangle$, $pC_x=\bigoplus_{I:x\notin\mathrm{Dom}(I)}pCF(|+_{x,I}\rangle,|I\rangle)$.
--   - $P^g_x|z\rangle|I\rangle=|z\oplus g(I(x))\rangle|I\rangle$ if $x\in\mathrm{Dom}(I)$ (else identity), $F|I\rangle=|I^{-1}\rangle$, $cpO^{g,b}_x=pC_xP^g_xpC_x^\dagger$ ($b=0$) or $F\,pC_xP^g_xpC_x^\dagger F^\dagger$ ($b=1$), and $cpO_S=\sum_{b,x}|b,x\rangle\langle b,x|\otimes cpO^{g,b}_x$; $\Pi_{\le d}$.
--   - The standard oracle $O^g_\phi|b,x,z\rangle=|b,x,z\oplus g(\phi^{1-2b}(x))\rangle$.
--   - `IsPurifiedRealization l cmf r₀`: for every algorithm (any finite workspace, any number $T$ of forward/inverse queries, any answer maps $g_1,\dots,g_T$), $\mathrm{Tr}_R$ of its final state with $cmf(g_1),\dots,cmf(g_T)$ from $|0\rangle|r_0\rangle$ equals $\mathbb E_{\phi\sim\mathrm{Sym}(S)}\rho(|\psi_{\phi,T}\rangle)$ ((113)).
--   - For $\mathcal I_N$ and a choice of nonempty sets $\Omega(I)\subseteq[N]\setminus\mathrm{Im}(I)$ (p. 10): $|+_{x,I}\rangle$ over $\Omega(I)$, $pC_x$, $P^+_x=\sum_{I\in\mathcal I|x}|+_{x,I}\rangle\langle I|$, $P^-_x=(P^+_x)^\dagger$, $\Pi^\in_x$, $\Pi^\notin_x$.
--
--   **Formalization Note** The published `WeldedPath.cpO` is the case $S=[N]$ with binary answers; the general $S$ and $g$ are needed by Lemmas 2.9, A.1, A.2. Direct sums of blocks are written $1+\sum_I(pCF(\cdot,\cdot)-1)$ (the blocks are orthogonal).
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Section 2.1, pp. 6-7 and 10; Appendix A, (112), p. 50

import Mathlib
import Definitions.hex_66.hex_ea.Def_WeldedTreeHard_Basic

set_option autoImplicit false

/-!
# Permutation oracles over an arbitrary finite set, their compressed and purified versions

Section 2.1 and Appendix A of Miloschewsky and Podder, *Hardness of Pathfinding in a Welded Tree*,
arXiv:2609.20651v1, pp. 6–11 and 50–55. The published `WeldedPath.cpO` is the compressed
permutation oracle over `[s] = Fin s` with answers written as `d`-bit binary expansions; Lemmas 2.9,
A.1 and A.2 need it over an arbitrary finite nonempty set `S` ("`I_S` store partial injective maps
from `S` to `S`", p. 11) and with an arbitrary answer map `g : S → {0,1}^l` ((112), p. 50), so it
is defined here for a finite type `S`.
-/

namespace WeldedTreeHard

open WeldedPath WeldedPath.Supplement QAlgorithms

section General

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The injective databases `I_S` over a finite set `S`: partial injective maps `I : S → S ∪ {⊥}`
(arXiv:2609.20651v1, p. 6 for `S = [N]`, p. 11 for a general `S`). `I x = some y` says
`x ∈ Dom(I)` and `I(x) = y`; `I.symm` is `I^{-1}`; `⊥` (the bottom `PEquiv`) is the empty database
`|⊥⟩_I`. -/
abbrev InjS (S : Type) := PEquiv S S

/-- The finite type of injective databases over `S`. -/
noncomputable instance instFintypeInjS : Fintype (InjS S) :=
  Fintype.ofEquiv
    {p : (S → Option S) × (S → Option S) // ∀ a b, p.2 b = some a ↔ p.1 a = some b}
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun f => ⟨(f.toFun, f.invFun), f.inv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The size `|I| = |Dom(I)|` (p. 6). -/
def sizeS (I : InjS S) : ℕ := (Finset.univ.filter fun x => (I x).isSome).card

/-- `I[x → y]` for `x ∉ Dom(I)` and `y ∉ Im(I)` (p. 6): the record `x ↦ y` is added.

**Formalization Note.** Every use has `x ∉ Dom(I)` and `y ∉ Im(I)`, where the source's `I[x → y]`
adds the pair; outside these conditions this total function returns `I` (a value never used). -/
def addS (I : InjS S) (x y : S) : InjS S :=
  if hc : I x = none ∧ I.symm y = none then
    { toFun := fun u => if u = x then some y else I u
      invFun := fun v => if v = y then some x else I.symm v
      inv := by
        intro a b
        have key : ∀ a b, I.symm b = some a ↔ I a = some b := fun a b => I.inv a b
        show (if b = y then some x else I.symm b) = some a ↔
          (if a = x then some y else I a) = some b
        by_cases hb : b = y <;> by_cases ha : a = x
        · simp [hb, ha]
        · subst hb
          have hax : ¬ x = a := fun h => ha h.symm
          simp only [if_true, ha, if_false, Option.some.injEq, hax, false_iff]
          intro h
          have := (key a b).2 h
          rw [hc.2] at this
          exact absurd this (by simp)
        · subst ha
          have hby : ¬ y = b := fun h => hb h.symm
          simp only [hb, if_false, if_true, Option.some.injEq, hby, iff_false]
          intro h
          have := (key a b).1 h
          rw [hc.1] at this
          exact absurd this (by simp)
        · simp only [hb, ha, if_false]
          exact key a b }
  else I

/-- `|+_{x,I}⟩ = (|S| − |I|)^{-1/2} Σ_{y ∈ S \ Im(I)} |I[x → y]⟩` for `x ∉ Dom(I)` (p. 7). -/
noncomputable def plusS (I : InjS S) (x : S) : Hil (InjS S) :=
  ((Real.sqrt ((Fintype.card S - sizeS I : ℕ) : ℝ))⁻¹ : ℂ) •
    ∑ y ∈ Finset.univ.filter (fun y => I.symm y = none), WeldedPath.ket (addS I x y)

/-- The permutation compression operator `pC_x = ⨁_{I : x ∉ Dom(I)} pCF(|+_{x,I}⟩, |I⟩)|_{H_{x,I}}`
((1)–(3), p. 7). The blocks `H_{x,I}` are orthogonal and `pCF(|+_{x,I}⟩, |I⟩) − 1` is supported on
`H_{x,I}`, so the direct sum is `1 + Σ_I (pCF(|+_{x,I}⟩, |I⟩) − 1)`. -/
noncomputable def pCS (x : S) : Hil (InjS S) →L[ℂ] Hil (InjS S) :=
  1 + ∑ I ∈ Finset.univ.filter (fun I : InjS S => I x = none),
    (pCF (plusS I x) (WeldedPath.ket I) - 1)

/-- The XOR operator with `g` ((112), p. 50): `|z⟩_Y |I⟩ ↦ |z ⊕ g(I(x))⟩_Y |I⟩` if `x ∈ Dom(I)`, the
identity otherwise; `⊕` is bitwise XOR on `{0,1}^l`. The extended purified oracle `P` of p. 7 is the
case of `g` an encoding of `S` by bit strings. -/
noncomputable def xorG {l : ℕ} (g : S → Qubits l) (x : S) :
    Hil (Qubits l × InjS S) →L[ℂ] Hil (Qubits l × InjS S) :=
  basisMap fun p => match p.2 x with
    | some y => (p.1 + g y, p.2)
    | none => p

/-- The flip operator `F|I⟩ = |I^{-1}⟩` (p. 7). -/
noncomputable def flipS : Hil (InjS S) →L[ℂ] Hil (InjS S) :=
  basisMap fun I : InjS S => I.symm

/-- The compressed permutation query `cpO^{g,b}_{S,x}` ((5), p. 7, with the XOR (112) of p. 50):
`pC_x · P^g_x · pC_x†` for a forward query (`b = 0`, `false`) and `F · pC_x · P^g_x · pC_x† · F†` for an
inverse query (`b = 1`, `true`), on the answer register `Y = {0,1}^l` and the database `I_S`. -/
noncomputable def cpOg {l : ℕ} (g : S → Qubits l) (b : Bool) (x : S) :
    Hil (Qubits l × InjS S) →L[ℂ] Hil (Qubits l × InjS S) :=
  let pc : Hil (Qubits l × InjS S) →L[ℂ] Hil (Qubits l × InjS S) := opTensor 1 (pCS x)
  let core := pc.comp ((xorG g x).comp (ContinuousLinearMap.adjoint pc))
  let fl : Hil (Qubits l × InjS S) →L[ℂ] Hil (Qubits l × InjS S) := opTensor 1 flipS
  if b then fl.comp (core.comp (ContinuousLinearMap.adjoint fl)) else core

/-- The coherently controlled oracle `Σ_{b,x} |b, x⟩⟨b, x|_X ⊗ O^{b}_x` of a family of operators
`O^b_x` on `Y ⊗ R` (the form of `cpO_S` on p. 7 and of `cmfO^g_D`, `cmfO_S` on pp. 50 and 54). -/
noncomputable def ctrlQ {l : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (O : Bool → S → (Hil (Qubits l × R) →L[ℂ] Hil (Qubits l × R))) :
    Hil (((Bool × S) × Qubits l) × R) →L[ℂ] Hil (((Bool × S) × Qubits l) × R) :=
  ofBasis fun p => partImg (O p.1.1.1 p.1.1.2) (p.1.2, p.2) fun q => ((p.1.1, q.1), q.2)

/-- The compressed permutation oracle `cpO_S = Σ_{b,x} |b, x⟩⟨b, x|_X ⊗ cpO^{g,b}_{S,x}` with answer
map `g` (p. 7 and (112), p. 50), on `X ⊗ Y ⊗ I_S` with `X = {0,1} × S`. -/
noncomputable def cpOS {l : ℕ} (g : S → Qubits l) :
    Hil (((Bool × S) × Qubits l) × InjS S) →L[ℂ] Hil (((Bool × S) × Qubits l) × InjS S) :=
  ctrlQ (cpOg g)

/-- The projector `Π_{≤d,I_S} = Σ_{I : |I| ≤ d} |I⟩⟨I|` (p. 6). -/
noncomputable def projLeS (d : ℕ) : Hil (InjS S) →L[ℂ] Hil (InjS S) :=
  diagProj fun I : InjS S => sizeS I ≤ d

/-- The standard permutation oracle with answer map `g`, `O^g_ϕ |b, x, z⟩ = |b, x, z ⊕ g(ϕ^{1−2b}(x))⟩`
(p. 6 and p. 50): `b = 0` (`false`) queries `ϕ(x)`, `b = 1` (`true`) queries `ϕ^{-1}(x)`. -/
def permOracle {l : ℕ} (g : S → Qubits l) (ϕ : Equiv.Perm S) :
    Matrix ((Bool × S) × Qubits l) ((Bool × S) × Qubits l) ℂ :=
  xorOracle fun bx : Bool × S => g (if bx.1 then ϕ.symm bx.2 else ϕ bx.2)

/-- `cmf` is a purified realization of the uniformly random permutation oracle `O^g_ϕ`,
`ϕ ∼ Sym(S)`, with private register `R` initialized to `|r₀⟩` (Lemma 2.9, p. 11, and (113), p. 50):
for every algorithm `A` (any finite workspace `W`, any number `T` of forward or inverse queries) and
every sequence of answer maps `g_1, …, g_T`, tracing out `R` from the final state of `A` run with
`cmf(g_1), …, cmf(g_T)` from `|0⟩_A |r₀⟩_R` gives `E_{ϕ ∼ Sym(S)} ρ(|ψ_{ϕ,T}⟩)`, the expected pure state
of `A` run with `O^{g_1}_ϕ, …, O^{g_T}_ϕ`. -/
def IsPurifiedRealization {R : Type} [Fintype R] [DecidableEq R] (l : ℕ)
    (cmf : (S → Qubits l) →
      (Hil (((Bool × S) × Qubits l) × R) →L[ℂ] Hil (((Bool × S) × Qubits l) × R)))
    (r₀ : R) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (T : ℕ)
    (A : QueryAlg (Bool × S) (Qubits l) W T) (gs : Fin T → (S → Qubits l)),
    traceOut (finalSeqDb A (fun t => cmf (gs t)) r₀) =
      avgMat (Finset.univ : Finset (Equiv.Perm S))
        (fun ϕ => densityOf (finalSeq A (fun t => permOracle (gs t) ϕ)))

end General

section Omega

/-! ### The compression operator with a general superposition set (p. 10) -/

variable {N : ℕ}

/-- `|+_{x,I}⟩` with a general superposition set: the normalized uniform superposition over
`{|I[x → y]⟩ : y ∈ Ω(I)}` (arXiv:2609.20651v1, p. 10: "we also allow `pC_x` to use a normalized
uniform superposition over any nonempty set `Ω(I) ⊆ [N] \ Im(I)` in each block"). -/
noncomputable def plusOmega (Ω : InjDb N → Finset (Fin N)) (I : InjDb N) (x : Fin N) :
    Hil (InjDb N) :=
  ((Real.sqrt ((Ω I).card : ℝ))⁻¹ : ℂ) • ∑ y ∈ Ω I, WeldedPath.ket (I.addPair x y)

/-- `pC_x` with superposition sets `Ω` (p. 10): `⨁_{I : x ∉ Dom(I)} pCF(|+_{x,I}⟩, |I⟩)`, written
`1 + Σ_{I : x ∉ Dom(I)} (pCF(|+_{x,I}⟩, |I⟩) − 1)`; with `Ω(I) = [N] \ Im(I)` it is the published
`WeldedPath.pC`. -/
noncomputable def pCOmega (Ω : InjDb N → Finset (Fin N)) (x : Fin N) :
    Hil (InjDb N) →L[ℂ] Hil (InjDb N) :=
  1 + ∑ I ∈ Finset.univ.filter (fun I : InjDb N => I x = none),
    (pCF (plusOmega Ω I x) (WeldedPath.ket I) - 1)

/-- The insertion operator `P^+_x = Σ_{I ∈ I|x} |+_{x,I}⟩⟨I|` (p. 10), `I|x = {I : x ∉ Dom(I)}`. -/
noncomputable def insPlus (Ω : InjDb N → Finset (Fin N)) (x : Fin N) :
    Hil (InjDb N) →L[ℂ] Hil (InjDb N) :=
  ∑ I ∈ Finset.univ.filter (fun I : InjDb N => I x = none),
    ketBra (plusOmega Ω I x) (WeldedPath.ket I)

/-- `P^−_x := (P^+_x)†` (p. 10). -/
noncomputable def insMinus (Ω : InjDb N → Finset (Fin N)) (x : Fin N) :
    Hil (InjDb N) →L[ℂ] Hil (InjDb N) :=
  ContinuousLinearMap.adjoint (insPlus Ω x)

/-- `Π^∈_x = Σ_{I : x ∈ Dom(I)} |I⟩⟨I|` (p. 10). -/
noncomputable def projIn (x : Fin N) : Hil (InjDb N) →L[ℂ] Hil (InjDb N) :=
  diagProj fun I : InjDb N => (I x).isSome

/-- `Π^∉_x = Σ_{I : x ∉ Dom(I)} |I⟩⟨I| = 1 − Π^∈_x` (p. 10). -/
noncomputable def projNotIn (x : Fin N) : Hil (InjDb N) →L[ℂ] Hil (InjDb N) :=
  diagProj fun I : InjDb N => I x = none

end Omega

end WeldedTreeHard


