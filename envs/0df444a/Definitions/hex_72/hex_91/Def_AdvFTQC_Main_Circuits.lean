-- Prove2me | Definitions.hex_72.hex_91.Def_AdvFTQC_Main_Circuits
-- name    : AdvFTQC_Main_Circuits
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T09:00:16.614023+00:00
-- url     : https://prove2.me/theorems/7291d007-9565-5c02-82af-960af9a3c346
-- title:
--   Quantum circuits, postselections, faults, $\mathcal E$-avoiding faults and extended faults
-- statement:
--   * **Quantum circuit** (Definition 3.18): $\mathcal Q=(Q_1,\dots,Q_T;N_{\rm in},N_{\rm out})$ on qudits $N$, superoperators $Q_t$ on $N$, with $Q_1$ applying $\mathrm{Init}_X$ or $\mathrm{Init}_Z$ to every qudit of $N\setminus N_{\rm in}$; $\mathcal Q(\rho)=\mathrm{tr}_{N\setminus N_{\rm out}}(Q_T\circ\dots\circ Q_1)(\rho\otimes\rho')$.
--   * A **fault** is $\mathcal F=(F_1,\dots,F_T)$, superoperators on $N$; Pauli if each $F_t$ is a Pauli superoperator; $\mathrm{supp}(\mathcal F)=\bigsqcup_t\mathrm{supp}(F_t)\subseteq N\times[T]$; $\mathcal Q[\mathcal F]=(Q_1,F_1,\dots,Q_T,F_T;N_{\rm in},N_{\rm out})$.
--   * A **postselection** is $\zeta\in\mathbb C^M$; $\mathcal Q[\zeta]$ replaces each $CF_*$ gate by its postselected version; $\mathcal Q[\mathcal F,\zeta]=(\mathcal Q[\zeta])[\mathcal F]$.
--   * **$\mathcal E$-avoiding fault** (Definition 3.21): each $F_t=\sum_i\alpha_{t,i}F_{t,i}$ with Pauli $F_{t,i}$ such that every Pauli fault $(F_{1,i_1},\dots,F_{T,i_T})$ has $\mathcal E$-avoiding support.
--   * **Extended fault** (Definition 3.29): $F_t$ act on $N\sqcup A$ for an ancilla set $A$; $\mathrm{supp}(\mathcal F)=\bigsqcup_t(\mathrm{supp}(F_t)\cap N)$, $\mathcal E$-avoiding if this support is; $\mathcal Q[\mathcal F]=(Q_1\otimes\mathrm{Init}_Z^{\otimes A},F_1,Q_2\otimes I_A,F_2,\dots,Q_T\otimes I_A,F_T)$.
--
--   **Formalization Note** The identifications $N_{\rm in}\cong I$, $N_{\rm out}\cong O$ (Definition 3.27) are embeddings into $N$. A circuit stores each time step as a function of the postselection $\zeta\in\mathbb C^M$ ($M$ a finite type), $\mathcal Q[\zeta]_t$; a circuit built from $CF_*$ gates is the instance in which $\zeta$ enters through those gates, and the unpostselected circuit is $\zeta=\vec1$. Well-formedness: $T\ge1$ and, for every $\zeta$, $\mathcal Q[\zeta]_1=Q'\otimes\bigotimes_{v\notin N_{\rm in}}\mathrm{Init}_{\alpha_v}$ (tested on product operators). The density operator $\rho'$ is $|0\rangle\langle0|$; $\mathcal Q[\mathcal F,\zeta]\otimes I_L$ is `corruptedRun`. Time steps are `Fin T`, $Q_1$ being step $0$.
--
--   This definition item repeats `AdvFTQC.Gadgets.Circuits` of mission I (a draft) declaration for declaration, under the same short names (as does mission III's `AdvFTQC.ErrorCorrection.Circuits`), because drafts cannot import drafts; the consolidation step is expected to merge the two copies.
--
--   Mission VI copy: mission VI's item repeats `AdvFTQC.LargeAlphabet.Circuits` of mission V (a draft) declaration for declaration, under the same short names, because drafts cannot import drafts; the consolidation step is expected to merge the copies.
--
--   Mission VII copy: this definition item repeats `AdvFTQC.AlphabetReduction.Circuits` of mission VI (a draft) declaration for declaration, under the same short names, because drafts cannot import drafts; the consolidation step is expected to merge the copies.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Definition 3.18, p. 26; Definition 3.21, p. 27; Definition 3.29, p. 30

import Mathlib
import Definitions.hex_04.hex_88.Def_AdvFTQC_Main_Codes

open scoped BigOperators Matrix

namespace AdvFTQC.Main

/-!
# Quantum circuits, faults, postselections and extended faults

Mission VII copy: this module repeats `AdvFTQC.AlphabetReduction`
(`Definitions.Def_AdvFTQC_AlphabetReduction_Circuits`, mission VI) declaration for declaration, under the
same short names: mission VI is a draft and drafts cannot import drafts. Mission VI in turn copies
mission V (`AdvFTQC.LargeAlphabet`).

This module repeats `AdvFTQC.Gadgets` (`Definitions.Def_AdvFTQC_Gadgets_Circuits`, mission I) declaration
for declaration, under the same short names: mission I is a draft and drafts cannot import drafts.

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2: Definition 3.18 (p. 26), Definition 3.21 (E-avoiding faults, p. 27),
Definition 3.29 (p. 30).

**Formalization Note.**
* A circuit `Q = (Q_1, …, Q_T; N_in, N_out)` on the qudits `N` carries the identifications
  `N_in ≅ I`, `N_out ≅ O` of Definition 3.27 as embeddings `I ↪ N`, `O ↪ N` (the codes of a
  gadget live on `I` and `O`). Time steps are `Fin T` (`Q_1` is step `0`).
* Postselection: the coordinates of a postselection vector `ζ ∈ C^M`
  (`M = ⊔_i F_q^{m_i}`, one block per `CF_*` gate) form a finite type `M`, and the circuit stores
  each time step as a function of `ζ`: `Q[ζ]_t = step t ζ`. In the paper `Q[ζ]` replaces the `i`-th
  `CF_*` gate by its `ζ_i`-postselected version; any such circuit is an instance, and the
  unpostselected circuit is `ζ = 1⃗`.
* The requirement of Definition 3.18 that `Q_1` applies `Init_X` or `Init_Z` to every qudit of
  `N \ N_in` is `Q[ζ]_1 = Q' ⊗ ⊗_{v ∉ N_in} Init_{α_v}` for every `ζ` (stated on product
  operators, which span), together with `T ≥ 1` (the circuit has a first step `Q_1`).
* `Q(ρ) = tr_{N \ N_out}((Q_T ∘ ⋯ ∘ Q_1)(ρ ⊗ ρ'))` with the density operator `ρ' = |0⟩⟨0|` on
  `N \ N_in` (its value does not matter for a well-formed circuit). `corruptedRun Q F ζ L` is
  `Q[F, ζ] ⊗ I_L`, `Q[F, ζ] = (Q[ζ])[F] = (Q_1[ζ], F_1, …, Q_T[ζ], F_T)`.
-/

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- A **quantum circuit** `Q = (Q_1, …, Q_T; N_in, N_out)` on the qudits `N`
(Definition 3.18, p. 26): input and output qudits `N_in ≅ I`, `N_out ≅ O`, postselection
coordinates `M`, and the superoperators `Q[ζ]_t` acting on `N` for every postselection `ζ ∈ C^M`. -/
structure Circuit (N I O M : Type) (T : ℕ) where
  /-- The input qudits `N_in ⊆ N`, labelled by `I`. -/
  inE : I ↪ N
  /-- The output qudits `N_out ⊆ N`, labelled by `O`. -/
  outE : O ↪ N
  /-- The time-`t` superoperator of the `ζ`-postselected circuit `Q[ζ]`. -/
  step : Fin T → (M → ℂ) → AdvFTQC.Gadgets.SupOp F N N

variable {F}

section Embeddings

variable {I N : Type} [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]

/-- `A ⊗ B` for an operator `A` on the qudits `N_in ≅ I` (embedded by `e`) and `B` on `N \ N_in`. -/
def joinOp (e : I ↪ N) (A : AdvFTQC.Gadgets.Op F I) (B : AdvFTQC.Gadgets.Op F {v // v ∉ Set.range e}) : AdvFTQC.Gadgets.Op F N :=
  Matrix.of fun y y' => A (y ∘ e) (y' ∘ e) * B (fun v => y v) (fun v => y' v)

open Classical in
/-- `Q_1` applies `Init_X` or `Init_Z` to every qudit of `N \ N_in` (Definition 3.18, p. 26):
`O = O' ⊗ ⊗_{v ∉ N_in} Init_{α_v}` for a superoperator `O'` on `N_in` and choices
`α_v ∈ {X, Z}` (`true` is `X`); `⊗_v Init_{α_v}(B) = tr(B) ⊗_v |ψ_{α_v}⟩⟨ψ_{α_v}|`. -/
def AppliesInit (O : AdvFTQC.Gadgets.SupOp F N N) (e : I ↪ N) : Prop :=
  ∃ (α : {v // v ∉ Set.range e} → Bool) (O' : AdvFTQC.Gadgets.SupOp F I I),
    ∀ (A : AdvFTQC.Gadgets.Op F I) (B : AdvFTQC.Gadgets.Op F {v // v ∉ Set.range e}),
      O (joinOp e A B) = joinOp e (O' A) (Matrix.trace B • AdvFTQC.Gadgets.initState α)

open Classical in
/-- `ρ ⊗ |0⟩⟨0|_{N \ N_in}`: an operator on `N_in ≅ I` placed on `N`, with the remaining qudits in
the state `|0⟩` (the density operator `ρ'` of Definition 3.18). -/
noncomputable def embedZero (e : I ↪ N) (σ : AdvFTQC.Gadgets.Op F I) : AdvFTQC.Gadgets.Op F N :=
  Matrix.of fun y y' => σ (y ∘ e) (y' ∘ e) *
    (if ∀ v, v ∉ Set.range e → y v = 0 ∧ y' v = 0 then 1 else 0)

open Classical in
/-- The partial trace `tr_{N \ N_out}` onto the qudits `N_out ≅ O` (embedded by `e`). -/
noncomputable def ptraceTo {O : Type} (e : O ↪ N) (X : AdvFTQC.Gadgets.Op F N) : AdvFTQC.Gadgets.Op F O :=
  Matrix.of fun a a' => ∑ y : N → F, ∑ y' : N → F,
    if y ∘ e = a ∧ y' ∘ e = a' ∧ ∀ v, v ∉ Set.range e → y v = y' v then X y y' else 0

end Embeddings

namespace Circuit

variable {N I O M : Type} {T : ℕ} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O]

/-- The circuit is **well formed** (Definition 3.18, p. 26): it has a first time step `Q_1`
(`T ≥ 1`), and for every postselection `ζ`, `Q[ζ]_1` applies `Init_X` or `Init_Z` to every qudit
in `N \ N_in`. -/
def IsWellFormed (Q : Circuit F N I O M T) : Prop :=
  ∃ h : 0 < T, ∀ ζ : M → ℂ, AppliesInit (Q.step ⟨0, h⟩ ζ) Q.inE

/-- The superoperator `Q[F, ζ] ⊗ I_L : C^{F^{N_in ⊔ L} × F^{N_in ⊔ L}} → C^{F^{N_out ⊔ L} × F^{N_out ⊔ L}}`
of the `F`-corrupted, `ζ`-postselected circuit, tensored with the identity on an external system
`L` (Definition 3.18, p. 26): `σ ↦ tr_{N \ N_out}((F_T ∘ Q[ζ]_T ∘ ⋯ ∘ F_1 ∘ Q[ζ]_1)(σ ⊗ ρ'))`.
`Q(ρ)` itself is `corruptedRun Q (fun _ => LinearMap.id) (fun _ => 1) Empty`, up to the empty
external system. -/
noncomputable def corruptedRun (Q : Circuit F N I O M T) (Fa : Fin T → AdvFTQC.Gadgets.SupOp F N N)
    (ζ : M → ℂ) (L : Type) [Fintype L] [DecidableEq L] (σ : AdvFTQC.Gadgets.Op F (I ⊕ L)) : AdvFTQC.Gadgets.Op F (O ⊕ L) :=
  ptraceTo (Q.outE.sumMap (Function.Embedding.refl L))
    ((List.finRange T).foldl (fun X t => AdvFTQC.Gadgets.tensorId (Fa t) L (AdvFTQC.Gadgets.tensorId (Q.step t ζ) L X))
      (embedZero (Q.inE.sumMap (Function.Embedding.refl L)) σ))

/-- The circuit `Q` with an ancilla register `A` (Definition 3.29, p. 30): steps
`Q_1 ⊗ Init_Z^{⊗A}, Q_2 ⊗ I_A, …, Q_T ⊗ I_A` on the qudits `N ⊔ A`, same inputs and outputs. The
`F`-corrupted circuit for an extended fault `F` is `(Q.withAncilla A)[F]`. -/
noncomputable def withAncilla (Q : Circuit F N I O M T) (A : Type) [Fintype A] [DecidableEq A] :
    Circuit F (N ⊕ A) I O M T where
  inE := Q.inE.trans Function.Embedding.inl
  outE := Q.outE.trans Function.Embedding.inl
  step t ζ := if t.val = 0 then AdvFTQC.Gadgets.supSum (Q.step t ζ) (AdvFTQC.Gadgets.initZ A) else AdvFTQC.Gadgets.supSum (Q.step t ζ) LinearMap.id

end Circuit

section Faults

variable {N : Type} [Fintype N] [DecidableEq N] {T : ℕ}

/-- The support `supp(F) = supp(F_1) ⊔ ⋯ ⊔ supp(F_T) ⊆ N × [T]` of a fault
`F = (F_1, …, F_T)` (Definition 3.18, p. 26). -/
noncomputable def faultSupp (Fa : Fin T → AdvFTQC.Gadgets.SupOp F N N) : Finset (N × Fin T) :=
  Finset.univ.filter fun p => p.1 ∈ AdvFTQC.Gadgets.supSupp (Fa p.2)

/-- `F` is a **Pauli fault**: every `F_t` is a Pauli superoperator (Definition 3.18, p. 26). -/
def IsPauliFault (Fa : Fin T → AdvFTQC.Gadgets.SupOp F N N) : Prop := ∀ t, AdvFTQC.Gadgets.IsPauliSup (Fa t)

/-- A fault `F = (F_1, …, F_T)` is **`E`-avoiding** (Definition 3.21, p. 27): each `F_t` is a
linear combination `Σ_i α_{t,i} F_{t,i}` of Pauli superoperators such that the Pauli fault
`(F_{1,i_1}, …, F_{T,i_T})` has `E`-avoiding support for every tuple `(i_1, …, i_T)`. -/
def IsAvoidingFault (E : Set (Finset (N × Fin T))) (Fa : Fin T → AdvFTQC.Gadgets.SupOp F N N) : Prop :=
  ∃ (m : Fin T → ℕ) (α : ∀ t, Fin (m t) → ℂ) (P : ∀ t, Fin (m t) → AdvFTQC.Gadgets.SupOp F N N),
    (∀ t i, AdvFTQC.Gadgets.IsPauliSup (P t i)) ∧ (∀ t, Fa t = ∑ i, α t i • P t i) ∧
    ∀ idx : ∀ t, Fin (m t), AdvFTQC.ErrorCorrection.IsAvoiding E (faultSupp fun t => P t (idx t))

/-- The support `supp(F) = (supp(F_1) ∩ N) ⊔ ⋯ ⊔ (supp(F_T) ∩ N) ⊆ N × [T]` of an **extended
fault** `F = (F_1, …, F_T)`, `F_t` acting on `N ⊔ A` (Definition 3.29, p. 30). An extended fault
is `E`-avoiding if this support is `E`-avoiding. -/
noncomputable def extFaultSupp {A : Type} [Fintype A] [DecidableEq A]
    (Fa : Fin T → AdvFTQC.Gadgets.SupOp F (N ⊕ A) (N ⊕ A)) : Finset (N × Fin T) :=
  Finset.univ.filter fun p => Sum.inl p.1 ∈ AdvFTQC.Gadgets.supSupp (Fa p.2)

end Faults

end AdvFTQC.Main


