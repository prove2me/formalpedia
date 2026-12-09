-- Prove2me | Definitions.hex_bd.hex_66.Def_AdvFTQC_Main_GateSet
-- name    : AdvFTQC_Main_GateSet
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T09:00:45.237699+00:00
-- url     : https://prove2.me/theorems/bd664a57-64b6-50c8-bce4-b739dab30a87
-- title:
--   The gate set $\{H_*,X_*,Z_*,CX_*,CCX_*,\mathrm{Init}_*,CF_*\}$ and "the circuit $\mathcal Q$ uses gate set $G$"
-- statement:
--   * A **gate** of a circuit on the qudits $N$ with postselection coordinates $M$ is one of $H$, $H^\dagger$, $X^a$, $Z^a$ (on one qudit), $CX^a$ (control, target), $CCX^a$ (two controls, target), $\mathrm{Init}_X$, $\mathrm{Init}_Z$ (on one qudit), or a classical function gate $CF_{X,f}$, $CF_{Z,f}$ for $f:\mathbb F_q^{m_1}\to\mathbb F_q^{m_2}$ on an ordered list of $m=\max\{m_1,m_2\}$ distinct qudits together with its block of postselection coordinates $\mathbb F_q^m\hookrightarrow M$ (Definition 3.13, pp. 23-24).
--   * Its superoperator in the $\zeta$-postselected circuit is $\rho\mapsto U\rho U^\dagger$ for a unitary gate, $\mathrm{Init}_\alpha$, or the $\zeta_i$-postselected $CF^{\zeta_i}_{\alpha,f}$, where $\zeta_i$ is the restriction of $\zeta\in\mathbb C^M$ to the gate's block, tensored with the identity on the other qudits.
--   * The gate set $\{CX_*,\mathrm{Init}_*,CF_*\}$ consists of all $CX^a$, $\mathrm{Init}_X$, $\mathrm{Init}_Z$ and all $CF_{X,f}$, $CF_{Z,f}$.
--   * **$\mathcal Q$ uses gate set $G$** (Definition 3.18, p. 26): every time step of $\mathcal Q[\zeta]$ is the product of gates of $G$ acting on pairwise disjoint sets of qudits (the $i$-th $CF_*$ gate $\zeta_i$-postselected), and the postselection blocks of all $CF_*$ gates of $\mathcal Q$ partition $M=\bigsqcup_i\mathbb F_q^{m_i}$. $\mathcal Q$ uses time $T$ (its number of steps) and space $|N|$.
--
--   **Formalization Note** Qudits on which no gate of a time step acts are idle (the identity); the paper's circuits leave qudits idle (e.g. the data qudits during the initialization step of Algorithm 1). `placeSup e O` is $O\otimes I_{N\setminus e(X)}$, defined through the Liouville matrix. A time step is the composition of its gates in list order; since they act on disjoint qudits the order does not matter. `α = true` denotes the basis $X$.
--
--   This definition item repeats `AdvFTQC.ErrorCorrection.GateSet` of mission III (a draft) declaration for declaration, under the same short names, because drafts cannot import drafts; the consolidation step is expected to merge the copies.
--
--   Mission VI copy: mission VI's item repeats `AdvFTQC.LargeAlphabet.GateSet` of mission V (a draft) declaration for declaration, under the same short names, because drafts cannot import drafts; the consolidation step is expected to merge the copies.
--
--   Mission VII copy: this definition item repeats `AdvFTQC.AlphabetReduction.GateSet` of mission VI (a draft) declaration for declaration, under the same short names, because drafts cannot import drafts; the consolidation step is expected to merge the copies.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Definition 3.13, pp. 23-24; Definition 3.18, p. 26

import Mathlib
import Definitions.hex_72.hex_91.Def_AdvFTQC_Main_Circuits

open scoped BigOperators Matrix

namespace AdvFTQC.Main

/-!
# The gate set `G = {H*, X*, Z*, CX*, CCX*, Init*, CF*}` and "Q uses gate set G"

Mission VII copy: this module repeats `AdvFTQC.AlphabetReduction`
(`Definitions.Def_AdvFTQC_AlphabetReduction_GateSet`, mission VI) declaration for declaration, under the
same short names: mission VI is a draft and drafts cannot import drafts. Mission VI in turn copies
mission V (`AdvFTQC.LargeAlphabet`).

This module repeats `AdvFTQC.ErrorCorrection` (`Definitions.Def_AdvFTQC_ErrorCorrection_GateSet`,
mission III) declaration for declaration, under the same short names: mission III is a draft and
drafts cannot import drafts.

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2: Definition 3.13 (gates and the `*` notation, pp. 23-24) and
Definition 3.18 ("Q uses a gate set G", "uses time T", "uses space N", postselections; p. 26).

**Formalization Note.**
* A gate of the circuit is a gate of `G` together with the qudits of `N` it acts on, given by an
  embedding `Fin k ↪ N` (the order of the `k` qudits matters: control before target for `CX`,
  `CCX`; the `m` qudits `x_1, …, x_m` of a `CF` gate). A `CF*` gate also carries its block of
  postselection coordinates, an embedding `F^m ↪ M` into the postselection coordinates `M` of the
  circuit: the paper's `M = ⊔_i F_q^{m_i}` (Definition 3.18) is `M` together with these blocks,
  which are required to partition `M`.
* `placeSup e O` is `O ⊗ I_{N \ e(X)}`: the superoperator `O` on the qudits `e(X)` and the identity
  on the other qudits of `N`, through the Liouville matrix.
* `Q` uses gate set `G` (Definition 3.18): every time step `Q[ζ]_t` is the product of the gates of
  a list of gates in `G` on pairwise disjoint sets of qudits, the `i`-th `CF*` gate being replaced
  by its `ζ_i`-postselected version, where `ζ_i` is the restriction of `ζ ∈ C^M` to the block of
  that gate. Qudits on which no gate of the layer acts are idle (the identity), as in the paper's
  circuits (e.g. data qudits during the initialization step of Algorithm 1).
* "`Q` uses time `T`" is the length `T` of `Q`; "space `|N|`" is `Fintype.card N`.
-/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Placement

variable {X N : Type} [Fintype X] [DecidableEq X] [Fintype N] [DecidableEq N]

open Classical in
/-- `O ⊗ I_{N \ e(X)}`: the superoperator `O` acting on the qudits `e(X) ⊆ N` and the identity on
the remaining qudits, through its Liouville matrix
`((y, y'), (x, x')) ↦ O(|x∘e⟩⟨x'∘e|)_{y∘e, y'∘e} · [y = x, y' = x' off e(X)]`. -/
noncomputable def placeSup (e : X ↪ N) (O : AdvFTQC.Gadgets.SupOp F X X) : AdvFTQC.Gadgets.SupOp F N N :=
  AdvFTQC.Gadgets.ofLiouville fun yy xx =>
    AdvFTQC.Gadgets.liouville O (yy.1 ∘ e, yy.2 ∘ e) (xx.1 ∘ e, xx.2 ∘ e) *
      (if ∀ v, v ∉ Set.range e → yy.1 v = xx.1 v ∧ yy.2 v = xx.2 v then 1 else 0)

end Placement

/-- The single qudit `v`, as an embedding of the one-qudit index type `Unit`. -/
def unitEmb {N : Type} (v : N) : Unit ↪ N :=
  ⟨fun _ => v, fun a b _ => Subsingleton.elim a b⟩

variable (F)

/-- A gate of `G = {H*, X*, Z*, CX*, CCX*, Init*, CF*}` (Definition 3.13, pp. 23-24) placed on the
qudits `N` of a circuit with postselection coordinates `M`:
* `had b v`: `H` (`b = false`) or `H†` (`b = true`) on qudit `v`;
* `pauliX a v`, `pauliZ a v`: `X^a`, `Z^a` on qudit `v`;
* `cx a e`: `CX^a` with control `e 0` and target `e 1`;
* `ccx a e`: `CCX^a` with controls `e 0`, `e 1` and target `e 2`;
* `init α v`: `Init_X` (`α = true`) or `Init_Z` (`α = false`) on qudit `v`;
* `cf α m₁ m₂ f e b`: the classical function gate `CF_{X,f}` (`α = true`) or `CF_{Z,f}`
  (`α = false`) for `f : F^{m₁} → F^{m₂}` on the `m = max{m₁, m₂}` qudits `e 0, …, e (m-1)`,
  with postselection block `b : F^m ↪ M`. -/
inductive Gate (N M : Type) : Type
  | had (dagger : Bool) (v : N)
  | pauliX (a : F) (v : N)
  | pauliZ (a : F) (v : N)
  | cx (a : F) (e : Fin 2 ↪ N)
  | ccx (a : F) (e : Fin 3 ↪ N)
  | init (α : Bool) (v : N)
  | cf (α : Bool) (m₁ m₂ : ℕ) (f : (Fin m₁ → F) → (Fin m₂ → F)) (e : Fin (max m₁ m₂) ↪ N)
      (b : (Fin (max m₁ m₂) → F) ↪ M)

variable {F}

namespace Gate

variable {N M : Type}

/-- The qudits a gate acts on. -/
def qudits : Gate F N M → Finset N
  | had _ v => {v}
  | pauliX _ v => {v}
  | pauliZ _ v => {v}
  | cx _ e => Finset.univ.map e
  | ccx _ e => Finset.univ.map e
  | init _ v => {v}
  | cf _ _ _ _ e _ => Finset.univ.map e

/-- The postselection coordinates of a gate: the block `b(F^m) ⊆ M` of a `CF*` gate, `∅` for the
other gates. -/
def postCoords : Gate F N M → Set M
  | cf _ _ _ _ _ b => Set.range b
  | _ => ∅

variable [Fintype N] [DecidableEq N]

/-- The superoperator of a gate in the `ζ`-postselected circuit (Definitions 3.13, 3.18): a unitary
gate `U` acts as `ρ ↦ U ρ U†`, `Init_α` as in Definition 3.13, and a `CF*` gate with block `b` is
replaced by its `(ζ ∘ b)`-postselected version; all tensored with the identity on the other qudits. -/
noncomputable def sup (ζ : M → ℂ) : Gate F N M → AdvFTQC.Gadgets.SupOp F N N
  | had false v => placeSup (unitEmb v) (AdvFTQC.Gadgets.sandwich AdvFTQC.Gadgets.hadamard (AdvFTQC.Gadgets.hadamard)ᴴ)
  | had true v => placeSup (unitEmb v) (AdvFTQC.Gadgets.sandwich (AdvFTQC.Gadgets.hadamard)ᴴ AdvFTQC.Gadgets.hadamard)
  | pauliX a v => placeSup (unitEmb v) (AdvFTQC.Gadgets.sandwich (AdvFTQC.Gadgets.gateX a) (AdvFTQC.Gadgets.gateX a)ᴴ)
  | pauliZ a v => placeSup (unitEmb v) (AdvFTQC.Gadgets.sandwich (AdvFTQC.Gadgets.gateZ a) (AdvFTQC.Gadgets.gateZ a)ᴴ)
  | cx a e => placeSup e (AdvFTQC.Gadgets.sandwich (AdvFTQC.Gadgets.gateCX a) (AdvFTQC.Gadgets.gateCX a)ᴴ)
  | ccx a e => placeSup e (AdvFTQC.Gadgets.sandwich (AdvFTQC.Gadgets.gateCCX a) (AdvFTQC.Gadgets.gateCCX a)ᴴ)
  | init true v => placeSup (unitEmb v) (AdvFTQC.Gadgets.initX Unit)
  | init false v => placeSup (unitEmb v) (AdvFTQC.Gadgets.initZ Unit)
  | cf true _ _ f e b => placeSup e (AdvFTQC.Gadgets.gateCFX f (ζ ∘ b))
  | cf false _ _ f e b => placeSup e (AdvFTQC.Gadgets.gateCFZ f (ζ ∘ b))

end Gate

/-- The gate set `{CX*, Init*, CF*}` (Lemmas 5.2, 5.4, 5.18): `CX^a` for every `a ∈ F_q`, `Init_X`,
`Init_Z`, and every classical function gate `CF_{X,f}`, `CF_{Z,f}`. -/
def IsCXInitCF {N M : Type} : Gate F N M → Prop
  | Gate.cx _ _ => True
  | Gate.init _ _ => True
  | Gate.cf _ _ _ _ _ _ => True
  | _ => False

/-- The superoperator of one time step: the product of the gates of a list (acting on pairwise
disjoint qudits, so that the order does not matter), with postselection `ζ`. -/
noncomputable def layerSup {N M : Type} [Fintype N] [DecidableEq N] (gs : List (Gate F N M))
    (ζ : M → ℂ) : AdvFTQC.Gadgets.SupOp F N N :=
  gs.foldr (fun g acc => g.sup ζ ∘ₗ acc) LinearMap.id

namespace Circuit

variable {N I O M : Type} {T : ℕ} [Fintype N] [DecidableEq N]

/-- **`Q` uses the gate set `G`** (Definition 3.18, p. 26): there are lists of gates of `G`, one per
time step, each acting on pairwise disjoint sets of qudits, such that for every postselection `ζ`
the `t`-th step of `Q[ζ]` is the product of the gates of the `t`-th list (the `i`-th `CF*` gate
`ζ_i`-postselected), and the postselection blocks of the `CF*` gates of `Q` partition the
postselection coordinates `M` (`M = ⊔_i F_q^{m_i}`). -/
def UsesGateSet (Q : Circuit F N I O M T) (G : Gate F N M → Prop) : Prop :=
  ∃ layers : Fin T → List (Gate F N M),
    (∀ t, ∀ g ∈ layers t, G g) ∧
    (∀ t, (layers t).Pairwise fun g h => Disjoint g.qudits h.qudits) ∧
    (∀ t ζ, Q.step t ζ = layerSup (layers t) ζ) ∧
    ∀ x : M, ∃! p : Σ t : Fin T, Fin (layers t).length, x ∈ ((layers p.1).get p.2).postCoords

end Circuit

end AdvFTQC.Main


