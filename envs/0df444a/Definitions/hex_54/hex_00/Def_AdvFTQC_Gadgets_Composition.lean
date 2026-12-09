-- Prove2me | Definitions.hex_54.hex_00.Def_AdvFTQC_Gadgets_Composition
-- name    : AdvFTQC_Gadgets_Composition
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T06:40:53.356398+00:00
-- url     : https://prove2.me/theorems/5400a3d0-c50e-5b47-b02f-52a7ca73faed
-- title:
--   Sequential and parallel composition of circuits, bad-set families and logical operations
-- statement:
--   * **Lifting** (Lemma 3.31): a circuit $\mathcal Q^i$ on $N_i\subseteq N$ is viewed on $N$ by letting $Q^i_1$ apply $\mathrm{Init}_Z$ to all qudits in $N\setminus N_i$ and $Q^i_2,\dots,Q^i_{T_i}$ act as the identity there.
--   * **Sequential composition** $\mathcal Q^m\circ\dots\circ\mathcal Q^1=(Q^1_1,\dots,Q^1_{T_1},\dots,Q^m_1,\dots,Q^m_{T_m};N^1_{\rm in},N^m_{\rm out})$ on $N$, with bad sets $\bigsqcup_i\mathcal E^i_{\rm run}$ placed at the time steps of $\mathcal Q^i$, postselection $\zeta=(\zeta^1,\dots,\zeta^m)$, and $\bar{\mathcal O}_m\circ\dots\circ\bar{\mathcal O}_1=\{O_m\circ\dots\circ O_1:O_i\in\bar{\mathcal O}_i\}$.
--   * **Parallel composition** (Lemma 3.32) $\bigsqcup_i\mathcal Q^i$: the circuits run at the same time on disjoint qudit sets ($Q_t=\bigotimes_iQ^i_t$), with bad sets $\bigsqcup_i\mathcal E^i_{\rm run}\subseteq2^{(\bigsqcup_iN_i)\times[T]}$ and $\bigotimes_i\bar{\mathcal O}_i=\{\bigotimes_iO_i\}$.
--
--   **Formalization Note** For sequential composition the $m=n+1$ circuits are indexed by `Fin (n + 1)` (0-based); circuit $i$ acts on its own qudit type $V_i$, embedded in $N$ by $\iota_i$, with inputs labelled $B_i$ and outputs $B_{i+1}$. Time step $(i,s)$ of the composite is `finSigmaFinEquiv ⟨i, s⟩` in `Fin (Σ_i T_i)`, the order of concatenation. For parallel composition the index set is any finite type and the qudits, inputs, outputs and postselection coordinates are sigma types.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Section 3.4, Lemma 3.31, p. 31 and Lemma 3.32, p. 32

import Mathlib
import Definitions.hex_ad.hex_b8.Def_AdvFTQC_Gadgets_FaultTolerance

open scoped BigOperators Matrix

namespace AdvFTQC.Gadgets

/-!
# Sequential and parallel composition of circuits, bad-set families and logical operations

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2, Section 3.4 (Lemma 3.31, p. 31; Lemma 3.32, p. 32).

**Formalization Note.**
* Sequential composition of `m = n + 1` circuits `Q^0, …, Q^n` (the paper's `Q^1, …, Q^m`): circuit
  `i` acts on its own qudits `V i` (the paper's `N_i`), placed in the common qudit set `N` by an
  embedding `ι i : V i ↪ N`; its inputs and outputs are labelled by the boundary types `B i` and
  `B (i + 1)`. Each `Q^i` is viewed on `N` by letting `Q^i_1` apply `Init_Z` to `N \ N_i` and
  `Q^i_2, …, Q^i_{T_i}` act as the identity there (`Circuit.lift`). The composite runs the time
  steps of `Q^0, …, Q^n` in order: time step `(i, s)` is `finSigmaFinEquiv (i, s)` in
  `Fin (Σ_i T_i)`, and its postselection coordinates are `Σ i, M i`.
* Parallel composition `⊔_i Q^i` runs the circuits on the disjoint qudit sets `Σ i, N i`, the time-`t`
  superoperator being `⊗_i Q^i_t`. Index sets are finite types (`[m]` in the paper).
-/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Sequential

variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]

open Classical in
/-- `O ⊗ Init_Z^{⊗(N \ N_i)}` (if `first`) or `O ⊗ I_{N \ N_i}` (otherwise) for a superoperator `O`
on the qudits `V ≅ N_i ⊆ N` (embedded by `ι`), through its Liouville matrix. -/
noncomputable def liftStep (ι : V ↪ N) (first : Bool) (O : SupOp F V V) : SupOp F N N :=
  ofLiouville fun yy xx =>
    liouville O (yy.1 ∘ ι, yy.2 ∘ ι) (xx.1 ∘ ι, xx.2 ∘ ι) *
      (if first then
        (if (∀ v, v ∉ Set.range ι → yy.1 v = 0 ∧ yy.2 v = 0 ∧ xx.1 v = xx.2 v) then 1 else 0)
      else
        (if (∀ v, v ∉ Set.range ι → yy.1 v = xx.1 v ∧ yy.2 v = xx.2 v) then 1 else 0))

/-- The circuit `Q^i` on `V ≅ N_i` viewed as a circuit on `N ⊇ N_i` (Lemma 3.31, p. 31): `Q^i_1`
applies `Init_Z` to all qudits in `N \ N_i`, and `Q^i_2, …, Q^i_{T_i}` act as the identity there. -/
noncomputable def Circuit.lift {I O M : Type} {T : ℕ} (Q : Circuit F V I O M T) (ι : V ↪ N) :
    Circuit F N I O M T where
  inE := Q.inE.trans ι
  outE := Q.outE.trans ι
  step t ζ := liftStep ι (decide (t.val = 0)) (Q.step t ζ)

end Sequential

section SeqComp

variable {n : ℕ} {N : Type} [Fintype N] [DecidableEq N]
  {V : Fin (n + 1) → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {B : ℕ → Type} {M : Fin (n + 1) → Type} {T : Fin (n + 1) → ℕ}

/-- The **sequential composition** `Q^m ∘ ⋯ ∘ Q^1 = (Q^1_1, …, Q^1_{T_1}, …, Q^m_1, …, Q^m_{T_m};
N^1_in, N^m_out)` on the qudits `N` (Lemma 3.31, p. 31), for `m = n + 1` circuits indexed by
`Fin (n + 1)`, each viewed on `N` by `Circuit.lift`. -/
noncomputable def seqComp (ι : ∀ i, V i ↪ N)
    (Q : ∀ i : Fin (n + 1), Circuit F (V i) (B i) (B (i + 1)) (M i) (T i)) :
    Circuit F N (B 0) (B (n + 1)) (Σ i, M i) (∑ i, T i) where
  inE := ((Q ⟨0, Nat.succ_pos n⟩).lift (ι ⟨0, Nat.succ_pos n⟩)).inE
  outE := ((Q (Fin.last n)).lift (ι (Fin.last n))).outE
  step t ζ :=
    let p := finSigmaFinEquiv.symm t
    ((Q p.1).lift (ι p.1)).step p.2 (fun j => ζ ⟨p.1, j⟩)

/-- The bad sets `E_run = ⊔_i E^i_run` of the sequential composition (Lemma 3.31, p. 31): the bad
sets of `Q^i`, placed on `N × [Σ_j T_j]` at the time steps of `Q^i`. -/
def seqBad (ι : ∀ i, V i ↪ N) (Erun : ∀ i : Fin (n + 1), Set (Finset (V i × Fin (T i)))) :
    Set (Finset (N × Fin (∑ i, T i))) :=
  ⋃ i, (fun e => e.image fun p => (ι i p.1, finSigmaFinEquiv ⟨i, p.2⟩)) '' Erun i

end SeqComp

section Chain

/-- The composition `Ō_m ∘ ⋯ ∘ Ō_1 = {O_m ∘ ⋯ ∘ O_1 : O_i ∈ Ō_i}` of sets of superoperators
`Ō_i : K_i → K_{i+1}` (Lemma 3.31, p. 31), for `m = n + 1` sets indexed by `Fin (n + 1)`. -/
def chainComp {K : ℕ → Type} :
    (n : ℕ) → (∀ i : Fin (n + 1), Set (SupOp F (K i) (K (i + 1)))) → Set (SupOp F (K 0) (K (n + 1)))
  | 0, Ob => Ob ⟨0, Nat.succ_pos 0⟩
  | n + 1, Ob => {O | ∃ P ∈ chainComp n (fun i => Ob i.castSucc),
      ∃ R ∈ Ob (Fin.last (n + 1)), O = R ∘ₗ P}

end Chain

section Parallel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℕ}
  {N I O M : ι → Type} [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]

/-- The **parallel composition** `⊔_i Q^i` (Lemma 3.32, p. 32): the circuits `Q^i` run in parallel on
the disjoint qudit sets `Σ i, N i`, with time-`t` superoperator `⊗_i Q^i_t` and the postselection
`ζ = (ζ^i)_i`. -/
noncomputable def parComp (Q : ∀ i, Circuit F (N i) (I i) (O i) (M i) T) :
    Circuit F (Σ i, N i) (Σ i, I i) (Σ i, O i) (Σ i, M i) T where
  inE := Function.Embedding.sigmaMap (Function.Embedding.refl ι) fun i => (Q i).inE
  outE := Function.Embedding.sigmaMap (Function.Embedding.refl ι) fun i => (Q i).outE
  step t ζ := supPi fun i => (Q i).step t fun j => ζ ⟨i, j⟩

/-- The bad sets `E_run = ⊔_i E^i_run ⊆ 2^{(⊔_i N_i) × [T]}` of the parallel composition
(Lemma 3.32, p. 32). -/
def parBad (Erun : ∀ i, Set (Finset (N i × Fin T))) : Set (Finset ((Σ i, N i) × Fin T)) :=
  ⋃ i, (fun e => e.image fun p => ((⟨i, p.1⟩ : Σ i, N i), p.2)) '' Erun i

/-- `⊗_i Ō_i = {⊗_i O_i : O_i ∈ Ō_i}` (Lemma 3.32, p. 32). -/
noncomputable def parOps {K K' : ι → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (Ob : ∀ i, Set (SupOp F (K i) (K' i))) : Set (SupOp F (Σ i, K i) (Σ i, K' i)) :=
  {O | ∃ Os : ∀ i, SupOp F (K i) (K' i), (∀ i, Os i ∈ Ob i) ∧ O = supPi Os}

end Parallel

end AdvFTQC.Gadgets


