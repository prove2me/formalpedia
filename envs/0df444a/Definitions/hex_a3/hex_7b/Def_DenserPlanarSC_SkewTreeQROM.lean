-- Prove2me | Definitions.hex_a3.hex_7b.Def_DenserPlanarSC_SkewTreeQROM
-- name    : DenserPlanarSC_SkewTreeQROM
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:12:33.125683+00:00
-- url     : https://prove2.me/theorems/a37bd60b-11e7-5d2a-8955-f7daa749de4f
-- title:
--   Lookup tables (Definition 2) and the skew-tree QROM with $|CCZ\rangle$-injection errors and classical updates
-- statement:
--   **Words.** A $w$-bit data word is an element of $\mathbb F_2^w$; $\oplus$ is addition.
--
--   **Lookup table (Definition 2, eq. (5.1)).** $\mathrm{Lookup}_{\rm data}|x\rangle|z\rangle=|x\rangle|z\oplus\mathrm{data}_x\rangle$ for $x<X$ and $|x\rangle|z\rangle$ for $X\le x<2^{n_X}$. The controlled lookup applies it when a control bit $c$ is $1$; the $2X$-entry table of Remark 2 is $\mathrm{data}'[cX+x]=c\cdot\mathrm{data}[x]$.
--
--   **Skew tree ((C1)-(C2)).** Nodes are $p<2^n$, read as subsets of $\{0,\dots,n-1\}$; $\mathrm{par}(p)=p\,\&\,(p-1)$, $\mathrm{pbit}(p)=p-\mathrm{par}(p)$ (the lowest set bit), $b(p)=\log_2\mathrm{pbit}(p)$; $d\in\mathrm{sub}(p)$ iff clearing the lowest $b(p)$ bits of $d$ gives $p$. A node is level-1 if $\mathrm{par}(p)=0\ne p$. The skew data are the Möbius transform $s[p]=\bigoplus_{q\subseteq p}\mathrm{data}[q]$.
--
--   **Errors ((C4), (C6), (C10)).** For outcomes $(m_1[p],m_2[p])$ the physical control qubits are $\tilde a_0=1$, $\tilde a_p=x_{b(p)}$ at level-1 nodes (no injection) and $\tilde a_p=(x_{b(p)}\oplus m_1[p])\cdot(\tilde a_{\mathrm{par}(p)}\oplus m_2[p])$ otherwise, built from the parent's physical control, so an error propagates to all descendants. With skew data $s'$ and no feed-forward corrections the circuit loads $\bigoplus_{p:\tilde a_p(x)=1}s'[p]$ (C5).
--
--   **Lemma 3's update (C7).** For a node $p$ with outcomes $(m_1,m_2)$: for each $d\in\mathrm{sub}(p)$, $s'[d\oplus\mathrm{pbit}(p)]\mathrel{\oplus}=s[d]$ if $m_1=1$, $s'[d\oplus\mathrm{par}(p)]\mathrel{\oplus}=s[d]$ if $m_2=1$, $s'[d\oplus p]\mathrel{\oplus}=s[d]$ if $m_1=m_2=1$, starting from $s'=s$.
--
--   **Traversal.** Loads happen in decreasing node order (the post-order of the tree with children in decreasing order, the paper's reverse DFS order); the AND gate (injection) of a node is performed when the traversal enters it, i.e. in the pre-order with children in decreasing order. An entry $t$ is already loaded at the injection of $p$ iff it exceeds every node of $\mathrm{sub}(p)$.
--
--   **Classical updates.** An instruction $(t,u,\mathrm{orig})$ performs $s'[t]\mathrel{\oplus}=s[u]$ (orig) or $s'[t]\mathrel{\oplus}=s'[u]$ (current working copy); one instruction is one unit of classical work. Given an instruction list for every node, the update starts from $s'=s$ and runs the lists node by node in injection order.
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Definition 2 (eq. (5.1), pp. 34-35); Section V B 2, p. 40; Appendix C 1, eqs. (C1)-(C7), pp. 75-76; Remark 2, p. 77

import Mathlib

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace DenserPlanarSC

/-!
# Quantum lookup tables and the skew-tree QROM with `|CCZ⟩`-injection errors

arXiv:2605.30455v1, Definition 2 (eq. (5.1), pp. 34-35), Section V B 2 (p. 40) and Appendix C 1
(eqs. (C1)-(C7), pp. 75-76; Remark 2, p. 77).

**Words.** A data word of `w` bits is `Word w = Fin w → ZMod 2`; addition is bitwise XOR, so the
paper's `⊕` of words is `+` and `⊕_{p ∈ P} s[p]` is a `Finset` sum.

**Lookup table (Definition 2).** On basis states `|x⟩|z⟩` (address value `x`, output word `z`):
`Lookup_data |x⟩|z⟩ = |x⟩|z ⊕ data_x⟩` for `x < X` and `|x⟩|z⟩` for `X ≤ x < 2^{n_X}`.

**Skew tree (C1)-(C2).** For `n = n_X` selection bits the nodes are the labels `p < 2^n`,
identified with subsets of `{0, …, n−1}` by their binary representation; `x` is the selection
value. With natural-number bit operations:
* `par p = p & (p − 1)` (lowest set bit cleared), `pbit p = p − par p` (the lowest set bit
  `p & (−p)`), `bIdx p = log₂ (pbit p)`;
* `q ⊆ x` iff `q & x = q`;
* `d ∈ sub(p)` iff clearing the lowest `b(p)` bits of `d` gives `p`, i.e. `d − d mod pbit(p) = p`
  (this is `d & (−pbit(p)) = p`, eq. (C2); for the root `p = 0` every node is in `sub(0)`).
A node `p` is *level-1* if `par p = 0` and `p ≠ 0`.

**Skew data.** `s[p] = ⊕_{q ⊆ p} data[q]` (the Möbius transform, p. 75).

**Physical controls with injection errors (C4), (C6).** For an outcome pattern
`m : ℕ → Bool × Bool` (`(m1[p], m2[p])`), the control qubits actually produced are
`ã_0 = 1`, `ã_p = x_{b(p)}` for level-1 `p` (no injection, never erroneous), and for non-level-1 `p`
`ã_p = (x_{b(p)} ⊕ m1[p]) · (ã_{par(p)} ⊕ m2[p])` — the parent's *physical* control: an error
propagates to every descendant, as in the proof of Lemma 3 (eq. (C10)). Outcomes given at the root
or at level-1 nodes are ignored. With `m ≡ (0, 0)` one gets `a_p = [p ⊆ x]` (C4).

**Circuit output (C5).** With skew data `s'` and no feed-forward corrections the circuit loads
`⊕_{p < 2^n, ã_p(x) = 1} s'[p]`.

**Traversal (p. 40, p. 76).** Data are loaded in decreasing node order (`2^n − 1, …, 1, 0`); this is
the post-order of the skew tree with children visited in decreasing order. The AND gate (injection)
of a node is performed when the traversal enters it, i.e. in the pre-order with children visited in
decreasing order (`preorder n`), so the injection at `p` precedes the load of every node of
`sub(p)`. At the time of `p`'s injection the entries already loaded are exactly the nodes larger
than every node of `sub(p)`.

**Classical updates.** An instruction `(t, u, orig)` performs `s'[t] ⊕= s[u]` (`orig = true`, read
the original skew data) or `s'[t] ⊕= s'[u]` (`orig = false`, read the current working copy); each
instruction is one word XOR, the unit of classical work. `runUpdates` starts from `s' = s` and
executes, node by node in injection order, the instruction list attached to each node.
-/

/-- A data word of `w` bits; `+` is bitwise XOR. -/
abbrev Word (w : ℕ) := Fin w → ZMod 2

/-- Definition 2 (eq. (5.1)): the lookup table `Lookup_data` on basis states `|x⟩|z⟩`:
`|x⟩|z ⊕ data_x⟩` for `x < X`, unchanged for `x ≥ X`. -/
def lookupMap {w : ℕ} (X : ℕ) (data : ℕ → Word w) (xz : ℕ × Word w) : ℕ × Word w :=
  if xz.1 < X then (xz.1, xz.2 + data xz.1) else xz

/-- The controlled lookup of `X` entries on basis states `|c⟩|x⟩|z⟩`: it applies `Lookup_data` when
the control bit `c` is `1` and the identity when `c = 0` (Remark 2, p. 77). -/
def ctrlLookupMap {w : ℕ} (X : ℕ) (data : ℕ → Word w) (cxz : Bool × ℕ × Word w) :
    Bool × ℕ × Word w :=
  if cxz.1 then (cxz.1, lookupMap X data cxz.2) else cxz

/-- The `2X`-entry table `data'[c·X + x] = c·data[x]` of Remark 2 (`x < X`, zero when `c = 0`). -/
def ctrlTable {w : ℕ} (X : ℕ) (data : ℕ → Word w) (k : ℕ) : Word w :=
  if X ≤ k ∧ k < 2 * X then data (k - X) else 0

/-- Parent `par(p) = p & (p − 1)` (eq. (C1)). -/
def par (p : ℕ) : ℕ := p &&& (p - 1)

/-- Lowest set bit `pbit(p) = p & (−p) = p − par(p)` (eq. (C1)); `pbit 0 = 0`. -/
def pbit (p : ℕ) : ℕ := p - par p

/-- Index of the lowest set bit `b(p) = log₂ pbit(p)` (eq. (C1)). -/
def bIdx (p : ℕ) : ℕ := Nat.log 2 (pbit p)

/-- `q ⊆ x` as subsets of bit positions. -/
def bitSubset (q x : ℕ) : Prop := q &&& x = q

instance (q x : ℕ) : Decidable (bitSubset q x) := by unfold bitSubset; infer_instance

/-- `d ∈ sub(p)`: `p` lies on the root-to-`d` path, i.e. clearing the lowest `b(p)` bits of `d`
gives `p` (eq. (C2)). -/
def InSub (p d : ℕ) : Prop := d - d % pbit p = p

instance (p d : ℕ) : Decidable (InSub p d) := by unfold InSub; infer_instance

/-- `sub(p)` within the `2^n` nodes of the skew tree. -/
def subNodes (n p : ℕ) : Finset ℕ := (Finset.range (2 ^ n)).filter fun d => InSub p d

/-- The root and level-1 nodes need no `|CCZ⟩` injection; every other node does. -/
def NeedsInjection (p : ℕ) : Prop := par p ≠ 0

lemma par_lt {p : ℕ} (hp : p ≠ 0) : par p < p :=
  lt_of_le_of_lt Nat.and_le_right (by omega)

/-- The skew data `s[p] = ⊕_{q ⊆ p} data[q]` (Möbius transform, p. 75). -/
def skewData {w : ℕ} (data : ℕ → Word w) (p : ℕ) : Word w :=
  ∑ q ∈ Finset.range (p + 1), if bitSubset q p then data q else 0

/-- The physical control qubit `ã_p(x)` produced under the outcome pattern `m`
(eqs. (C4), (C6)): `ã_0 = 1`; `ã_p = x_{b(p)}` at level-1 nodes; otherwise
`ã_p = (x_{b(p)} ⊕ m1[p]) ∧ (ã_{par(p)} ⊕ m2[p])`, using the parent's physical control. -/
def ctrlErr (m : ℕ → Bool × Bool) (x : ℕ) (p : ℕ) : Bool :=
  if _hp : p = 0 then true
  else if par p = 0 then x.testBit (bIdx p)
  else (x.testBit (bIdx p) ^^ (m p).1) && (ctrlErr m x (par p) ^^ (m p).2)
termination_by p
decreasing_by exact par_lt _hp

/-- The error-free outcome pattern. -/
def noErrors : ℕ → Bool × Bool := fun _ => (false, false)

/-- The pattern with outcomes `(m1, m2)` at node `p` and `(0, 0)` everywhere else (Lemma 3). -/
def singleError (p : ℕ) (m1 m2 : Bool) : ℕ → Bool × Bool :=
  fun q => if q = p then (m1, m2) else (false, false)

/-- The word loaded by the skew-tree circuit on selection `x` with skew data `s'`, outcome pattern
`m` and no feed-forward corrections: `⊕_{p < 2^n, ã_p(x) = 1} s'[p]` (eq. (C5)). -/
def qromOutput {w : ℕ} (n : ℕ) (m : ℕ → Bool × Bool) (s' : ℕ → Word w) (x : ℕ) : Word w :=
  ∑ p ∈ Finset.range (2 ^ n), if ctrlErr m x p then s' p else 0

/-- The three correction targets of (C7) for `d ∈ sub(p)`, with the condition under which each is
updated: `d ⊕ pbit(p)` if `m1`, `d ⊕ par(p)` if `m2`, `d ⊕ p` if `m1 = m2 = 1`. -/
def c7Targets (p d : ℕ) (m1 m2 : Bool) : List ℕ :=
  (if m1 then [d ^^^ pbit p] else []) ++ (if m2 then [d ^^^ par p] else []) ++
    (if m1 && m2 then [d ^^^ p] else [])

/-- The update (C7) of Lemma 3: starting from `s' = s`, for each `d ∈ sub(p)` and each active target
`t` of `d`, `s'[t] ⊕= s[d]`. (All reads are from `s`, so the order of the updates is immaterial.) -/
def c7Update {w : ℕ} (n p : ℕ) (m1 m2 : Bool) (s : ℕ → Word w) (t : ℕ) : Word w :=
  s t + ∑ d ∈ subNodes n p, ((c7Targets p d m1 m2).count t : ZMod 2) • s d

/-- Injection order: the pre-order of the subtree of `p` restricted to child bits below `b`, with
children visited in decreasing order. `preorderFrom (b+1) p` is `p`, then the subtree of the
largest child `p + 2^b`, then the remaining children of `p`. -/
def preorderFrom : ℕ → ℕ → List ℕ
  | 0, p => [p]
  | b + 1, p => p :: (preorderFrom b (p + 2 ^ b) ++ (preorderFrom b p).tail)

/-- The order in which the skew tree over `n` selection bits performs its AND gates (injections):
the pre-order from the root `0` with children in decreasing order (`0, 2^{n-1}, …`). -/
def preorder (n : ℕ) : List ℕ := preorderFrom n 0

/-- `q`'s AND gate is performed no later than `p`'s in the injection order. -/
def InjectedNoLater (n q p : ℕ) : Prop := (preorder n).idxOf q ≤ (preorder n).idxOf p

/-- Entry `t` is already loaded when the AND gate of `p` is performed: loads are in decreasing
order and the gate of `p` precedes the loads of `sub(p)`, so the loaded entries are those larger
than every node of `sub(p)`. -/
def LoadedBeforeInjection (n p t : ℕ) : Prop := ∀ d ∈ subNodes n p, d < t

/-- A classical XOR instruction `(t, u, orig)`: `s'[t] ⊕= s[u]` if `orig`, else `s'[t] ⊕= s'[u]`. -/
abbrev XorInstr := ℕ × ℕ × Bool

/-- Execute one instruction on the working copy `cur`, with original skew data `s`. -/
def execInstr {w : ℕ} (s : ℕ → Word w) (cur : ℕ → Word w) (ins : XorInstr) : ℕ → Word w :=
  Function.update cur ins.1 (cur ins.1 + if ins.2.2 then s ins.2.1 else cur ins.2.1)

/-- Run the classical update: start from `s' = s` and execute, node by node in injection order,
the instruction list `U p` of each node. -/
def runUpdates {w : ℕ} (n : ℕ) (s : ℕ → Word w) (U : ℕ → List XorInstr) : ℕ → Word w :=
  (preorder n).foldl (fun cur p => (U p).foldl (execInstr s) cur) s

end DenserPlanarSC


