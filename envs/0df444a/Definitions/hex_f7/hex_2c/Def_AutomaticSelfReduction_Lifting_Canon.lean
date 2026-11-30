-- Prove2me | Definitions.hex_f7.hex_2c.Def_AutomaticSelfReduction_Lifting_Canon
-- name    : AutomaticSelfReduction_Lifting_Canon
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:47:12.292123+00:00
-- url     : https://prove2.me/theorems/f72cc7f9-616a-50aa-a6a4-59bfbfef6489
-- title:
--   Canonical tree model of a local neighbourhood (round elimination)
-- statement:
--   Canonical tree model of the radius-$(T+1)$ neighbourhood of a passive node in a high-girth $(\Delta,\delta)$-biregular graph, used to define the conditional output law of Lemma 5.2 (Balliu–d'Amore–Olivetti, STOC 2027 submission #338, §5.1, printed p. 13) as a single local rule that does not depend on the graph.
--
--   1. **Trees.** $\mathrm{CTree}(a,p,L)$ is a rooted tree with $L$ levels whose root has degree $a$ and is not the root of the ambient tree: the root records its random tape and the local port $i\in\{0,\dots,a-1\}$ leading to its parent, and it carries one subtree (with root degree $p$ and $L-1$ levels) at each of its $a$ ports. The subtree at the parent port is never read. A tree with $0$ levels is empty.
--   2. **Law.** $\mathrm{ctreeMeasure}(a,p,L)$ is the product law: fair coin tape $\otimes$ uniform parent port $\otimes$ independent copies of $\mathrm{ctreeMeasure}(p,a,L-1)$ at all ports. $\mathrm{rootMeasure}(a,p,t)$ is the law of a root (degree $a$, a fair tape and no parent port) with independent subtrees of $t+2$ levels at all its ports.
--   3. **States.** $\mathrm{dsp}(t, W, q, R)$ is the full-information state after $t+1$ rounds of the root of $R$, given the parent's state $W$ after $t$ rounds and the parent's port $q$ towards it; $\mathrm{rsp}$ and $\mathrm{rstate}$ are the corresponding states of the ambient root. They follow the message-passing recursion of `states` in the LOCAL definition file: in round $t+1$ a node receives on each port the neighbour's port number of the edge and the neighbour's state after $t$ rounds.
--   4. **Labels.** $\mathrm{clabel}(A,s,\cdot,\cdot,j)$ is the label that a $(t+1)$-round white algorithm $A$ with shared randomness $s$ outputs, in the canonical tree, on the edge between the root and its neighbour at port $j$.
--
--   The canonical model makes the conditional law of the outputs around a black node, given its radius-$t$ view, an explicit integral over fresh randomness of the unseen part of the tree, the same on every graph of girth at least $2t+5$.
-- source:
--   Balliu, d'Amore, Olivetti, Distributed Lower Bounds via Automatic Self-Reduction, STOC 2027 submission #338, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/338.pdf, §5.1 (printed p. 13) and §5.4 (printed pp. 20-21): conditional output laws given B_{T-1}(v)

import Definitions.hex_b3.hex_49.Def_AutomaticSelfReduction_Lifting_Local

open MeasureTheory

namespace AutomaticSelfReduction.Lifting

noncomputable def finUnif (a : ℕ) : Measure (Fin a) := ((a : ENNReal)⁻¹) • Measure.count

def ctreeSpace : ℕ → ℕ → ℕ → MType
  | _, _, 0 => ⟨Unit, inferInstance⟩
  | a, p, L + 1 =>
    letI := (ctreeSpace p a L).inst
    ⟨(Tape × Fin a) × (Fin a → (ctreeSpace p a L).carrier), inferInstance⟩

def CTree (a p L : ℕ) : Type := (ctreeSpace a p L).carrier

instance (a p L : ℕ) : MeasurableSpace (CTree a p L) := (ctreeSpace a p L).inst

noncomputable def ctreeMeasure : (a p L : ℕ) → Measure (CTree a p L)
  | _, _, 0 => Measure.dirac ()
  | a, p, L + 1 =>
    ((tapeMeasure.prod (finUnif a)).prod
      (Measure.pi fun _ : Fin a => ctreeMeasure p a L) : Measure ((Tape × Fin a) × (Fin a → CTree p a L)))

def trunc : {a p : ℕ} → (L : ℕ) → CTree a p (L + 1) → CTree a p L
  | _, _, 0, _ => ()
  | a, p, L + 1, R =>
    (((R : (Tape × Fin a) × (Fin a → CTree p a (L + 1))).1,
      fun m => trunc L ((R : (Tape × Fin a) × (Fin a → CTree p a (L + 1))).2 m)) :
      (Tape × Fin a) × (Fin a → CTree p a L))

def dsp : (t : ℕ) → {a p : ℕ} → State p a t → Fin p → CTree a p (t + 2) → State a p (t + 1)
  | 0, a, p, W, q, R =>
    let R' : (Tape × Fin a) × (Fin a → CTree p a 1) := R
    ((R'.1.1, fun m => if m = R'.1.2 then (q, W) else
        (((R'.2 m : (Tape × Fin p) × (Fin p → CTree a p 0)).1.2 : Fin p),
         ((R'.2 m : (Tape × Fin p) × (Fin p → CTree a p 0)).1.1 : State p a 0))) : State a p 1)
  | t + 1, a, p, W, q, R =>
    let R' : (Tape × Fin a) × (Fin a → CTree p a (t + 2)) := R
    let me : State a p (t + 1) := dsp t (W : State p a t × (Fin p → Fin a × State a p t)).1 q (trunc (t + 2) R)
    ((me, fun m => if m = R'.1.2 then (q, W) else
        (((R'.2 m : (Tape × Fin p) × (Fin p → CTree a p (t + 1))).1.2 : Fin p),
         dsp t (me : State a p t × (Fin a → Fin p × State p a t)).1 m (R'.2 m))) : State a p (t + 2))

def rsp : (t : ℕ) → {a p : ℕ} → Tape → (Fin a → CTree p a (t + 1)) → State a p (t + 1)
  | 0, a, p, tp, ch =>
    ((tp, fun j => (((ch j : (Tape × Fin p) × (Fin p → CTree a p 0)).1.2 : Fin p),
        ((ch j : (Tape × Fin p) × (Fin p → CTree a p 0)).1.1 : State p a 0))) : State a p 1)
  | t + 1, a, p, tp, ch =>
    let me : State a p (t + 1) := rsp t tp (fun j => trunc (t + 1) (ch j))
    ((me, fun j => (((ch j : (Tape × Fin p) × (Fin p → CTree a p (t + 1))).1.2 : Fin p),
        dsp t (me : State a p t × (Fin a → Fin p × State p a t)).1 j (ch j))) : State a p (t + 2))

def rstate : (t : ℕ) → {a p : ℕ} → Tape → (Fin a → CTree p a (t + 2)) → State a p t
  | 0, _, _, tp, _ => (tp : State _ _ 0)
  | t + 1, _, _, tp, ch => rsp t tp (fun j => trunc (t + 1) (trunc (t + 2) (ch j)))

noncomputable def rootMeasure (a p t : ℕ) : Measure (Tape × (Fin a → CTree p a (t + 2))) :=
  tapeMeasure.prod (Measure.pi fun _ : Fin a => ctreeMeasure p a (t + 2))

def clabel {S : Type} [MeasurableSpace S] {L : Type} {Δ δ t : ℕ} (A : Algorithm S L Δ δ (t + 1))
    (s : S) (tp : Tape) (ch : Fin δ → CTree Δ δ (t + 2)) (j : Fin δ) : L :=
  A.rule s (dsp t (rstate t tp ch) j (ch j))
    ((ch j : (Tape × Fin Δ) × (Fin Δ → CTree δ Δ (t + 1))).1.2)

end AutomaticSelfReduction.Lifting


