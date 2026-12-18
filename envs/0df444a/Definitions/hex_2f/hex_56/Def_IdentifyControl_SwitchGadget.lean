-- Prove2me | Definitions.hex_2f.hex_56.Def_IdentifyControl_SwitchGadget
-- name    : IdentifyControl_SwitchGadget
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T20:27:03.530194+00:00
-- url     : https://prove2.me/theorems/2f5680b2-fc43-51ab-8512-9ebb945d5b0b
-- title:
--   Switch-gadget digraph $D'$ of the proof of Theorem C.4
-- statement:
--   The **switch-gadget digraph** $D'$ in the proof of Theorem C.4 turns an instance of the forbidden-pairs identification problem (Theorem C.2) into an instance of the identifying-set completion problem without forbidden pairs.
--
--   Let $D = (V, E)$ be a digraph with nodes $s \neq t$, let $\{e_j, e'_j\}$ for $j = 1, \dots, r$ be the forbidden pairs, where $e_j = (v_j, w_j)$ and $e'_j = (v'_j, w'_j)$, and let $\bar E \subseteq E$. The digraph $D' = (V', E')$ is obtained as follows.
--
--   1. **Nodes.** $V'$ consists of $V$, two new terminals $s'$ and $t'$, and, for every pair $j$, the ten nodes $s_j, t_j, u_{j1}, u_{j2}, u_{j3}, s'_j, t'_j, u'_{j1}, u'_{j2}, u'_{j3}$ of the switch gadget $G_j$ (Fig. 4 of the source).
--   2. **Gadget arcs.** $G_j$ has the twelve arcs
--   $$
--   (s_j,u_{j3}),\ (s_j,u'_{j3}),\ (u_{j3},u'_{j1}),\ (u'_{j3},u_{j1}),\ (u'_{j1},t_j),\ (u_{j1},t_j),
--   $$
--   $$
--   (s'_j,u'_{j2}),\ (s'_j,u_{j2}),\ (u'_{j2},u'_{j3}),\ (u_{j2},u_{j3}),\ (u'_{j3},t'_j),\ (u_{j3},t'_j).
--   $$
--   3. **Subdivided pair arcs.** The arc $e_j$ is replaced by the path $v_j \to u_{j1} \to u_{j2} \to w_j$, and $e'_j$ by the path $v'_j \to u'_{j1} \to u'_{j2} \to w'_j$.
--   4. **Other arcs.** The arcs of $D$ in no pair are kept.
--   5. **Chains.** The forward chain consists of $(s', s_1)$, the arcs $(t_j, s_{j+1})$ and $(t_r, s)$. The backward chain consists of $(t, s'_r)$, the arcs $(t'_{j+1}, s'_j)$ and $(t'_1, t')$ (Fig. 5).
--
--   The prescribed arc set is
--   $$
--   \bar E' = E' \setminus \bigl(\{\text{subdivision arcs of } e_j \notin \bar E\} \cup \{\text{subdivision arcs of } e'_j \notin \bar E\} \cup \{e \in E \setminus \bar E \text{ in no pair}\}\bigr).
--   $$
--
--   Every $s'$-$t'$-path that reaches $D$ passes through every gadget twice, once forward and once backward, and the gadget then admits only one of the two subdivided arcs $e_j, e'_j$. Hence $s'$-$t'$-paths of $D'$ simulate $s$-$t$-paths of $D$ that avoid the forbidden pairs.
--
--   **Formalization Note** The nodes form the type `N4 V r` (`o v`, `src` $= s'$, `snk` $= t'$, `g j q`). The arcs form the type `A4 E r` (`old e`, `gd j q`, `sb0/sb1/sb2 j p`, `fc i`, `bc i`), with $p$ = `false` for $e_j$ = `a j` and `true` for $e'_j$ = `b j`. An arc of $D$ that lies in a pair is kept as a loop at its tail. A loop lies on no path, so this changes neither the paths nor the identifying sets, while arcs of $D$ keep their names. `Eb4` is $\bar E'$ and `Fp a b` is the family of forbidden pairs.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Appendix C, proof of Theorem C.4, pp. 24-25 (PDF 25-26), construction of D', Ē' and Figs. 4-5

import Mathlib
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph

set_option autoImplicit false

/-!
# The switch-gadget construction of Theorem C.4

Klimm and Matuschke, *When to Identify Is to Control*, arXiv:2602.16311v1, Appendix C, proof of
Theorem C.4, pp. 24–27 (PDF 25–28), Figs. 4 and 5. Given a digraph `D = (V, E)` with nodes `s, t`
and forbidden pairs `{e_j, e'_j}` (`j < r`, here `e_j = a j`, `e'_j = b j`), the digraph `D'` has

* the nodes of `D`, two new nodes `s'` (`src`) and `t'` (`snk`), and for every pair `j` the ten
  nodes `s_j, t_j, u_{j1}, u_{j2}, u_{j3}, s'_j, t'_j, u'_{j1}, u'_{j2}, u'_{j3}` of the switch
  gadget `G_j` (`g j q`);
* the arcs of `D` not in any pair (`old e`; an arc in a pair becomes a loop, which lies on no
  path, so that arcs of `D` keep their names), the twelve arcs of each gadget (`gd j q`), the
  subdivisions `v_j → u_{j1} → u_{j2} → w_j` of `e_j = (v_j, w_j)` and `v'_j → u'_{j1} → u'_{j2} → w'_j`
  of `e'_j` (`sb0, sb1, sb2 j p`, `p = false` for `e_j`, `true` for `e'_j`), and the chain arcs
  `(s', s_1), (t_j, s_{j+1}), (t_r, s)` (`fc`) and `(t, s'_r), (t'_{j+1}, s'_j), (t'_1, t')` (`bc`).

`Ē'` contains all arcs except the subdivision arcs of `e_j ∉ Ē` (resp. `e'_j ∉ Ē`) and the arcs of
`E ∖ Ē` that lie in no pair.
-/

namespace IdentifyControl

namespace SwitchGadget

/-- The ten nodes of a switch gadget `G_j`: `s_j, t_j, u_{j1}, u_{j2}, u_{j3}` and their primed
copies. -/
inductive Rl | S | T | U1 | U2 | U3 | S' | T' | U1' | U2' | U3'
  deriving DecidableEq

instance : Fintype Rl :=
  ⟨{.S, .T, .U1, .U2, .U3, .S', .T', .U1', .U2', .U3'}, by intro x; cases x <;> simp⟩

/-- The twelve arcs of a switch gadget. -/
inductive Ga | sU3 | sU3' | u3U1' | u3'U1 | u1'T | u1T | s'U2' | s'U2 | u2'U3' | u2U3 | u3'T' | u3T'
  deriving DecidableEq

instance : Fintype Ga :=
  ⟨{.sU3, .sU3', .u3U1', .u3'U1, .u1'T, .u1T, .s'U2', .s'U2, .u2'U3', .u2U3, .u3'T', .u3T'},
    by intro x; cases x <;> simp⟩

namespace Ga

def tl : Ga → Rl
  | sU3 => .S | sU3' => .S | u3U1' => .U3 | u3'U1 => .U3' | u1'T => .U1' | u1T => .U1
  | s'U2' => .S' | s'U2 => .S' | u2'U3' => .U2' | u2U3 => .U2 | u3'T' => .U3' | u3T' => .U3

def hd : Ga → Rl
  | sU3 => .U3 | sU3' => .U3' | u3U1' => .U1' | u3'U1 => .U1 | u1'T => .T | u1T => .T
  | s'U2' => .U2' | s'U2 => .U2 | u2'U3' => .U3' | u2U3 => .U3 | u3'T' => .T' | u3T' => .T'


end Ga

def u1r (p : Bool) : Rl := if p then .U1' else .U1
def u2r (p : Bool) : Rl := if p then .U2' else .U2
/-- Nodes of `D'`: old nodes, `s'`, `t'`, gadget nodes. -/
inductive N4 (V : Type) (r : ℕ) | o (v : V) | src | snk | g (j : Fin r) (q : Rl)
  deriving DecidableEq, Fintype

/-- Arcs of `D'`: old arcs (an old arc in a forbidden pair becomes a loop, on no path), gadget
arcs, the three arcs `sb0, sb1, sb2` subdividing a paired arc, forward and backward chain arcs. -/
inductive A4 (E : Type) (r : ℕ)
  | old (e : E) | gd (j : Fin r) (q : Ga) | sb0 (j : Fin r) (p : Bool) | sb1 (j : Fin r) (p : Bool)
  | sb2 (j : Fin r) (p : Bool) | fc (i : Fin (r + 1)) | bc (i : Fin (r + 1))
  deriving DecidableEq, Fintype

section construction

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (D : Digraph V E) (s t : V) {r : ℕ} (a b : Fin r → E)

open N4 A4

def pa (j : Fin r) (p : Bool) : E := if p then b j else a j

def pairedB (e : E) : Bool := decide (∃ j : Fin r, a j = e ∨ b j = e)

def fwdOut (i : Fin (r + 1)) : N4 V r :=
  if h : i.val = 0 then src else g ⟨i.val - 1, by omega⟩ .T
def fwdIn (i : Fin (r + 1)) : N4 V r :=
  if h : i.val < r then g ⟨i.val, h⟩ .S else o s
def bwdOut (i : Fin (r + 1)) : N4 V r :=
  if h : i.val < r then g ⟨i.val, h⟩ .T' else o t
def bwdIn (i : Fin (r + 1)) : N4 V r :=
  if h : i.val = 0 then snk else g ⟨i.val - 1, by omega⟩ .S'

def tl4 : A4 E r → N4 V r
  | .old e => o (D.tail e)
  | .gd j q => g j q.tl
  | .sb0 j p => o (D.tail (pa a b j p))
  | .sb1 j p => g j (u1r p)
  | .sb2 j p => g j (u2r p)
  | .fc i => fwdOut i
  | .bc i => bwdOut t i

def hd4 : A4 E r → N4 V r
  | .old e => if pairedB a b e then o (D.tail e) else o (D.head e)
  | .gd j q => g j q.hd
  | .sb0 j p => g j (u1r p)
  | .sb1 j p => g j (u2r p)
  | .sb2 j p => o (D.head (pa a b j p))
  | .fc i => fwdIn s i
  | .bc i => bwdIn i

/-- The digraph `D'` of Theorem C.4. -/
def D4 : Digraph (N4 V r) (A4 E r) := ⟨tl4 D t a b, hd4 D s a b⟩

/-- Membership in `Ē'`. -/
def inEb (Ebar : Finset E) : A4 E r → Bool
  | .old e => decide (e ∈ Ebar) && !pairedB a b e
  | .gd _ _ => true
  | .sb0 j p => decide (pa a b j p ∈ Ebar)
  | .sb1 j p => decide (pa a b j p ∈ Ebar)
  | .sb2 j p => decide (pa a b j p ∈ Ebar)
  | .fc _ => true
  | .bc _ => true

def Eb4 (Ebar : Finset E) : Finset (A4 E r) := Finset.univ.filter (fun x => inEb a b Ebar x = true)

/-- The forbidden pairs `{e_j, e'_j}` as a family of two-element arc sets. -/
def Fp : Set (Finset E) := {f | ∃ j, f = {a j, b j}}

end construction

end SwitchGadget

end IdentifyControl


