-- Prove2me | Definitions.hex_3e.hex_e7.Def_OrientedLatticeShift
-- name    : OrientedLatticeShift
-- status  : Definition
-- author  : @username
-- created : 2026-12-17T03:50:32.197627+00:00
-- url     : https://prove2.me/theorems/3ee728e7-7386-5188-a496-0fee17a53c8b
-- title:
--   Free lattice shifts, oriented colorings and three finite tournaments
-- statement:
--   For $d\in\mathbb N$, represent $\mathbb Z^d$ by integer functions on $\{0,\ldots,d-1\}$. Let $X_d$ be the free part of the binary shift, consisting of all $x:\mathbb Z^d\to\{0,1\}$ with no nonzero period. Give it the product subspace topology. Write $(T_g x)(h)=x(h+g)$ and draw the arcs $x\to T_{e_i}x$ for the positive standard generators $e_i$. An oriented $k$-coloring is a map $c:X_d\to\{0,\ldots,k-1\}$ to a discrete palette together with one irreflexive asymmetric relation $R$ on that palette such that $R(c(x),c(T_{e_i}x))$ for every $x$ and $i$. For a specified relation, $\mathrm{ContinuousTo}$ and $\mathrm{BorelTo}$ ask for a map of the indicated regularity preserving every arc. The predicates $\mathrm{HasContinuous}$ and $\mathrm{HasBorel}$ additionally quantify over oriented relations on $k$ vertices. Borel means measurable for the Borel sigma-algebras on the full domain and the discrete palette.
--
--   The tournament $P_5$ allows differences $1,2$ modulo $5$. In the following tables row $a$ lists the out-neighbors of $a$ in order of increasing vertex label, beginning at $0$. Each digit denotes one vertex.
--
--   $$
--   \begin{aligned}
--   R_7&=(136,25,046,1246,015,023,145),\\
--   T_8&=(136,237,067,257,0123,0124,1345,0456).
--   \end{aligned}
--   $$
--
--   The model includes the proof that translations preserve freeness and finite checks of irreflexivity and asymmetry for all three relations.
-- source:
--   Ruijun Wang, arXiv:2607.00367v2 (2026), https://arxiv.org/abs/2607.00367v2, pp. 1–3, 13–14, definitions of the directed shift, R7 and P5. The continuous oriented chromatic number of the free lattice shift in dimensions at least three, unpublished computer-assisted manuscript (17 Dec 2026), Section 1, Theorem 1.2 (T8).

import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Instances.Discrete

set_option autoImplicit false

namespace OrientedLatticeShift

abbrev Lattice (d : ℕ) := Fin d → ℤ

abbrev Config (d : ℕ) := Lattice d → Fin 2

def shift {d : ℕ} (g : Lattice d) (x : Config d) : Config d :=
  fun h => x (h + g)

def Free {d : ℕ} (x : Config d) : Prop :=
  ∀ g : Lattice d, shift g x = x → g = 0

abbrev FreePart (d : ℕ) := {x : Config d // Free x}

def translate {d : ℕ} (g : Lattice d) (x : FreePart d) : FreePart d :=
  ⟨shift g x.val, by
    intro u hu
    apply x.property u
    funext h
    have he := congrFun hu (h - g)
    change x.val (h - g + u + g) = x.val (h - g + g) at he
    rw [add_right_comm (h - g) u g, sub_add_cancel] at he
    exact he⟩

def basis {d : ℕ} (i : Fin d) : Lattice d :=
  fun j => if j = i then 1 else 0

def Arc {d : ℕ} (x y : FreePart d) : Prop :=
  ∃ i : Fin d, y = translate (basis i) x

def Oriented {k : ℕ} (R : Fin k → Fin k → Prop) : Prop :=
  (∀ a, ¬ R a a) ∧ (∀ a b, R a b → ¬ R b a)

def Preserves {d k : ℕ} (R : Fin k → Fin k → Prop) (c : FreePart d → Fin k) : Prop :=
  ∀ x y, Arc x y → R (c x) (c y)

def ContinuousTo (d : ℕ) {k : ℕ} (R : Fin k → Fin k → Prop) : Prop :=
  ∃ c : FreePart d → Fin k, Continuous c ∧ Preserves R c

def BorelTo (d : ℕ) {k : ℕ} (R : Fin k → Fin k → Prop) : Prop :=
  ∃ c : FreePart d → Fin k,
    @Measurable (FreePart d) (Fin k) (borel (FreePart d)) (borel (Fin k)) c ∧
    Preserves R c

def HasContinuous (d k : ℕ) : Prop :=
  ∃ R : Fin k → Fin k → Prop, Oriented R ∧ ContinuousTo d R

def HasBorel (d k : ℕ) : Prop :=
  ∃ R : Fin k → Fin k → Prop, Oriented R ∧ BorelTo d R

def P5 (a b : Fin 5) : Prop := b = a + 1 ∨ b = a + 2

def out7 (a : Fin 7) : List (Fin 7) :=
  match a.val with
  | 0 => [1, 3, 6]
  | 1 => [2, 5]
  | 2 => [0, 4, 6]
  | 3 => [1, 2, 4, 6]
  | 4 => [0, 1, 5]
  | 5 => [0, 2, 3]
  | _ => [1, 4, 5]

def R7 (a b : Fin 7) : Prop := b ∈ out7 a

def out8 (a : Fin 8) : List (Fin 8) :=
  match a.val with
  | 0 => [1, 3, 6]
  | 1 => [2, 3, 7]
  | 2 => [0, 6, 7]
  | 3 => [2, 5, 7]
  | 4 => [0, 1, 2, 3]
  | 5 => [0, 1, 2, 4]
  | 6 => [1, 3, 4, 5]
  | _ => [0, 4, 5, 6]

def T8 (a b : Fin 8) : Prop := b ∈ out8 a

theorem oriented_P5 : Oriented P5 := by
  unfold Oriented P5
  decide

theorem oriented_R7 : Oriented R7 := by
  unfold Oriented R7
  decide

theorem oriented_T8 : Oriented T8 := by
  unfold Oriented T8
  decide

end OrientedLatticeShift


