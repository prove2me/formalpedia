-- Prove2me | Definitions.hex_3d.hex_5b.Def_Rudin_Continuum_Defs
-- name    : Rudin_Continuum_Defs
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:11:56.135099+00:00
-- url     : https://prove2.me/theorems/3d5b560e-e00e-568c-a418-cd64eed32e0d
-- title:
--   Chains of 2-cells, Rudin sequences, sections, strips and G(S)
-- statement:
--   Defines arcs and 2-cells; a chain of 2-cells (`Chain`, Rudin 1.1: links $L_0, \dots, L_{n-1}$, consecutive links meeting in an arc and non-consecutive links disjoint) with its union $\Gamma^*$ (`star`); chains of type $(x, y, z)$ and the cyclic pattern of types (`IsType`, `CycType`); a Rudin sequence of chains with properties 1.2 (1)–(5) (`RudinSeq`) and its continuum $I = \bigcap_n \Gamma_n^*$ with the special points $a, b, c$ (`I`, `bad`); sections $U = I \cap \operatorname{int}(L_i \cup \dots \cup L_j)$ with their ends (`Section`, `carrier`, `end0`, `end1`, `ends`); blocks and strips (`IsBlock`, `IsStrip`); the family $G(S)$ (`G`, Rudin 1.4 (e)); shrinking away (`ShrinksAway`); and property (2) of Lemma 4 (`Lemma4Prop`).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Defs.lean

import Mathlib
import Definitions.hex_42.hex_50.Def_Rudin_Interface

open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

/-- An arc: a homeomorphic image of `[0,1]`. -/
def IsArc (A : Set E) : Prop :=
  ∃ f : unitInterval → E, Continuous f ∧ Function.Injective f ∧ range f = A

/-- A 2-cell: a homeomorphic image of a closed square. -/
def IsTwoCell (L : Set E) : Prop :=
  ∃ f : unitInterval × unitInterval → E, Continuous f ∧ Function.Injective f ∧ range f = L

/-- **Rudin 1.1.** A chain of 2-cells `link 0, …, link (len-1)`: consecutive links meet in an
arc and non-consecutive links are disjoint. -/
structure Chain (E : Type) [MetricSpace E] where
  len : ℕ
  link : ℕ → Set E
  isTwoCell : ∀ i < len, IsTwoCell (link i)
  inter_nonempty_iff :
    ∀ i < len, ∀ j < len, (link i ∩ link j).Nonempty ↔ i ≤ j + 1 ∧ j ≤ i + 1
  isArc_inter : ∀ m, m + 1 < len → IsArc (link m ∩ link (m + 1))

namespace Chain

/-- `Γ*`, the union of the links. -/
def star (Γ : Chain E) : Set E := ⋃ i, ⋃ _ : i < Γ.len, Γ.link i

/-- **Rudin 1.2.** `Γ` is of type `(x, y, z)`: each end link contains one of `x`, `z` in its
interior, and `y` is in the interior of some middle link. -/
def IsType (Γ : Chain E) (x y z : E) : Prop :=
  ((x ∈ interior (Γ.link 0) ∧ z ∈ interior (Γ.link (Γ.len - 1))) ∨
    (z ∈ interior (Γ.link 0) ∧ x ∈ interior (Γ.link (Γ.len - 1)))) ∧
  ∃ i, 0 < i ∧ i + 1 < Γ.len ∧ y ∈ interior (Γ.link i)

end Chain

/-- The cyclic pattern of types `(a,b,c), (b,c,a), (c,a,b), (a,b,c), …` of Rudin 1.2 (1). -/
def CycType (Γ : Chain E) (n : ℕ) (a b c : E) : Prop :=
  match n % 3 with
  | 0 => Γ.IsType a b c
  | 1 => Γ.IsType b c a
  | _ => Γ.IsType c a b

/-- **Rudin 1.2.** A sequence of chains with properties (1)–(5). -/
structure RudinSeq (E : Type) [MetricSpace E] where
  a : E
  b : E
  c : E
  Γ : ℕ → Chain E
  /-- (1) -/
  type : ∀ n, CycType (Γ n) n a b c
  /-- (2) -/
  nested : ∀ n, (Γ (n + 1)).star ⊆ interior (Γ n).star
  /-- (3) -/
  refines : ∀ n, ∀ i < (Γ (n + 1)).len, ∃ j < (Γ n).len, (Γ (n + 1)).link i ⊆ (Γ n).link j
  /-- (4) -/
  prop4 : ∀ n, ∀ l < (Γ n).len, a ∉ (Γ n).link l → b ∉ (Γ n).link l → c ∉ (Γ n).link l →
    ∀ i j, i < j → j < (Γ (n + 1)).len → (Γ (n + 1)).link i ⊆ (Γ n).link l →
      (Γ (n + 1)).link j ⊆ (Γ n).link l →
      (∀ k, i < k → k < j → (Γ (n + 1)).link k ⊆ interior ((Γ n).link l)) ∨
      (∃ k, i < k ∧ k < j ∧
        (a ∈ (Γ (n + 1)).link k ∨ b ∈ (Γ (n + 1)).link k ∨ c ∈ (Γ (n + 1)).link k))
  /-- (5) -/
  diam_lt : ∀ n, ∀ i < (Γ n).len, diam ((Γ n).link i) < 1 / ((n : ℝ) + 1)

namespace RudinSeq

variable (Q : RudinSeq E)

/-- Rudin's continuum `I = ⋂ₙ Γₙ*`. -/
def I : Set E := ⋂ n, (Q.Γ n).star

/-- The three special points. -/
def bad : Set E := {Q.a, Q.b, Q.c}

/-- **Rudin 1.4 (a).** A section, given with its defining data: the chain `Γ k` and the links
`i, …, j`. None of these links is an end link, and none contains `a`, `b` or `c`. -/
structure Section (Q : RudinSeq E) where
  k : ℕ
  i : ℕ
  j : ℕ
  one_le_i : 1 ≤ i
  i_le_j : i ≤ j
  j_lt : j + 1 < (Q.Γ k).len
  nobad : ∀ m, i ≤ m → m ≤ j →
    Q.a ∉ (Q.Γ k).link m ∧ Q.b ∉ (Q.Γ k).link m ∧ Q.c ∉ (Q.Γ k).link m

namespace Section

variable {Q} (U : Section Q)

/-- `L_i ∪ … ∪ L_j`. -/
def links : Set E := ⋃ m ∈ Icc U.i U.j, (Q.Γ U.k).link m

/-- The section itself, `U = I ∩ interior (L_i ∪ … ∪ L_j)`. -/
def carrier : Set E := Q.I ∩ interior U.links

/-- The end of `U` towards `L_{i-1}`. -/
def end0 : Set E := (closure U.carrier \ U.carrier) ∩ (Q.Γ U.k).link (U.i - 1)

/-- The end of `U` towards `L_{j+1}`. -/
def end1 : Set E := (closure U.carrier \ U.carrier) ∩ (Q.Γ U.k).link (U.j + 1)

/-- Both ends. -/
def ends : Set E := U.end0 ∪ U.end1

/-- **Rudin 1.4 (c).** `V` is a block of `U`. -/
def IsBlock (V U : Section Q) : Prop := V.k = U.k ∧ U.i ≤ V.i ∧ V.j ≤ U.j

/-- **Rudin 1.4 (d).** `V` is a strip of `U`: a subsection whose ends lie in the ends of `U`. -/
def IsStrip (V U : Section Q) : Prop := V.carrier ⊆ U.carrier ∧ V.ends ⊆ U.ends

end Section

/-- **Rudin 1.4 (e).** `G(S)`: the sections `U` such that `S` misses the ends of `U` and `U \ S`
splits into two disjoint sets, open relative to `I`, whose closures contain the two ends.
(Separating sets are `IsSeparator Q.I`, see `isSeparator_iff`.) -/
def G (S : Set E) : Set (Section Q) :=
  {U | Disjoint S U.ends ∧ ∃ A B : Set E, U.carrier \ S = A ∪ B ∧ Disjoint A B ∧
    (∃ O, IsOpen O ∧ A = Q.I ∩ O) ∧ (∃ O, IsOpen O ∧ B = Q.I ∩ O) ∧
    U.end0 ⊆ closure A ∧ U.end1 ⊆ closure B}

/-- Rudin's "every section `U ∈ G(S)` contains a section `V ∈ G(S)` with `S ∩ V ∩ K = ∅`". -/
def ShrinksAway (S K : Set E) : Prop := Shrinks Section.carrier Q.G S K

/-- Property (2) of the separating sets in **Lemma 4**: `I \ S` splits into two mutually
separated sets, each meeting every section that meets `S`. -/
def Lemma4Prop (S : Set E) : Prop :=
  ∃ D F : Set E, Q.I \ S = D ∪ F ∧ Disjoint (closure D) F ∧ Disjoint D (closure F) ∧
    ∀ U : Section Q, (U.carrier ∩ S).Nonempty →
      (D ∩ U.carrier).Nonempty ∧ (F ∩ U.carrier).Nonempty

end RudinSeq

end Erdos910.Rudin


