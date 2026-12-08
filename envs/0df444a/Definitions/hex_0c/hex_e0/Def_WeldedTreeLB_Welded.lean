-- Prove2me | Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded
-- name    : WeldedTreeLB_Welded
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:20.26118+00:00
-- url     : https://prove2.me/theorems/0ce0c938-5412-5fdc-b55f-bc4213c0a819
-- title:
--   Welded trees, the ensemble D (Definition 3.1), the welded tree oracle, algorithms given P(0̲_0), and p_path
-- statement:
--   Sections 3.1-3.2 and the setting of Theorem 4.3.
--
--   - Vertices $a_d,\bar a_d$ ($d\le n$, $a<2^d$) of two binary trees of height $n$ (side `false` = left, entrance root $\underline0_0$; `true` = right, exit root $\bar0_0$); tree edges to $(2a)_{d+1}$, $(2a+1)_{d+1}$.
--   - Coloring: blue is excluded at the roots; under an edge of color $c$ the two child edges get the other two colors, the lesser ($r\prec b\prec g$) on the lower child, read as $(2a+1)_{d+1}$. Leaf color = color of its tree edge; $L_{\neg c}$ the non-$c$ leaves, $K_c=|L_{\neg c}|$.
--   - Weld matchings $W_c:\underline L_{\neg c}\to\bar L_{\neg c}$ (complete: bijections; partial: partial bijections); labels $\{0,1\}^{2n}$; the neighbor function $N^W_c$ (51), $r_{P,W}(x,c)=P(N^W_c(P^{-1}(x)))$ (52), and the oracle $|x,c,z\rangle\mapsto|x,c,z\oplus r_{P,W}(x,c)\rangle$, identity when $r=\perp$ (53).
--   - The ensemble $D$: $P$ a uniform injection $V\hookrightarrow\{0,1\}^{2n}$ and $W_r,W_g,W_b$ independent uniform bijections, independent of $P$ (Definition 3.1).
--   - An algorithm receiving the labels of $s$ specified vertices: an initial state of the query registers and a finite workspace, unitaries on all registers including $s$ input label registers (holding the given labels), and a decoding of the final computational-basis measurement into a finite list of labels. $\rho^{(wO)}_A$ is the ensemble-averaged final reduced state.
--   - $p_{\mathrm{path}}$: the probability over $D$ and the measurement that the output list (algorithm given $P(\underline0_0)$, $q$ queries) starts with $P(\underline0_0)$, ends with $P(\bar0_0)$, and has consecutive labels joined by a tree or weld edge of $T_{P,W}$.
--   - $N=2^n$, $M=|\{0,1\}^{2n}|$, $K=|V|$, $K_c$, $K_{\min}=\min_cK_c$ (50).
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Section 3.1, p. 11; Definition 3.1, p. 12; eqs. (50)-(53), p. 12; Theorem 4.3, p. 25

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_48.hex_7b.Def_WeldedTreeLB_CompPerm

/-!
# The independently matched welded tree ensemble, its oracle, and path finding

Section 3.1 (pp. 11–12, Definition 3.1), the oracle of Section 3.2 (eqs. (50)–(53), p. 12), the
query algorithm that receives the entrance label, and the success probability `p_path` of
Theorem 4.3 (p. 25) of arXiv:2609.26712v1.
-/

namespace WeldedTreeLB

/-- The three edge colors, ordered `r ≺ b ≺ g` (p. 11). -/
inductive Color
  | r
  | b
  | g
  deriving DecidableEq, Repr

instance : Fintype Color := ⟨{.r, .b, .g}, by intro x; cases x <;> simp⟩

/-- The colors of the two child edges below an edge of color `c`: the two colors other than `c`,
the lesser (in `r ≺ b ≺ g`) on the lower child. `childColor c true` is the color of the edge to the
lower child `(2a + 1)_{b+1}`, `childColor c false` that to the upper child `(2a)_{b+1}`. -/
def childColor : Color → Bool → Color
  | .r, true => .b
  | .r, false => .g
  | .b, true => .r
  | .b, false => .g
  | .g, true => .r
  | .g, false => .b

/-- The color of the edge from the vertex `a_d` (depth `d`, index `a`) to its parent, in the fixed
coloring of p. 11: blue is the excluded color at the root (`parentColor 0 a = b` encodes the missing
blue edge of the root), and below an edge of color `c` the two child edges carry the other two
colors, the lesser on the lower child. -/
def parentColor : ℕ → ℕ → Color
  | 0, _ => .b
  | d + 1, a => childColor (parentColor d (a / 2)) (a % 2 = 1)

/-- The vertices `V = {a_d, ā_d : d ∈ {0, …, n}, a < 2^d}` of the two binary trees of height `n`
(p. 11). The Boolean is the side: `false` = left tree (underlined; the entrance root `0̲_0`),
`true` = right tree (overlined; the exit root `0̄_0`). -/
abbrev Vert (n : ℕ) := Bool × (Σ d : Fin (n + 1), Fin (2 ^ (d : ℕ)))

variable {n : ℕ}

/-- The side of a vertex (`false` = left). -/
abbrev Vert.side (v : Vert n) : Bool := v.1

/-- The depth `d` of `a_d`. -/
abbrev Vert.depth (v : Vert n) : ℕ := v.2.1.val

/-- The index `a` of `a_d`. -/
abbrev Vert.idx (v : Vert n) : ℕ := v.2.2.val

/-- The root of the given side (`root false = 0̲_0`, `root true = 0̄_0`). -/
def root (n : ℕ) (s : Bool) : Vert n := (s, ⟨0, ⟨0, by simp⟩⟩)

/-- The vertex `a_d` of side `s`, if `d ≤ n` and `a < 2^d`. -/
def mkV (n : ℕ) (s : Bool) (d a : ℕ) : Option (Vert n) :=
  if h : d < n + 1 then (if h' : a < 2 ^ d then some (s, ⟨⟨d, h⟩, ⟨a, h'⟩⟩) else none) else none

/-- The leaves are indexed by `[2^n]`; the same index set serves both sides. -/
abbrev LeafIdx (n : ℕ) := Fin (2 ^ n)

/-- The leaf `a_n` of side `s`. -/
def leafV (n : ℕ) (s : Bool) (a : LeafIdx n) : Vert n := (s, ⟨Fin.last n, a⟩)

/-- The leaf index of a vertex (meaningful for leaves). -/
def Vert.leafIdx (v : Vert n) : LeafIdx n := ⟨v.idx % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩

/-- The color of a leaf: the color of its tree edge (p. 11). -/
def leafColor (n : ℕ) (a : LeafIdx n) : Color := parentColor n a.val

/-- The non-`c` leaves of one side, `L_{¬c}` (eq. (50), p. 12). -/
abbrev NonC (n : ℕ) (c : Color) := {a : LeafIdx n // leafColor n a ≠ c}

/-- The fixed tree neighbor of `v` along an edge of color `c`, if that tree edge exists: the parent
if the parent edge has color `c`, otherwise the child whose edge has color `c` (pp. 11). -/
def treeNbr (v : Vert n) (c : Color) : Option (Vert n) :=
  if 1 ≤ v.depth ∧ parentColor v.depth v.idx = c then mkV n v.side (v.depth - 1) (v.idx / 2)
  else if v.depth < n ∧ childColor (parentColor v.depth v.idx) false = c then
    mkV n v.side (v.depth + 1) (2 * v.idx)
  else if v.depth < n ∧ childColor (parentColor v.depth v.idx) true = c then
    mkV n v.side (v.depth + 1) (2 * v.idx + 1)
  else none

/-- The labels `{0,1}^{2n}`. -/
abbrev Lbl (n : ℕ) := Bits (2 * n)

/-- (Partial) weld matchings: for each color `c`, a partial bijection `W_c` from the non-`c` left
leaves to the non-`c` right leaves (both indexed by `NonC n c`). A complete matching is a
bijection (Section 3.1, p. 12). -/
abbrev WeldDb (n : ℕ) := (c : Color) → PEquiv (NonC n c) (NonC n c)

/-- Equality of weld databases is decidable (classically). -/
noncomputable instance (n : ℕ) : DecidableEq (WeldDb n) := Classical.decEq _

/-- If `v` is a non-`c` leaf, its side and its index in `NonC n c`. -/
def weldPort (v : Vert n) (c : Color) : Option (Bool × NonC n c) :=
  if h : v.depth = n ∧ leafColor n v.leafIdx ≠ c then some (v.side, ⟨v.leafIdx, h.2⟩) else none

/-- The neighbor function `N^W_c(u)` (eq. (51), p. 12) for complete or partial weld matchings:
the tree neighbor along color `c`; for a non-`c` left leaf `W_c(u)`; for a non-`c` right leaf
`W_c^{-1}(u)`; otherwise (or if the needed matching entry is undefined) `⊥ = none`. -/
def nbr (W : WeldDb n) (c : Color) (v : Vert n) : Option (Vert n) :=
  match treeNbr v c with
  | some u => some u
  | none =>
    match weldPort v c with
    | some (false, a) => (W c a).map fun a' => leafV n true a'.1
    | some (true, a) => ((W c).symm a).map fun a' => leafV n false a'.1
    | none => none

/-- A partial label function `P : V ⇀ {0,1}^{2n}`, injective on its domain. -/
abbrev LabelDb (n : ℕ) := PEquiv (Vert n) (Lbl n)

/-- Equality of label databases is decidable (classically). -/
noncomputable instance (n : ℕ) : DecidableEq (LabelDb n) := Classical.decEq _

/-- `r_{P,W}(x, c) := P(N^W_c(P^{-1}(x)))` (eq. (52), p. 12), `none` = `⊥`. -/
def rAns (P : LabelDb n) (W : WeldDb n) (x : Lbl n) (c : Color) : Option (Lbl n) :=
  (P.symm x).bind fun u => (nbr W c u).bind fun v => P v

/-- The partial label database of a complete labeling injection `P : V ↪ {0,1}^{2n}`. -/
noncomputable def embPEquiv {α β : Type} (P : α ↪ β) : PEquiv α β where
  toFun a := some (P a)
  invFun b := by
    classical
    exact if h : ∃ a, P a = b then some (Classical.choose h) else none
  inv a b := by
    classical
    constructor
    · intro hb
      by_cases h : ∃ a, P a = b
      · rw [dif_pos h] at hb
        cases hb
        exact congrArg some (Classical.choose_spec h)
      · rw [dif_neg h] at hb
        cases hb
    · intro ha
      have hab : P a = b := Option.some.inj ha
      have h : ∃ a, P a = b := ⟨a, hab⟩
      rw [dif_pos h]
      exact congrArg some (P.injective ((Classical.choose_spec h).trans hab.symm))

/-- An instance of the ensemble `D` (Definition 3.1, p. 12): a labeling injection
`P : V ↪ {0,1}^{2n}` and the three weld bijections `W_c : L̲_{¬c} → L̄_{¬c}`. -/
abbrev Inst (n : ℕ) := (Vert n ↪ Lbl n) × ((c : Color) → Equiv.Perm (NonC n c))

/-- The complete weld matchings of an instance, as partial bijections. -/
def Inst.weld (I : Inst n) : WeldDb n := fun c => (I.2 c).toPEquiv

/-- The label database of an instance. -/
noncomputable def Inst.lab (I : Inst n) : LabelDb n := embPEquiv I.1

/-- The query registers `|x, c, z⟩` of a welded tree query: a label `x`, a color `c` and a `2n`-bit
answer register `z` (p. 12). -/
abbrev WQ (n : ℕ) := Lbl n × Color × Lbl n

/-- The welded tree lookup `|x, c, z⟩|P, W⟩ ↦ |x, c, z ⊕ r_{P,W}(x, c)⟩|P, W⟩` when
`r_{P,W}(x, c) ≠ ⊥`, the identity otherwise (eq. (53), p. 12), on query registers and a database
register `D` from which `P`, `W` are read. -/
noncomputable def lookupOp {D : Type} [Fintype D] [DecidableEq D]
    (get : D → LabelDb n × WeldDb n) : Op (WQ n × D) :=
  basisMap fun a =>
    ((a.1.1, a.1.2.1,
      match rAns (get a.2).1 (get a.2).2 a.1.1 a.1.2.1 with
      | some y => bxor a.1.2.2 y
      | none => a.1.2.2), a.2)

/-- The ordinary welded tree oracle `wO` of an instance: it returns `r_{P,W}(x, c)` (p. 12). -/
noncomputable def wO (I : Inst n) : Op (WQ n × Unit) :=
  lookupOp fun _ => (I.lab, I.weld)

/-- The registers of a welded tree algorithm that receives `s` labels: the query registers, `s`
input label registers, and a finite workspace `W`. -/
abbrev WReg (n s : ℕ) (W : Type) := WQ n × ((Fin s → Lbl n) × W)

/-- A quantum algorithm for the welded tree oracle that is given `s` labels: an initial state of its
query registers and workspace, unitaries `U 0, U 1, …` on all its registers (applied before the
first query and after each query), and a decoding `out` of the final computational-basis
measurement outcome into a finite list of labels. The given labels are written into the input
label registers before `U 0` (p. 13). -/
structure WAlg (n s : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  /-- The initial state of the query registers and the workspace. -/
  init : Hil (WQ n × W)
  /-- The unitaries. -/
  U : ℕ → Op (WReg n s W)
  /-- The decoding of a measurement outcome into an output label sequence. -/
  out : WReg n s W → List (Lbl n)

variable {s : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- The algorithm is valid: unit initial state and unitary `U i`. -/
def WAlg.IsValid (A : WAlg n s W) : Prop :=
  ‖A.init‖ = 1 ∧ ∀ i, A.U i ∈ unitary (Op (WReg n s W))

/-- The initial state `|ℓ⟩ ⊗ |init⟩` with the given labels `ℓ` in the input registers. -/
noncomputable def withInput (init : Hil (WQ n × W)) (ℓ : Fin s → Lbl n) : Hil (WReg n s W) :=
  WithLp.toLp 2 fun a => if a.2.1 = ℓ then init (a.1, a.2.2) else 0

/-- The state after `q` queries to the ordinary welded tree oracle of the instance `I`, for the
algorithm that receives the labels `P(v_1), …, P(v_s)` of the specified vertices `vs`. -/
noncomputable def wState (A : WAlg n s W) (vs : Fin s → Vert n) (I : Inst n) (q : ℕ) :
    Hil (WReg n s W × Unit) :=
  run A.U (wO I) (tens (withInput A.init fun i => I.1 (vs i)) (ket ())) q

/-- `ρ_A^{(wO)}`: the final reduced state after `q` ordinary welded tree queries, averaged over the
ensemble `D` (uniform `P` and independent uniform `W_c`). -/
noncomputable def wRho (A : WAlg n s W) (vs : Fin s → Vert n) (q : ℕ) :
    Matrix (WReg n s W) (WReg n s W) ℂ :=
  ((Fintype.card (Inst n) : ℂ))⁻¹ • ∑ I : Inst n, reduced (wState A vs I q)

/-- An ordered sequence of labels forms a path from `P(0̲_0)` to `P(0̄_0)` in `T_{P,W}`: it starts
with the entrance label, ends with the exit label, and consecutive labels are the labels of
vertices joined by an edge of `T_{P,W}` (a tree edge or a weld edge, of any color). Repeated
labels are allowed. -/
def IsPathOutput (I : Inst n) (ℓs : List (Lbl n)) : Prop :=
  ℓs.head? = some (I.1 (root n false)) ∧ ℓs.getLast? = some (I.1 (root n true)) ∧
    ℓs.IsChain fun ℓ ℓ' => ∃ u v c, I.1 u = ℓ ∧ I.1 v = ℓ' ∧ nbr I.weld c u = some v

open Classical in
/-- `p_path` (Theorem 4.3, p. 25): the probability, over the ensemble `D` and the final
computational-basis measurement, that the algorithm, given `P(0̲_0)` and making `q` queries,
outputs a path from `P(0̲_0)` to `P(0̄_0)`. -/
noncomputable def pPath (A : WAlg n 1 W) (q : ℕ) : ℝ :=
  ((Fintype.card (Inst n) : ℝ))⁻¹ * ∑ I : Inst n, ∑ a : WReg n 1 W,
    if IsPathOutput I (A.out a) then ‖wState A (fun _ => root n false) I q (a, ())‖ ^ 2 else 0

/-- `N = 2^n`, the number of leaves of each tree. -/
abbrev bigN (n : ℕ) : ℕ := 2 ^ n

/-- `M = |{0,1}^{2n}|` (eq. (50)). -/
abbrev bigM (n : ℕ) : ℕ := Fintype.card (Lbl n)

/-- `K = |V|` (eq. (50)). -/
abbrev bigK (n : ℕ) : ℕ := Fintype.card (Vert n)

/-- `K_c = |L̲_{¬c}| = |L̄_{¬c}|` (eq. (50)). -/
abbrev Kc (n : ℕ) (c : Color) : ℕ := Fintype.card (NonC n c)

/-- `K_min = min_c K_c` (Lemma 4.2, p. 23). -/
def Kmin (n : ℕ) : ℕ := min (Kc n .r) (min (Kc n .g) (Kc n .b))

end WeldedTreeLB


