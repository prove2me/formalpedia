-- Prove2me | Definitions.hex_a6.hex_b3.Def_SQChunk069e
-- name    : SQChunk069e
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:12:36.732021+00:00
-- url     : https://prove2.me/theorems/a6b37750-9004-5ff7-b305-1458b732d89c
-- title:
--   SQChunk069e
-- statement:
--   SQChunk069e is a chunk in the square-exponent development, the 069 successor importing only the published Def_SQChunk068e module. It develops the next stage of the sphere/print traces argument.

import Definitions.hex_bd.hex_ed.Def_SQChunk068e
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Image

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Children.Traces -/

/-! Recover adjacency from the two node addresses and data local to their roots. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Children
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open private Trie.possible Trie.up Trie.down Trie.mask from Definitions.hex_97.hex_2a.Def_SQChunk012

variable {V : Type} {d : ℕ}

private abbrev shape (x : Node V d) := lift (fun _ => ()) x

private abbrev tip (v : V) (c : Address d) : Node V d := .inr (v, Fin.last d, c)

private def prev (f : Prop) (j : Fin (d + 1)) (c : Address d) : Node Unit d :=
  Fin.cases (.inl ()) (fun i => .inr ((), i.castSucc, if f then c else Trie.mask c i)) j

private def internal (f : Prop) : Node Unit d → Node Unit d → Prop
  | .inl _, y => ∃ c, y = .inr ((), 0, c) ∧ (f ∨ c = fun _ => false)
  | .inr (_, j, c), y => y = prev f j c ∨
      ∃ (i : Fin d) (b : Bool), j = i.castSucc ∧
        y = .inr ((), i.succ, if f then c else Function.update c i b)

/-- Endpoints either lie on the same tree or join two fully addressed leaves. -/
def traceAdj (same fx fy : Prop) (xy yx : Address d) (x y : Node Unit d) : Prop :=
  (same ∧ internal fx x y ∧ internal fy y x) ∨ (x = tip () xy ∧ y = tip () yx)

private theorem split_node (x y : Node V d) :
    x = y ↔ root y = root x ∧ shape x = shape y :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h, k⟩ => lift_eq (fun _ => h.symm) k⟩

private theorem tip_eq (x : Node V d) {c : Address d} (h : shape x = tip () c) :
    x = tip (root x) c :=
  (split_node _ _).mpr ⟨rfl, h⟩

private theorem no_tip (f : Prop) (c e : Address d) :
    ¬ internal f (tip () c) (tip () e) := by
  rintro (h | ⟨i, b, h, _⟩)
  · have aux (j : Fin (d + 1)) : tip () e ≠ prev f j c := by
      induction j using Fin.cases with
      | zero => simp [prev, tip]
      | succ i =>
        intro h
        simp only [prev, Fin.cases_succ] at h
        exact Fin.castSucc_ne_last i (congrArg (fun t => t.2.1) (Sum.inr.inj h)).symm
    exact aux _ h
  · exact Fin.castSucc_ne_last i h.symm

variable (T : Trie V d)

private theorem eq_up (v : V) (j : Fin (d + 1)) (c : Address d) (y : Node V d) :
    y = Trie.up T v j c ↔ v = root y ∧ shape y = prev (T.frozen v) j c := by
  rw [split_node]
  induction j using Fin.cases with
  | zero => rfl
  | succ i => simp only [Trie.up, prev, Fin.cases_succ]; rfl

private theorem at_root (v : V) (y : Node V d) :
    y ∈ Trie.possible T (.inl v) ↔ v = root y ∧ internal (T.frozen v) (.inl ()) (shape y) := by
  have he (c : Address d) :
      y = .inr (v, 0, c) ↔ v = root y ∧ shape y = .inr ((), 0, c) := split_node _ _
  by_cases hf : T.frozen v
  · simp only [Trie.possible, hf, ite_true, Finset.mem_image, Finset.mem_univ, true_and,
      internal, true_or, and_true, eq_comm (b := y), he, exists_and_left]
  · simp only [Trie.possible, hf, ite_false, Finset.mem_singleton, he, internal, false_or,
      exists_eq_right]

private theorem of_internal {x y : Node V d} (h : root x = root y)
    (hi : internal (T.frozen (root x)) (shape x) (shape y)) : y ∈ Trie.possible T x := by
  rcases x with v | ⟨v, j, c⟩
  · exact (at_root T v y).mpr ⟨h, hi⟩
  simp only [Trie.possible, Finset.mem_insert, Finset.mem_singleton]
  rcases hi with hu | ⟨i, b, rfl, he⟩
  · exact .inl ((eq_up T _ _ _ _).mpr ⟨h, hu⟩)
  have hd : y = Trie.down T v i.castSucc c b := by
    rw [Trie.down, Fin.lastCases_castSucc, split_node]
    exact ⟨h, he⟩
  cases b
  · exact .inr (.inl hd)
  · exact .inr (.inr hd)

/-- A one-way candidate ending at another leaf always has the target
address. Its source may have been an unused address. -/
private theorem cases_possible {x y : Node V d} (h : y ∈ Trie.possible T x) :
    (root x = root y ∧ internal (T.frozen (root x)) (shape x) (shape y)) ∨
    ∃ c, shape x = tip () c ∧ shape y = tip () (T.code (root y) (root x)) ∧
      root y = T.peer (root x) c := by
  rcases x with v | ⟨v, j, c⟩
  · exact .inl ((at_root T v y).mp h)
  simp only [Trie.possible, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with hu | hd
  · obtain ⟨hr, he⟩ := (eq_up T _ _ _ _).mp hu
    exact .inl ⟨hr, .inl he⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = Trie.down T v j c b := hd.elim (fun e => ⟨false, e⟩) (fun e => ⟨true, e⟩)
  induction j using Fin.lastCases with
  | last =>
    simp only [Trie.down, Fin.lastCases_last, Trie.branch, Trie.address_last]
    exact .inr ⟨c, rfl, rfl, rfl⟩
  | cast i =>
    simp only [Trie.down, Fin.lastCases_castSucc]
    exact .inl ⟨rfl, .inr ⟨i, b, rfl, rfl⟩⟩

theorem adj_near (hs : ∀ v, v ∈ T.near v) {x y : Node V d} (h : y ∈ T.adj x) :
    root y ∈ T.near (root x) := by
  rcases cases_possible T (Finset.mem_filter.mp h).1 with ⟨hr, _⟩ | ⟨c, _, _, he⟩
  · rw [hr]; exact hs _
  · rw [he, Trie.peer]
    split
    · rename_i he
      exact he.choose_spec.1
    · exact hs _

theorem adj_iff {x y : Node V d} (h : root y ∈ T.near (root x)) :
    y ∈ T.adj x ↔ traceAdj (root x = root y) (T.frozen (root x)) (T.frozen (root y))
      (T.code (root x) (root y)) (T.code (root y) (root x))
      (lift (fun _ => ()) x) (lift (fun _ => ()) y) := by
  constructor
  · intro he
    obtain ⟨hx, hy⟩ := Finset.mem_filter.mp he
    rcases cases_possible T hx with ⟨e, hx⟩ | ⟨c, hx, hy', _⟩ <;>
      rcases cases_possible T hy with ⟨_, hy⟩ | ⟨b, hy, hx', _⟩
    · exact .inl ⟨e, hx, hy⟩
    · rw [hx', hy] at hx
      exact (no_tip _ _ _ hx).elim
    · rw [hy', hx] at hy
      exact (no_tip _ _ _ hy).elim
    · exact .inr ⟨hx', hy'⟩
  · rintro (⟨e, hx, hy⟩ | ⟨hx, hy⟩)
    · exact Finset.mem_filter.mpr ⟨of_internal T e hx, of_internal T e.symm hy⟩
    · have he := T.join h
      simp only [Trie.branch, Trie.address_last] at he
      exact (tip_eq x hx).symm ▸ (tip_eq y hy).symm ▸ he

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Children
end

/-!
# Short intrinsic names for bundles

A key alias can be reused in distant footprints. Seam and station
names need only distinguish the contacts of a single cell.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open OAI.LinearAlgebra.MatrixExponent.Sphere.Order (Rules Signal)

variable {F U X E V K J Z A : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  (S : Sharing C a b Y)

def uses (v : V) (e : E) := S.src e = v ∨ S.dst e = v

structure Marking (J Z A : Type) where
  mark : V → J
  number : Place C → Z
  key : K → A
  atCell : ∀ i j, i.1 = j.1 → number i = number j → i = j
  atKey : ∀ v, Set.InjOn key (S.seen v)
  across : ∀ e i j, i ∈ S.seen (S.src e) → j ∈ S.seen (S.dst e) → key i = key j → i = j
  marks : ∀ e, mark (S.src e) = mark (S.dst e) → S.src e = S.dst e
  seams : ∀ v e f, uses S v e → uses S v f →
    (mark (S.src e), mark (S.dst e)) = (mark (S.src f), mark (S.dst f)) → e = f
  ports : ∀ v e, uses S v e → ∃ z, (e, z) ∈ (C v).ports

abbrev Spot (J Z : Type) (M : ℕ) := J × (Z ⊕ (Bool ⊕ (Fin M ⊕ Fin M)))
abbrev Lane (J Z A : Type) (M : ℕ) :=
  (A × (J ⊕ (J × J) ⊕ (J × Z))) ⊕ ((J × J) × Fin M) ⊕ Layout.Grid M (J × Z)

namespace Marking
variable {S} (m : Marking S J Z A)

def edge (e : E) := (m.mark (S.src e), m.mark (S.dst e))
def row (i : Place C) := (m.mark i.1, m.number i)

def spot : S.Position → Spot J Z M
  | .inl (.inl i) => (m.mark i.1, .inl (m.number i))
  | .inl (.inr (.inl v)) => (m.mark v, .inr (.inl false))
  | .inl (.inr (.inr v)) => (m.mark v, .inr (.inl true))
  | .inr (.inl (v, j)) => (m.mark v, .inr (.inr (.inl j)))
  | .inr (.inr (v, j)) => (m.mark v, .inr (.inr (.inr j)))

def ordinary {k : K} : S.Line k → J ⊕ (J × J) ⊕ (J × Z)
  | .inl v => .inl (m.mark v.val)
  | .inr (.inl e) => .inr (.inl (m.edge e.val))
  | .inr (.inr i) => .inr (.inr (m.row i.val))

def lane : Rules.Line S → Lane J Z A M
  | .inl ⟨k, v⟩ => .inl (m.key k, m.ordinary v)
  | .inr (.inl (e, j)) => .inr (.inl (m.edge e, j))
  | .inr (.inr i) => .inr (.inr (Layout.Grid.map m.row i))

def contains (v : V) : Rules.Line S → Prop
  | .inl ⟨_, .inl i⟩ => i.val = v
  | .inl ⟨_, .inr (.inl i)⟩ => uses S v i.val
  | .inl ⟨_, .inr (.inr i)⟩ => i.val.1 = v
  | .inr (.inl (e, _)) => uses S v e
  | .inr (.inr i) => (Layout.Grid.point i).1 = v

theorem known (v : V) (k : K) (i : S.Line k) (h : contains v (.inl ⟨k, i⟩)) : k ∈ S.seen v := by
  rcases i with i|i|i
  · exact h ▸ i.property
  · rcases h with h|h
    · exact h ▸ i.property.1
    · exact h ▸ i.property.2
  · exact h ▸ S.within i.val i.property

private theorem same_row {v : V} {i j : Place C} (hi : i.1 = v) (hj : j.1 = v)
    (h : m.row i = m.row j) : i = j :=
  m.atCell _ _ (hi.trans hj.symm) (congrArg Prod.snd h)

theorem lane_inj (v : V) (e f : Rules.Line S) (he : contains v e) (hf : contains v f)
    (eq : m.lane e = m.lane f) : e = f := by
  rcases e with ⟨k, e⟩|⟨i, j⟩|i <;> rcases f with ⟨l, f⟩|⟨u, v'⟩|u
  all_goals simp only [lane, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at eq
  · have hk : k = l := m.atKey v (known v k e he) (known v l f hf) eq.1
    subst l
    have h := eq.2
    rcases e with i|i|i <;> rcases f with j|j|j
    all_goals simp only [ordinary, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · rw [Subtype.ext (he.trans hf.symm)]
    · rw [Subtype.ext (m.seams v _ _ he hf h)]
    · rw [Subtype.ext (m.same_row he hf h)]
  · rw [m.seams v _ _ he hf eq.1, eq.2]
  · rcases i with ⟨i, j⟩|⟨i, j⟩ <;> rcases u with ⟨u, w⟩|⟨u, w⟩
    all_goals simp [Layout.Grid.map] at eq
    all_goals rw [m.same_row (i := i) (j := u) he hf eq.1, eq.2]

theorem home_mark (v : S.Position) : (m.spot v).1 = m.mark (S.home v) := by
  rcases v with ((i|i|i)|(i|i)) <;> rfl

theorem spot_inj {v w : S.Position} (hv : S.home v = S.home w) (he : m.spot v = m.spot w) : v = w := by
  rcases v with ((v|v|v)|(⟨v, i⟩|⟨v, i⟩)) <;> rcases w with ((w|w|w)|(⟨w, j⟩|⟨w, j⟩))
  all_goals simp only [spot, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false] at he
  · rw [m.atCell _ _ hv he.2]
  · exact congrArg (fun z => Sum.inl (Sum.inr (Sum.inl z))) hv
  · exact congrArg (fun z => Sum.inl (Sum.inr (Sum.inr z))) hv
  · change v = w at hv
    rw [hv, he.2]
  · change v = w at hv
    rw [hv, he.2]

variable [Field F] [Fintype E] [Fintype V] [Fintype K] {e : E → ℕ} (p : Profile C e) (P : ℕ)

theorem contains_iff (v : V) (i : Rules.Line S) :
    contains v i ↔ S.home ((S.backdrop.emitted p P).src i) = v ∨
      S.home ((S.backdrop.emitted p P).dst i) = v := by
  rcases i with ⟨k, j|j|j⟩ | ⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩
  · exact ⟨Or.inl, fun h => h.elim id id⟩
  · rfl
  · exact ⟨Or.inl, fun h => h.elim id id⟩
  · rfl
  · exact ⟨Or.inl, fun h => h.elim id id⟩
  · exact ⟨Or.inl, fun h => h.elim id id⟩

theorem of_touch (v : S.Position) (i : Rules.Line S) (h : touches (S.backdrop.emitted p P) v i) :
    contains (S.home v) i :=
  (contains_iff p P _ _).mpr (h.imp (congrArg S.home) (congrArg S.home))

theorem unique : Unique (S.backdrop.emitted p P) m.lane :=
  fun v i j hi hj => m.lane_inj (S.home v) i j (of_touch p P v i hi) (of_touch p P v j hj)

private theorem ends_mark (i : Rules.Line S) :
    m.mark (S.home ((S.backdrop.emitted p P).src i)) = m.mark (S.home ((S.backdrop.emitted p P).dst i)) →
      S.home ((S.backdrop.emitted p P).src i) = S.home ((S.backdrop.emitted p P).dst i) := by
  rcases i with ⟨k, j|j|j⟩ | ⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩
  · exact fun _ => rfl
  · exact m.marks _
  · exact fun _ => rfl
  · exact m.marks _
  · exact fun _ => rfl
  · exact fun _ => rfl

theorem reflect (v : S.Position) (i : Rules.Line S) (hi : contains (S.home v) i) (s : Bool)
    (he : m.spot (side (S.backdrop.emitted p P) s i) = m.spot v) :
    side (S.backdrop.emitted p P) s i = v := by
  refine m.spot_inj ?_ he
  have hh := congrArg Prod.fst he
  rw [home_mark, home_mark] at hh
  rcases (contains_iff p P _ _).mp hi with hi|hi <;> cases s
  · exact hi
  · exact (m.ends_mark p P i ((congrArg m.mark hi).trans hh.symm)).symm.trans hi
  · exact (m.ends_mark p P i (hh.trans (congrArg m.mark hi).symm)).trans hi
  · exact hi

theorem same (v : S.Position) : Same (G := S.backdrop.emitted p P) m.spot v :=
  fun i hi => m.reflect p P v i (of_touch p P v i hi)

end Marking
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-! Both endpoints of a logical bundle are encoded in its short name. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open OAI.LinearAlgebra.MatrixExponent.Sphere.Order

variable {F U X E V K J Z A : Type} {M r t : ℕ}

namespace Spot
def station (j : J) (z : Z) : Spot J Z M := (j, .inl z)
def hub (j : J) : Spot J Z M := (j, .inr (.inl false))
def storage (j : J) : Spot J Z M := (j, .inr (.inl true))
def first (j : J) (k : Fin M) : Spot J Z M := (j, .inr (.inr (.inl k)))
def second (j : J) (k : Fin M) : Spot J Z M := (j, .inr (.inr (.inr k)))
end Spot

namespace Lane
def store (k : A) (v : J) : Lane J Z A M := .inl (k, .inl v)
def relay (k : A) (e : J × J) : Lane J Z A M := .inl (k, .inr (.inl e))
def reader (k : A) (v : J) (i : Z) : Lane J Z A M := .inl (k, .inr (.inr (v, i)))
def seam (e : J × J) (j : Fin M) : Lane J Z A M := .inr (.inl (e, j))
def left (v : J) (i : Z) (j : Fin M) : Lane J Z A M := .inr (.inr (.inl ((v, i), j)))
def right (v : J) (i : Z) (j : Fin M) : Lane J Z A M := .inr (.inr (.inr ((v, i), j)))

def ends : Lane J Z A M → Spot J Z M × Spot J Z M
  | .inl (_, .inl v) => (.hub v, .storage v)
  | .inl (_, .inr (.inl (v, w))) => (.hub v, .hub w)
  | .inl (_, .inr (.inr (v, i))) => (.hub v, .station v i)
  | .inr (.inl ((v, w), j)) => (.first v j, .first w j)
  | .inr (.inr (.inl ((v, i), j))) => (.station v i, .first v j)
  | .inr (.inr (.inr ((v, i), j))) => (.station v i, .second v j)

def side (l : Lane J Z A M) (b : Bool) := cond b l.ends.2 l.ends.1

end Lane

abbrev Details (α : Type) := ℕ × Decoder α
abbrev Item (M r t : ℕ) (J Z A : Type) := Lane J Z A M × Details (Signal M r t)

def Item.arc (i : Item M r t J Z A) : Arc (Signal M r t) (Lane J Z A M) (Spot J Z M) :=
  ⟨i.1, i.1.side, i.2.1, i.2.2⟩

def keyInfo (k : Details (Surface.Stage.Symbol (M * t))) : Details (Signal M r t) :=
  (k.1, k.2.map Signal.key)

def frontInfo (e : ℕ) : Details (Signal M r t) := (Chunk.width r e, frontDecode M r t e)
def backInfo (e : ℕ) : Details (Signal M r t) := (Chunk.width t e, backDecode M r t e)

namespace Marking
variable {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} (m : Marking S J Z A) (L : Rules S) {e : E → ℕ} (p : Profile C e) (P : ℕ)

def info : Rules.Line S → Details (Signal M r t)
  | .inl i => keyInfo (Y.width i.1, L.signal i.1)
  | .inr (.inl (i, j)) => frontInfo ((p.1 (.inl i)).val j)
  | .inr (.inr (.inl (i, j))) => frontInfo ((p.1 (.inr i)).val j)
  | .inr (.inr (.inr (i, j))) => backInfo ((p.2 i).val j)

def record (i : Rules.Line S) : Item M r t J Z A := (m.lane i, info L p i)

variable [Field F] [Fintype E] [Fintype V] [Fintype K]

theorem side_eq (i : Rules.Line S) (b : Bool) :
    (m.lane i).side b = m.spot (side (S.backdrop.emitted p P) b i) := by
  rcases i with ⟨k, j|j|j⟩ | ⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩ <;> cases b <;> rfl

theorem arc_eq (i : Rules.Line S) :
    (m.record L p i).arc = arc (L.script p P) m.lane m.spot i := by
  have h : info L p i = ((S.backdrop.emitted p P).width i, (L.script p P).signal i) := by
    rcases i with i | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩
    · exact Prod.ext rfl (decode_comp (Y.code i.1) (L.tag i.1) Signal.key).symm
    all_goals rfl
  unfold record Item.arc
  rw [h]
  exact congrArg (fun f => Arc.mk _ f _ _) (funext (m.side_eq p P i))

end Marking
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-!
# Terminal cell data

One cell's station and seam lists are in their original order. The
only extra variable information from outside that cell is membership
of key aliases in the footprints of neighboring cells.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open OAI.LinearAlgebra.MatrixExponent.Sphere.Order

structure Row (F Z A : Type) (M r t : ℕ) where
  number : Z
  point : F
  ext : Bool → ℕ
  reads : List A
  visible : Finset A
  label : Surface.Stage.Label F (M * r) (M * t)
  first : Fin M → ℕ
  second : Fin M → ℕ

structure Port (F J : Type) (M : ℕ) where
  edge : J × J
  point : F
  energy : Fin M → ℕ

structure Sheet (F J Z A : Type) (M r t : ℕ) where
  mark : J
  rows : List (Row F Z A M r t)
  ports : List (Port F J M)
  catalog : Finset (A × Details (Surface.Stage.Symbol (M * t)))

variable {F U X E V K J Z A : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y}

namespace Marking
variable (m : Marking S J Z A) (L : Rules S) {e : E → ℕ} (p : Profile C e)

def rowData (i : Place C) : Row F Z A M r t :=
  ⟨m.number i, (item C i).pos, fun s => cond s (L.right.ports i).length (L.left.ports i).length,
    (L.reads i).map m.key, (S.reads i).image m.key, L.label i,
    fun j => ((p.1 (.inr i)).val j).val, fun j => ((p.2 i).val j).val⟩

def portData (i : E × F) : Port F J M :=
  ⟨m.edge i.1, i.2, fun j => ((p.1 (.inl i.1)).val j).val⟩

def entry (k : K) := (m.key k, Y.width k, L.signal k)

def sheet (v : V) : Sheet F J Z A M r t :=
  ⟨m.mark v, (secondList C v).map (m.rowData L p), (C v).ports.map (m.portData p),
    (S.seen v).image (m.entry L)⟩

theorem row_mem (i : Place C) : m.rowData L p i ∈ (m.sheet L p i.1).rows := by
  apply List.mem_map_of_mem
  exact List.mem_map.mpr ⟨i.2, List.mem_finRange _, rfl⟩

theorem row_spec {v} {i : Row F Z A M r t} (h : i ∈ (m.sheet L p v).rows) :
    ∃ j, j.1 = v ∧ m.rowData L p j = i := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
  exact ⟨_, rfl, rfl⟩

def Observes (v : V) (known : J → A → Prop) : Prop :=
  ∀ i, uses S v i → ∀ k ∈ S.seen v,
    (known (m.mark (S.src i)) (m.key k) ↔ k ∈ S.seen (S.src i)) ∧
    (known (m.mark (S.dst i)) (m.key k) ↔ k ∈ S.seen (S.dst i))

theorem observes (v : V) (known : J → A → Prop)
    (h : ∀ i, uses S v i → ∀ u, uses S u i → ∀ x, known (m.mark u) x ↔ x ∈ (S.seen u).image m.key) :
    m.Observes v known := by
  intro i hi k hk
  have one (u : V) (hu : uses S u i) : known (m.mark u) (m.key k) ↔ k ∈ S.seen u := by
    rw [h i hi u hu, Finset.mem_image]
    refine ⟨fun ⟨j, hj, he⟩ => ?_, fun h => ⟨k, h, rfl⟩⟩
    have hx : k = j := by
      rcases hi with rfl | rfl <;> rcases hu with rfl | rfl
      · exact m.atKey _ hk hj he.symm
      · exact m.across i _ _ hk hj he.symm
      · exact (m.across i _ _ hj hk he).symm
      · exact m.atKey _ hk hj he.symm
    rwa [hx]
  exact ⟨one _ (.inl rfl), one _ (.inr rfl)⟩

end Marking

namespace Sheet
variable (c : Sheet F J Z A M r t) (known : J → A → Prop)

inductive Holds : Item M r t J Z A → Prop
  | store (k) : k ∈ c.catalog → Holds (.store k.1 c.mark, keyInfo k.2)
  | relay (k z) : k ∈ c.catalog → z ∈ c.ports → known z.edge.1 k.1 → known z.edge.2 k.1 →
      Holds (.relay k.1 z.edge, keyInfo k.2)
  | reader (k i) : k ∈ c.catalog → i ∈ c.rows → k.1 ∈ i.visible →
      Holds (.reader k.1 c.mark i.number, keyInfo k.2)
  | seam (z j) : z ∈ c.ports → Holds (.seam z.edge j, frontInfo (z.energy j))
  | left (i j) : i ∈ c.rows → Holds (.left c.mark i.number j, frontInfo (i.first j))
  | right (i j) : i ∈ c.rows → Holds (.right c.mark i.number j, backInfo (i.second j))

end Sheet
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-! # Exact coverage of the incident logical wires by the cell data -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open OAI.LinearAlgebra.MatrixExponent.Sphere.Order

variable {F U X E V K J Z A : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y}

def Sheet.lines (c : Sheet F J Z A M r t) (known : J → A → Prop) (s : Spot J Z M) :=
  {w | ∃ i, c.Holds known i ∧ i.arc = w ∧ (w.side false = s ∨ w.side true = s)}

namespace Marking
variable (m : Marking S J Z A) (L : Rules S) {e : E → ℕ} (p : Profile C e)
  (v : V) (known : J → A → Prop) (hk : m.Observes v known)

include hk

private theorem holds_of_contains (i : Rules.Line S) (he : contains v i) :
    (m.sheet L p v).Holds known (m.record L p i) := by
  have km (k : K) (h : k ∈ S.seen v) : m.entry L k ∈ (m.sheet L p v).catalog :=
    Finset.mem_image_of_mem _ h
  have pm (i : E) (h : uses S v i) : ∃ z, m.portData p (i, z) ∈ (m.sheet L p v).ports := by
    obtain ⟨z, hz⟩ := m.ports v i h
    exact ⟨z, List.mem_map_of_mem hz⟩
  rcases i with ⟨k, j⟩ | ⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩
  · have hu := Marking.known v k j he
    rcases j with j | j | j
    · change j.val = v at he
      subst v
      exact .store (m.entry L k) (km k hu)
    · obtain ⟨z, hz⟩ := pm _ he
      obtain ⟨hs, ht⟩ := hk _ he k hu
      exact .relay (m.entry L k) (m.portData p (j.val, z)) (km k hu) hz
        (hs.mpr j.property.1) (ht.mpr j.property.2)
    · change j.val.1 = v at he
      subst v
      exact .reader (m.entry L k) (m.rowData L p j.val) (km k hu) (m.row_mem L p j.val)
        (Finset.mem_image_of_mem m.key j.property)
  · obtain ⟨z, hz⟩ := pm _ he
    exact .seam (m.portData p (i, z)) x hz
  · change i.1 = v at he
    subst v
    exact .left (m.rowData L p i) x (m.row_mem L p i)
  · change i.1 = v at he
    subst v
    exact .right (m.rowData L p i) x (m.row_mem L p i)

theorem holds (i : Item M r t J Z A) :
    (m.sheet L p v).Holds known i ↔ ∃ j, contains v j ∧ m.record L p j = i := by
  refine ⟨fun h => ?_, fun ⟨j, hj, he⟩ => he ▸ m.holds_of_contains L p v known hk j hj⟩
  cases h with
  | store k hm =>
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨.inl ⟨i, .inl ⟨v, hi⟩⟩, rfl, rfl⟩
  | relay k z hm hz h₁ h₂ =>
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
    have hs := S.meets v j hj
    obtain ⟨hs', ht'⟩ := hk _ hs i hi
    exact ⟨.inl ⟨i, .inr (.inl ⟨j.1, hs'.mp h₁, ht'.mp h₂⟩)⟩, hs, rfl⟩
  | reader k x hm hx hr =>
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨j, rfl, rfl⟩ := m.row_spec L p hx
    obtain ⟨l, hl, hli⟩ := Finset.mem_image.mp hr
    have he : l = i := m.atKey _ (S.within j hl) hi hli
    subst l
    exact ⟨.inl ⟨i, .inr (.inr ⟨j, hl⟩)⟩, rfl, rfl⟩
  | seam z k hz =>
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
    exact ⟨.inr (.inl (j.1, k)), S.meets v j hj, rfl⟩
  | left x k hx =>
    obtain ⟨j, rfl, rfl⟩ := m.row_spec L p hx
    exact ⟨.inr (.inr (.inl (j, k))), rfl, rfl⟩
  | right x k hx =>
    obtain ⟨j, rfl, rfl⟩ := m.row_spec L p hx
    exact ⟨.inr (.inr (.inr (j, k))), rfl, rfl⟩

omit hk
variable [Field F] [Fintype E] [Fintype V] [Fintype K]

theorem lines (P : ℕ) (z : S.Position) (hz : m.Observes (S.home z) known) :
    (m.sheet L p (S.home z)).lines known (m.spot z) = cloud (L.script p P) m.lane m.spot z := by
  ext c
  constructor
  · rintro ⟨i, hi, rfl, h⟩
    obtain ⟨j, hj, rfl⟩ := (m.holds L p _ _ hz _).mp hi
    rw [m.arc_eq L p P] at h ⊢
    exact ⟨j, h.imp (m.reflect p P z j hj false) (m.reflect p P z j hj true), rfl⟩
  · rintro ⟨i, h, rfl⟩
    exact ⟨_, m.holds_of_contains L p _ _ hz _ (of_touch p P _ _ h), m.arc_eq L p P i,
      h.imp (congrArg m.spot) (congrArg m.spot)⟩

end Marking
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-! # Printing equality constraints on all the hub's ordinary wires -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open OAI.LinearAlgebra.MatrixExponent.Sphere.Order

variable {F U X E V K J Z A : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y}

def Sheet.hub (c : Sheet F J Z A M r t) (known : J → A → Prop) :
    Set (Lane J Z A M × Lane J Z A M) :=
  {p | ∃ k j data, c.Holds known (.inl (k, j), data) ∧ p = (.inl (k, j), Lane.store k c.mark)}

namespace Marking
variable [Fintype E] [Fintype V] [Fintype K]

private theorem contacts_iff (v : V) (i : S.Edge) :
    i ∈ contacts S v ↔ contains v (.inl i : Rules.Line S) := by
  simp only [contacts, Finset.mem_filter, Finset.mem_univ, true_and]
  have eq : S.source i = .inr (.inl v) ∨ S.target i = .inr (.inl v) ↔
      contains v (.inl i : Rules.Line S) := by
    rcases i with ⟨k, j|j|j⟩ <;> simp [Sharing.source, Sharing.start, Sharing.target, contains, uses]
  rw [eq]
  exact ⟨And.right, fun h => ⟨known v i.1 i.2 h, h⟩⟩

variable (m : Marking S J Z A) (L : Rules S) {e : E → ℕ} (p : Profile C e)
  (v : V) (seen : J → A → Prop) (hk : m.Observes v seen)

private def keyLane (i : S.Edge) := m.lane (.inl i)

include hk in
private theorem pairs_eq :
    {i | ∃ j ∈ (contacts S v).attach.toList.map (mates S v), Prod.map m.keyLane m.keyLane j = i} =
      (m.sheet L p v).hub seen := by
  ext i
  constructor
  · rintro ⟨_, h, rfl⟩
    obtain ⟨⟨⟨k, j⟩, hj⟩, _, rfl⟩ := List.mem_map.mp h
    refine ⟨m.key k, m.ordinary j, keyInfo (Y.width k, L.signal k), ?_, rfl⟩
    exact (m.holds L p _ _ hk _).mpr ⟨.inl ⟨k, j⟩, (contacts_iff v _).mp hj, rfl⟩
  · rintro ⟨k, j, data, he, rfl⟩
    obtain ⟨e, hc, eq⟩ := (m.holds L p _ _ hk _).mp he
    have h : m.lane e = .inl (k, j) := congrArg Prod.fst eq
    rcases e with ⟨a, e⟩ | ⟨i, j'⟩ | i
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj h)
      let t : ↥(contacts S v) := ⟨⟨a, e⟩, (contacts_iff v _).mpr hc⟩
      exact ⟨mates S v t, List.mem_map_of_mem (by simp), rfl⟩
    all_goals cases h

include hk in
theorem hub_eq [Field F] (P : ℕ) :
    policy (L.script p P) m.lane (.inl (.inr (.inl v))) = tests ((m.sheet L p v).hub seen) := by
  change operation checkPairs (((hubReads S v).map Sum.inl).map m.lane) = _
  rw [List.map_map]
  change operation checkPairs ((pairs _).map m.keyLane) = _
  rw [reindex_pairs, m.pairs_eq L p v seen hk]

end Marking
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-!
# Shape ownership

Store the two station shapes at the station's cell. A seam shape
belongs to its source cell and is indexed by its destination color.
The other end reads this same value.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Classical

abbrev Axis (J Z : Type) := J ⊕ (Bool × Z)

variable {F U X E V K J Z A I : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y}

abbrev ShapeID (C : V → Surface.Cell F (M * r) (M * t) U E X) := First C ⊕ Place C

def cost (C : V → Surface.Cell F (M * r) (M * t) U E X) (e : E → ℕ) : ShapeID C → ℕ :=
  Sum.elim (firstEnergy C e) (secondEnergy C)

def halves (C : V → Surface.Cell F (M * r) (M * t) U E X) (e : E → ℕ) :
    Layout.Shapes M (cost C e) ≃ Profile C e := Equiv.sumPiEquivProdPi _

namespace Marking
variable (m : Marking S J Z A)

def address : ShapeID C → V × Axis J Z
  | .inl (.inl i) => (S.src i, .inl (m.mark (S.dst i)))
  | .inl (.inr i) => (i.1, .inr (false, m.number i))
  | .inr i => (i.1, .inr (true, m.number i))

theorem address_injective : Function.Injective m.address := by
  rintro ((i|i)|i) ((j|j)|j) h
  all_goals simp only [address, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    true_and, false_and, and_false] at h
  · have := m.seams (S.src j) i j (.inl h.1) (.inl rfl) (Prod.ext (congrArg m.mark h.1) h.2)
    rw [this]
  · rw [m.atCell _ _ h.1 h.2]
  · rw [m.atCell _ _ h.1 h.2]

variable (loc : V ↪ I) (e : E → ℕ) {z : ℕ} (hz : ∀ j, cost C e j < 2 ^ z)

def shapeSeat : ShapeID C ↪ I × Axis J Z :=
  (show ShapeID C ↪ V × Axis J Z from ⟨m.address, m.address_injective⟩).trans
    (loc.prodMap (.refl _))

def select : Transcript.Selector (Profile C e) (I × Axis J Z → Digits M z) where
  write p := Pick.write (m.shapeSeat loc) _ hz ((halves C e).symm p)
  read c := ((Pick.selector (m.shapeSeat loc) _ hz).read c).map (halves C e)
  valid c p := by
    simp only [Option.map_eq_some_iff, Transcript.Selector.valid, ← Equiv.eq_symm_apply]
    simp [Pick.selector]

theorem select_some (c : I × Axis J Z → Digits M z) :
    ((m.select loc e hz).read c).isSome ↔ Pick.accepts (m.shapeSeat loc) (cost C e) c := by
  simp [select, Pick.selector]

theorem select_seam (p : Profile C e) (i : E) (j : Fin M) :
    ((m.select loc e hz).write p (loc (S.src i), .inl (m.mark (S.dst i))) j).val =
      ((p.1 (.inl i)).val j).val :=
  Pick.write_at (m.shapeSeat loc) _ hz ((halves C e).symm p) (.inl (.inl i)) j

theorem select_first (p : Profile C e) (i : Place C) (j : Fin M) :
    ((m.select loc e hz).write p (loc i.1, .inr (false, m.number i)) j).val =
      ((p.1 (.inr i)).val j).val :=
  Pick.write_at (m.shapeSeat loc) _ hz ((halves C e).symm p) (.inl (.inr i)) j

theorem select_second (p : Profile C e) (i : Place C) (j : Fin M) :
    ((m.select loc e hz).write p (loc i.1, .inr (true, m.number i)) j).val =
      ((p.2 i).val j).val :=
  Pick.write_at (m.shapeSeat loc) _ hz ((halves C e).symm p) (.inr i) j

end Marking
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-! # Matching the printed pattern to an ordered physical table -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Frame
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Coloring Assembly

variable {F α A : Type} [Field F] {a b : Wire} {u : ℕ} {G : Bundled F a b}
  {U : Engine F A} {r : U.scheme.format.obj} {N : Names G A U.d} {p : Order.Script G α}
  (H : Frame U r N p u)

private def applyBits (q : Assembly.Pattern F U.d 0 U.e) (j : B 0) (f : B U.e → ℕ → Bool) :=
  q.value j (fun s i => f s i.val)

private def tape (z : U.scheme.Pin r → Bool) (v : G.V) (s : B U.e) (k : ℕ) :=
  if h : k < U.scheme.width r (H.vertex v, s) then z ⟨(H.vertex v, s), ⟨k, h⟩⟩ else false

private theorem table_output (z : U.scheme.Pin r → Bool) (v : G.V) :
    U.scheme.table r (H.vertex v) (z ∘ U.scheme.port r (H.vertex v)) =
      (N.star p v).output U.ix u (H.tape z v) := by
  have h : U.scheme.table r (H.vertex v) (z ∘ U.scheme.port r (H.vertex v)) =
      applyBits (U := U) (U.scheme.pattern r (H.vertex v)) (H.vertex v).2.2 (H.tape z v) := by
    unfold Scheme.table applyBits
    congr 1
    funext s i
    unfold tape
    rw [dif_pos (show i.val < U.scheme.width r (H.vertex v, s) from i.isLt)]
    rfl
  rw [h, H.active]
  simp only [applyBits, Star.pattern]
  apply congrArg ((N.star p v).output U.ix u)
  funext s i
  have he : U.scheme.width r (H.vertex v, s) = ((N.star p v).desc U.ix u s).1 := by
    unfold Scheme.width; rw [H.active]; rfl
  unfold tape
  split_ifs <;> first | rfl | omega

theorem left (v : G.V) (j : Fin (p.left.ports v).length) :
    H.ends (.inl (.inl (p.left.enum.get v j))) = H.outer v false j :=
  H.at_end ⟨false, .inl ⟨v, j⟩⟩

theorem right (v : G.V) (j : Fin (p.right.ports v).length) :
    H.ends (.inr (.inl (p.right.enum.get v j))) = H.outer v true j :=
  H.at_end ⟨true, .inl ⟨v, j⟩⟩

theorem lbit (t : G.Bit) : H.ends (.inl (.inr t)) = H.inner false t.1 t.2 :=
  H.at_end ⟨false, .inr t⟩

theorem rbit (t : G.Bit) : H.ends (.inr (.inr t)) = H.inner true t.1 t.2 :=
  H.at_end ⟨true, .inr t⟩

private theorem read_out (z : U.scheme.Pin r → Bool) (v : G.V) (s : Bool) :
    (List.ofFn fun i : Fin ((N.star p v).ext s) => H.tape z v (U.ix (s, none)) i) =
      List.ofFn (fun i => z (H.outer v s i)) := by
  apply congrArg List.ofFn
  funext i
  rw [tape, dif_pos (show i.val < U.scheme.width r (H.exterior v s) by
    rw [(H.exterior_info v s).1]; exact i.isLt)]
  rfl

private def contents (z : U.scheme.Pin r → Bool) (v : G.V) :=
  (N.star p v).body U.ix u (H.tape z v)

private theorem contents_at (z : U.scheme.Pin r → Bool) (s : Bool) (e : G.E) :
    H.contents z (side G s e) s (N.lane e) = List.ofFn (fun i => z (H.inner s e i)) := by
  unfold contents Star.body
  rw [N.link_at]
  apply congrArg List.ofFn
  funext i
  rw [dif_pos ((H.unit_lt e i).trans_le (H.bound e))]
  change H.tape z _ (H.unit s e (H.unitIndex e i)).2 _ = _
  have hj := (H.inner s e i).2.isLt
  unfold tape
  split_ifs with hh
  swap
  · exact (hh hj).elim
  rfl

private theorem local_congr (s : Order.Script G α) (v : G.V) (x y : List Bool) (f g : G.E → Option α)
    (h : ∀ e, G.src e = v ∨ G.dst e = v → f e = g e) :
    s.localValue v x y f = s.localValue v x y g := by
  have hc : (∀ e, G.src e = v → f e ≠ none) ↔ ∀ e, G.src e = v → g e ≠ none :=
    forall₂_congr fun e he => by rw [h e (.inl he)]
  have hr : (∀ e ∈ s.reads v, f e ≠ none) ↔ ∀ e ∈ s.reads v, g e ≠ none :=
    forall₂_congr fun e he => by rw [h e (s.incident _ _ he)]
  have hv : (s.reads v).filterMap f = (s.reads v).filterMap g :=
    List.filterMap_congr fun e he => h e (s.incident _ _ he)
  simp only [Order.Script.localValue, hc, hr, hv]

theorem value (z : U.scheme.Pin r → Bool) (v : G.V) :
    U.scheme.table r (H.vertex v) (z ∘ U.scheme.port r (H.vertex v)) =
      p.drawing.diagram.weight v ((z ∘ H.ends) ∘ .inl) ((z ∘ H.ends) ∘ .inr) := by
  rw [H.table_output, p.weight_eq]
  unfold Star.output
  simp only [H.read_out]
  have hl : List.ofFn (fun i => z (H.outer v false i)) =
      (p.left.ports v).map (fun i => z (H.ends (.inl (.inl i)))) := by
    rw [← p.left.values]
    exact congrArg List.ofFn (funext fun i => congrArg z (H.left v i).symm)
  have hr : List.ofFn (fun i => z (H.outer v true i)) =
      (p.right.ports v).map (fun i => z (H.ends (.inr (.inl i)))) := by
    rw [← p.right.values]
    exact congrArg List.ofFn (funext fun i => congrArg z (H.right v i).symm)
  rw [hl, hr]
  apply local_congr
  intro e he
  change p.signal e (H.contents z v (decide (G.src e ≠ v)) (N.lane e)) = _
  by_cases h : G.src e = v
  · subst v
    have hh := H.contents_at z false e
    change H.contents z (G.src e) false _ = _ at hh
    simp only [Order.Script.token, ne_eq, not_true_eq_false, decide_false, ite_true, hh, Function.comp_apply, H.lbit]
  · have hv := he.resolve_left h
    subst v
    have hh := H.contents_at z true e
    change H.contents z (G.dst e) true _ = _ at hh
    simp only [Order.Script.token, ne_eq, h, not_false_eq_true, decide_true, ite_false, hh, Function.comp_apply, H.rbit]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Frame
end

/-! # Capacity and energy bounds for indexed station tables -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input.FinalBounds
open Sphere SphereScale Surface
open Sphere.Layout (Alphabet Key Sharing Place)
open scoped Classical

variable {F Z X : Type} [Field F] {x y : Wire} {h D T b d g M r t σ j : ℕ} {W : ℝ}
  {P : Input F x y h D T (d * b) g W} {Y : Alphabet P.Occupied}
  {s : Stage F (M * r) (M * t) Z P.Occupied P.grid.Seam X} {Q : Key.Source Y x y s}
  (bound : P.FinalBounds Q σ j) (sc : Scales g σ D T j b d)

omit [Field F] in
include bound sc in
theorem shape_bound (i : Print.ShapeID s.scene.cell) : Print.cost s.scene.cell s.scene.level i ≤
    depth σ D g j (d * b) := by
  rcases i with ((i|i)|i)
  · exact (bound.seamEnergy i).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ sc.pos))
  · exact ((Nat.le_mul_of_pos_left _ sc.pos).trans (Nat.le_add_right _ _)).trans (bound.energy i)
  · exact (Nat.le_add_left _ _).trans (bound.energy i)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input.FinalBounds

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo
open Classical Rounds
variable {F U X E V K : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k σ j B m : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} {thin : Place C → Prop} {selector : K → Prop}
  [Fintype E] [Fintype V] [Fintype K]

omit [Fintype K] in
theorem Raw.with_steer (hr : G.Raw σ j B m e thin selector) (s : Steering P.adj (D ^ k)) :
    ({G with steer := s} : S.Geo P k).Raw σ j B m e thin selector :=
  ⟨hr.occupied, hr.seams, hr.seamEnergy, hr.energy, hr.collected, hr.collectors, hr.exterior, hr.square,
    hr.light, hr.heavy, hr.auxiliary, hr.residue, hr.keys, hr.keyWidth, hr.selectorWidth, hr.reads⟩

variable [Field F] {n u A : ℕ} (hD : D = 2 ^ n) (hd : 4 ≤ D) (hu : 0 < u)
  (p : Profile C e) (hs : Concentrated P (G.output hD hd p j hu) A n σ)

include hs in
theorem capacity (hA : 1 ≤ A) {cap : ℕ} (hc : A * D * T ≤ u * cap) (i : (S.backdrop.emitted p j).E) :
    Diagram.padWidth u ((S.backdrop.emitted p j).width i) / u ≤ cap := by
  let H := G.layout hD hd p j
  let B := S.backdrop.emitted p j
  have he := H.arity_max (G.external hD hd p j) hu hs (by omega) hA (.inl (B.src i))
  have h₁ := Fanout.source_arity (B.pad u) i
  have h₂ := Routes.old_arity (H.pad u).route (B.src i)
  have hw : Diagram.padWidth u (B.width i) ≤ u * cap := h₁.trans (h₂.ge.trans (he.trans hc))
  exact (Nat.div_le_div_right hw).trans_eq (Nat.mul_div_cancel_left _ hu)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Presentation -/

/-! # A directed, unit-width presentation of the full ordered diagram -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Frame
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Coloring Assembly

variable {F α A : Type} [Field F] {a b : Wire} {u : ℕ} {G : Bundled F a b}
  {U : Engine F A} {r : U.scheme.format.obj} {N : Names G A U.d} {p : Order.Script G α}
  (H : Frame U r N p u)

def seating : Seating U.scheme r p.drawing.diagram where
  vertex := H.vertex
  ends := H.ends
  station := H.owner
  value := H.value
  empty v hv t := by
    have he (q : Assembly.Pattern F U.d 0 U.e) (h : q = Star.vacant)
        (x : ∀ s, Fin (q.width v.2.2 s) → Bool) : q.value v.2.2 x = 1 := by subst q; rfl
    exact he _ (H.inactive v hv) _

def presentation : U.scheme.Presentation r p.drawing.diagram where
  toSeating := H.seating.seat
  proper := H.proper
  internal e := by
    rw [H.seating.ends_eq]
    change U.scheme.Joins r (H.ends (.inl (.inr e))) (H.ends (.inr (.inr e)))
    rw [H.lbit, H.rbit]
    exact ⟨(H.unit_info false e.1 _ (H.unit_lt _ e.2)).2.2, rfl⟩
  input i := by
    obtain ⟨⟨v, j⟩, rfl⟩ := p.left.enum.full.surjective i
    rw [H.seating.ends_eq]
    change U.scheme.peer r (H.ends (.inl (.inl (p.left.enum.get v j)))).1 = none
    rw [H.left v j]
    exact (H.exterior_info v false).2.2
  output i := by
    obtain ⟨⟨v, j⟩, rfl⟩ := p.right.enum.full.surjective i
    rw [H.seating.ends_eq]
    change U.scheme.peer r (H.ends (.inr (.inl (p.right.enum.get v j)))).1 = none
    rw [H.right v j]
    exact (H.exterior_info v true).2.2

theorem vertex_eq : H.presentation.vertex = H.vertex := rfl

theorem ends_eq : H.presentation.toSeating.ends = H.ends := H.seating.ends_eq

theorem directed : H.presentation.Directed := by
  intro q
  rw [H.ends_eq]
  exact H.directed_end q

include H in
theorem uniform (i : U.scheme.Span) (hi : (U.scheme.peer r i).isSome) : U.scheme.width r i = u := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hi
  obtain ⟨s, e, t, ht, rfl, _⟩ := H.peer_spec _ _ hj
  exact (H.unit_info s e t ht).1

theorem neighbor (v w : G.V) (i j : B U.e)
    (h : U.scheme.peer r (H.vertex v, i) = some (H.vertex w, j)) :
    (U.scheme.pattern r (H.vertex v)).peer 0 i = some (N.near v w, 0, j) := by
  obtain ⟨s, e, l, hl, hi, hj⟩ := H.peer_spec _ _ h
  obtain ⟨hv, rfl⟩ := Prod.mk.inj hi
  obtain ⟨hw, rfl⟩ := Prod.mk.inj hj
  rw [H.vertex.injective hv, H.vertex.injective hw]
  exact H.unit_local s e l hl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Frame
end

/-! # A local printer for all the physical descendants of a station -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Coloring Classical

structure Inventory (F α A X : Type) where
  ext : Bool → ℕ
  lines : Set (Arc α A X)
  command : Policy F α A

variable {F X A α I V : Type} [Field F] {a b : Wire} {d z : ℕ} {G : Bundled F a b}
  {T : Trie V d}

def describe (p : Order.Script G α) (lane : G.E → A) (name : G.V → X) (v : G.V) :
    Inventory F α A X := ⟨Names.extSize p v, cloud p lane name v, policy p lane v⟩

def Inventory.star (c : Inventory F α A X) (x : Node X d) (u : ℕ) (w : Branch X d)
    (near : Node X d → Node X d → B z) : Star F (Layer A d) z :=
  printStar x (channels x w u c.lines) near (if x.isLeft then c.ext else fun _ => 0)
    (routePolicy x w c.lines c.command)

variable (H : Fanout G T I) (u : ℕ) (lane : G.E → A) (hu : Unique G lane)
  (idx : Node G.V d → Node G.V d → B z)

abbrev routeNames : Names (H.pad u).route.net (Layer A d) z := Unique.names (layer H u lane) (unique_layer H u lane hu) idx

/-- The inventory, branch assignments on its endpoints and neighbor
indices suffice for the whole star on any of the station's host slots. -/
theorem printed (p : Order.Script G α) (name : G.V → X) (v : Node G.V d)
    (hs : Same name (root v)) (w : Branch X d)
    (hf : ∀ e, touches G (root v) e → Follows H name w e)
    (near : Node X d → Node X d → B z)
    (hn : ∀ b e, side (H.pad u).route.net b e = v →
      near (lift name v) (lift name (side (H.pad u).route.net (!b) e)) =
        idx v (side (H.pad u).route.net (!b) e)) :
    (routeNames H u lane hu idx).star ((p.pad u).route (H.pad u).route) v =
      (describe p lane name (root v)).star (lift name v) u w near := by
  let N := routeNames H u lane hu idx
  let q := (p.pad u).route (H.pad u).route
  have h : Names.extSize q v = if (lift name v).isLeft then Names.extSize p (root v) else fun _ => 0 := by
    cases v <;> funext s <;> cases s <;> rfl
  calc
    _ = printStar (lift name v) (cloud q (layer H u lane) (lift name) v) near
        (Names.extSize q v) (policy q (layer H u lane) v) := by
      apply star_eq N q v (lift name) (unique_layer H u lane hu) (same_layer H u name v hs)
      intro b e he
      change _ = idx (side _ b e) (side _ (!b) e)
      rw [he]
      exact hn b e he
    _ = _ := by
      rw [h]
      unfold q
      rw [routed_cloud H u lane p name w v hs hf, policy_routed H u lane p name w hu v hs hf]
      rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-!
# Static local navigation

A guide remembers no long host names. It stores the short branch
addresses and neighbor indices between the possible slots of a cell
and its neighbors. These functions are shared across all blocks.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Coloring

variable {F V X Y I α A : Type} {d z : ℕ}

structure Guide (X : Type) (d z : ℕ) where
  branch : Branch X d
  next : Node X d → Node X d → B z

def Guide.make (T : Trie V d) (index : Node V d → Node V d → B z) (find : X → V) :
    Guide X d z where
  branch x y := T.address (find x) (find y)
  next x y := index (lift find x) (lift find y)

def Guide.emit [Field F] (W : Guide X d z) (v : Node X d) (u : ℕ)
    (p : Option (Inventory F α A X)) : Option (Star F (Layer A d) z) :=
  p.map (fun s => s.star v u W.branch W.next)

variable {a b : Wire} {G : Bundled F a b} {T : Trie V d} (H : Fanout G T I)
  (idx : Node V d → Node V d → B z)

def pointer (v w : Node G.V d) := idx (H.place v).1 (H.place w).1

def Locates (name : G.V → X) (find : X → V) (v : G.V) :=
  ∀ w, (w = v ∨ ∃ e, touches G v e ∧ touches G w e) → find (name w) = (H.site w).1

private theorem lift_name (name : G.V → X) (find : X → V) (v : Node G.V d)
    (h : find (name (root v)) = (H.site (root v)).1) :
    lift find (lift name v) = (H.place v).1 := by
  cases v with
  | inl v => exact congrArg Sum.inl h
  | inr v => exact congrArg (fun x => Sum.inr (x, v.2)) h

variable [Field F]

theorem print_local (u : ℕ) (lane : G.E → A) (hu : Unique G lane) (p : Order.Script G α)
    (name : G.V → X) (v : Node G.V d) (hs : Same name (root v))
    (find : X → V) (hf : Locates H name find (root v)) :
    (Guide.make T idx find).emit (lift name v) u (some (describe p lane name (root v))) =
      some ((routeNames H u lane hu (pointer H idx)).star ((p.pad u).route (H.pad u).route) v) := by
  let W := Guide.make T idx find
  have follows (e : G.E) (he : touches G (root v) e) : Follows H name W.branch e := by
    intro s
    change T.address (find (name _)) (find (name _)) = _
    have ht (s : Bool) := hf _ (.inr ⟨e, he, touches_side _ s e⟩)
    rw [ht, ht]
  have step b i (h : side (H.pad u).route.net b i = v) :
      W.next (lift name v) (lift name (side (H.pad u).route.net (!b) i)) =
        pointer H idx v (side (H.pad u).route.net (!b) i) := by
    let w := side (H.pad u).route.net (!b) i
    have hv : touches G (root v) i.1 := h ▸ end_root H u b i
    change idx (lift find (lift name v)) (lift find (lift name w)) = _
    rw [lift_name H name find v (hf _ (.inl rfl)),
      lift_name H name find w (hf _ (.inr ⟨i.1, hv, end_root H u (!b) i⟩))]
    rfl
  exact congrArg some (printed H u lane hu (pointer H idx) p name v hs W.branch follows W.next step).symm

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-! Local programs, including the order of all station and sphere operands. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open OAI.LinearAlgebra.MatrixExponent.Sphere.Order

variable {F U X E V K J Z A : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y}

def Sheet.get (c : Sheet F J Z A M r t) (z : Z) :=
  if h : ∃ i ∈ c.rows, i.number = z then some h.choose else none

theorem Sheet.get_spec (c : Sheet F J Z A M r t) {z : Z} {i} (h : c.get z = some i) :
    i ∈ c.rows ∧ i.number = z := by
  unfold get at h
  split_ifs at h with he
  exact Option.some.inj h ▸ he.choose_spec

def Row.operands (i : Row F Z A M r t) (v : J) : List (Lane J Z A M) :=
  i.reads.map (fun k => .reader k v i.number) ++ List.ofFn (Lane.left v i.number) ++
    List.ofFn (Lane.right v i.number)

namespace Sheet
variable [Field F] (c : Sheet F J Z A M r t) (P : ℕ)

def first (j : Fin M) : Policy F (Signal M r t) (Lane J Z A M) :=
  operation (chamber Signal.first
    (c.rows.map (fun i => i.point ^ P) ++ c.ports.map (fun i => i.point ^ P)))
    (c.rows.map (fun i => Lane.left c.mark i.number j) ++ c.ports.map (fun i => Lane.seam i.edge j))

def second (j : Fin M) : Policy F (Signal M r t) (Lane J Z A M) :=
  operation (chamber Signal.second (c.rows.map Row.point))
    (c.rows.map (fun i => Lane.right c.mark i.number j))

def job (known : J → A → Prop) (z : Spot J Z M) :
    Option ((Bool → ℕ) × Policy F (Signal M r t) (Lane J Z A M)) :=
  match z.2 with
  | .inl i => (c.get i).map (fun j => (j.ext, operation (load j.label) (j.operands c.mark)))
  | .inr (.inl false) => some (fun _ => 0, tests (c.hub known))
  | .inr (.inl true) => some (fun _ => 0, operation (fun _ _ _ => 1) [])
  | .inr (.inr (.inl j)) => some (fun _ => 0, c.first P j)
  | .inr (.inr (.inr j)) => some (fun _ => 0, c.second j)

def inventory (known : J → A → Prop) (z : Spot J Z M) :
    Option (Inventory F (Signal M r t) (Lane J Z A M) (Spot J Z M)) :=
  if z.1 = c.mark then (c.job P known z).map (fun x => ⟨x.1, c.lines known z, x.2⟩) else none

end Sheet

namespace Marking
variable (m : Marking S J Z A) (L : Rules S) {e : E → ℕ} (p : Profile C e)

theorem get_eq (i : Place C) :
    (m.sheet L p i.1).get (m.number i) = some (m.rowData L p i) := by
  have h : ∃ j ∈ (m.sheet L p i.1).rows, j.number = m.number i :=
    ⟨_, m.row_mem L p i, rfl⟩
  rw [Sheet.get, dif_pos h]
  obtain ⟨j, hj, he⟩ := m.row_spec L p h.choose_spec.1
  have hn := h.choose_spec.2
  rw [← he] at hn ⊢
  rw [m.atCell j i hj hn]

variable [Field F] [Fintype E] [Fintype V] [Fintype K] (P : ℕ)

omit [Field F] in
private theorem row_operands (i : Place C) :
    (L.operands (.inl (.inl i))).map m.lane = (m.rowData L p i).operands (m.mark i.1) := by
  simp only [Rules.operands, Row.operands, rowData, List.map_append, List.map_map, List.map_ofFn]
  congr 2
  rw [← List.attach_map_val (l := L.reads i)]
  rfl

theorem first_eq (v : V) (j : Fin M) :
    policy (L.script p P) m.lane (.inr (.inl (v, j))) = (m.sheet L p v).first P j := by
  change operation (chamber Signal.first ((firstList C v).map (firstPoint C P)))
    (((firstList C v).map (Rules.first j)).map m.lane) = _
  unfold Sheet.first sheet
  simp only [firstList, secondList, List.map_append, List.map_map]
  rfl

theorem second_eq (v : V) (j : Fin M) :
    policy (L.script p P) m.lane (.inr (.inr (v, j))) = (m.sheet L p v).second j := by
  change operation (chamber Signal.second ((secondList C v).map (secondPoint C)))
    (((secondList C v).map (fun i => Rules.back i j)).map m.lane) = _
  unfold Sheet.second sheet
  simp only [secondList, List.map_map]
  rfl

private theorem job_eq (known : J → A → Prop) (s : S.Position) (h : m.Observes (S.home s) known) :
    (m.sheet L p (S.home s)).job P known (m.spot s) =
      some (Names.extSize (L.script p P) s, policy (L.script p P) m.lane s) := by
  rcases s with ((i|v|v)|(⟨v, j⟩|⟨v, j⟩))
  · change ((m.sheet L p i.1).get (m.number i)).map _ = _
    rw [m.get_eq, Option.map_some]
    change some ((m.rowData L p i).ext, operation (load (L.label i))
      ((m.rowData L p i).operands (m.mark i.1))) = _
    rw [← m.row_operands]
    rfl
  · rw [m.hub_eq L p v known h]
    refine congrArg some (Prod.ext ?_ rfl)
    funext b; cases b <;> rfl
  · refine congrArg some (Prod.ext ?_ rfl)
    funext b; cases b <;> rfl
  · rw [m.first_eq]
    refine congrArg some (Prod.ext ?_ rfl)
    funext b; cases b <;> rfl
  · rw [m.second_eq]
    refine congrArg some (Prod.ext ?_ rfl)
    funext b; cases b <;> rfl

theorem inventory_eq (known : J → A → Prop) (s : S.Position) (h : m.Observes (S.home s) known) :
    (m.sheet L p (S.home s)).inventory P known (m.spot s) =
      some (describe (L.script p P) m.lane m.spot s) := by
  have he : (m.spot s).1 = (m.sheet L p (S.home s)).mark := m.home_mark s
  rw [Sheet.inventory, if_pos he, m.job_eq L p P known s h, Option.map_some]
  rw [m.lines L p known P s h]
  rfl

omit [Fintype E] [Fintype V] [Fintype K] in
theorem inventory_live (known : J → A → Prop) (v : V) (s : Spot J Z M)
    (h : ((m.sheet L p v).inventory P known s).isSome) :
    ∃ z, S.home z = v ∧ m.spot z = s := by
  unfold Sheet.inventory at h
  split_ifs at h with he
  swap
  · contradiction
  obtain ⟨j, i | (_ | _) | i | i⟩ := s
  all_goals change j = m.mark v at he
  all_goals subst j
  · change ((m.sheet L p v).get i |>.map _ |>.map _).isSome at h
    obtain ⟨u, hu⟩ : ∃ u, (m.sheet L p v).get i = some u := by
      cases eq : (m.sheet L p v).get i
      · simp [eq] at h
      · exact ⟨_, rfl⟩
    obtain ⟨hm, hn⟩ := (m.sheet L p v).get_spec hu
    obtain ⟨z, hz, rfl⟩ := m.row_spec L p hm
    exact ⟨.inl (.inl z), hz, Prod.ext (congrArg m.mark hz) (congrArg Sum.inl hn)⟩
  · exact ⟨.inl (.inr (.inl v)), rfl, rfl⟩
  · exact ⟨.inl (.inr (.inr v)), rfl, rfl⟩
  · exact ⟨.inr (.inl (v, i)), rfl, rfl⟩
  · exact ⟨.inr (.inr (v, i)), rfl, rfl⟩

end Marking
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-!
# Local requests for printed patterns

A cell has one sheet for all its descendants. Footprints of neighbor
cells are addressed by color rather than by absolute position.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Coloring Assembly

structure Request (F J Z A : Type) (M r t d z : ℕ) where
  sheet : Sheet F J Z A M r t
  footprint : Finset (J × A)
  guide : Guide (Spot J Z M) d z
  seat : Node (Spot J Z M) d

variable {F J Z A : Type} [Field F] {M r t d z c s : ℕ}

def Request.known (q : Request F J Z A M r t d z) (v : J) (k : A) := (v, k) ∈ q.footprint

def Request.emit (q : Request F J Z A M r t d z) (P u : ℕ) :=
  q.guide.emit q.seat u (q.sheet.inventory P q.known (root q.seat))

def pattern (x : Option (Request F J Z A M r t d z)) (P u : ℕ)
    (ix : Band (Layer (Lane J Z A M) d) c ↪ B s) :=
  ((x.bind fun q => q.emit P u).map fun b => b.pattern ix u).getD Star.vacant

theorem root_lift {V X : Type} (f : V → X) (v : Node V d) : root (lift f v) = f (root v) := by
  cases v <;> rfl

namespace Marking
variable {U X E V K : Type} [Fintype E] [Fintype V] [Fintype K]
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} (m : Marking S J Z A) (L : Order.Rules S) {e : E → ℕ} (p : Profile C e)
  (P u : ℕ) {I V' : Type} {T : Trie V' d} (H : Fanout (S.backdrop.emitted p P) T I)
  (idx : Node V' d → Node V' d → B z)

abbrev names := routeNames H u m.lane (m.unique p P) (pointer H idx)

theorem emit_eq (v : Node S.Position d) (x : Request F J Z A M r t d z)
    (h : x.sheet = m.sheet L p (S.home (root v)))
    (hobs : m.Observes (S.home (root v)) x.known) (hseat : x.seat = lift m.spot v)
    (find : Spot J Z M → V') (hloc : Locates H m.spot find (root v))
    (hg : x.guide = Guide.make T idx find) :
    x.emit P u = some ((m.names p P u H idx).star (((L.script p P).pad u).route (H.pad u).route) v) := by
  rw [Request.emit, hseat, hg, h, root_lift, m.inventory_eq L p P _ _ hobs]
  exact print_local H idx u m.lane (m.unique p P) (L.script p P) m.spot v (m.same p P _) find hloc

omit [Fintype E] [Fintype V] [Fintype K] in
theorem emit_live (v : V) (x : Request F J Z A M r t d z) (h : x.sheet = m.sheet L p v)
    (hx : (x.emit P u).isSome) :
    ∃ w : Node S.Position d, S.home (root w) = v ∧ lift m.spot w = x.seat := by
  have hr : ((m.sheet L p v).inventory P x.known (root x.seat)).isSome := by
    simpa [Request.emit, Guide.emit, h] using hx
  obtain ⟨w, hw, he⟩ := m.inventory_live L p P _ _ _ hr
  cases eq : x.seat with
  | inl s =>
    rw [eq] at he
    exact ⟨.inl w, hw, congrArg Sum.inl he⟩
  | inr s =>
    rw [eq] at he
    exact ⟨.inr (w, s.2), hw, congrArg (fun t => Sum.inr (t, s.2)) he⟩

end Marking
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-! # Static host information for one colored cell -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical Coloring Rounds
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Sharing Place Profile Alphabet Node)

abbrev Number (D k : ℕ) := Bool × Fin (D ^ k)
abbrev Bench (V : Type) (M D k : ℕ) := V × Sharing.Slot M D k
abbrev Host (V : Type) (M D k d : ℕ) := Node (Bench V M D k) (Sharing.radius k * d)

variable {F U X E V K J A : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k d z : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  (G : S.Geo P k) (m : Marking S J (Number D k) A)

structure Compass where
  color : P.V → J
  distinct : ∀ v, Set.InjOn color (insert v (P.adj v) : Finset P.V)
  cell : ∀ v, m.mark v = color (G.site v).1
  row : ∀ i, m.number i = (decide (G.frozen i), Fin.castLE (G.count i.1) i.2)

namespace Compass
variable {G m} (B : Compass G m)

def find (v : P.V) (j : J) :=
  if h : ∃ w ∈ insert v (P.adj v), B.color w = j then h.choose else v

theorem location (v w : P.V) (hw : w ∈ insert v (P.adj v)) : B.find v (B.color w) = w := by
  have h : ∃ i ∈ insert v (P.adj v), B.color i = B.color w := ⟨w, hw, rfl⟩
  rw [find, dif_pos h]
  exact B.distinct v h.choose_spec.1 hw h.choose_spec.2

abbrev paint : Bench P.V M D k → Spot J (Number D k) M := Prod.map B.color id
abbrev resolve (v : P.V) : Spot J (Number D k) M → Bench P.V M D k := Prod.map (B.find v) id

def seat (v : Host P.V M D k d) := lift B.paint v

theorem spot (i : S.Position) : m.spot i = B.paint (G.place i).1 := by
  rcases i with ((i|v|v)|(⟨v, j⟩|⟨v, j⟩))
  all_goals simp [Marking.spot, paint, Sharing.Geo.place, Sharing.Geo.slot, Sharing.home,
    Layout.Grid.point, B.row, B.cell]

variable (hD : D = 2 ^ d) (hd : 4 ≤ D)
  (idx : Host P.V M D k d → Host P.V M D k d → Coloring.B z)

def guide (v : P.V) := Guide.make (G.tree hD hd) idx (B.resolve v)

variable [Field F] [Fintype E] [Fintype V] [Fintype K]
  {e : E → ℕ} (p : Profile C e) (L : ℕ)

theorem seat_eq (v : Node S.Position (Sharing.radius k * d)) :
    B.seat ((G.layout hD hd p L).place v).1 = lift m.spot v := by
  cases v with
  | inl v => exact congrArg Sum.inl (B.spot v).symm
  | inr v => exact congrArg (fun i => Sum.inr (i, v.2)) (B.spot v.1).symm

theorem home_eq (v : Node S.Position (Sharing.radius k * d)) :
    ((root ((G.layout hD hd p L).place v).1).1, ((G.layout hD hd p L).place v).2) =
      G.site (S.home (root v)) := by cases v <;> rfl

theorem locates (v : S.Position) :
    Locates (G.layout hD hd p L) m.spot (B.resolve (G.site (S.home v)).1) v := by
  intro w hw
  have hnear {x y : S.Position} (i : (S.backdrop.emitted p L).E)
      (hx : (S.backdrop.emitted p L).src i = x) (hy : (S.backdrop.emitted p L).dst i = y) :
      (G.site (S.home y)).1 ∈ insert (G.site (S.home x)).1 (P.adj (G.site (S.home x)).1) := by
    have h := (G.layout hD hd p L).near i
    change (G.place _).1 ∈ G.neighbors (G.place _).1 at h
    rw [hx, hy] at h
    exact (Finset.mem_product.mp h).1
  have hit : (G.site (S.home w)).1 ∈ insert (G.site (S.home v)).1 (P.adj (G.site (S.home v)).1) := by
    rcases hw with rfl | ⟨i, hv, hv'⟩
    · simp
    rcases hv with hv|hv <;> rcases hv' with hw|hw
    · rw [← hw, hv]; simp
    · exact hnear i hv hw
    · exact Finset.mem_insert.mpr ((Finset.mem_insert.mp (hnear i hw hv)).imp Eq.symm (P.sym _ _))
    · rw [← hw, hv]; simp
  rw [B.spot]
  exact Prod.ext (B.location _ _ hit) rfl

end Compass
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-! # Active and vacant slots in a local emission -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical Rounds
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Sharing Place Profile Alphabet Node)

abbrev Page (F J Z A : Type) (M r t : ℕ) := Sheet F J Z A M r t × Finset (J × A)

namespace Compass
variable {F U X E V K J A : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k d z : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {m : Marking S J (Number D k) A}
  (B : Compass G m) (hD : D = 2 ^ d) (hd : 4 ≤ D)
  (idx : Host P.V M D k d → Host P.V M D k d → Coloring.B z)

def request (v : Host P.V M D k d) (pg : Page F J (Number D k) A M r t) :
    Request F J (Number D k) A M r t (Sharing.radius k * d) z :=
  ⟨pg.1, pg.2, B.guide hD hd idx (root v).1, B.seat v⟩

def requestAt (pages : P.V × Packing.Cell h → Option (Page F J (Number D k) A M r t))
    (v : Host P.V M D k d × Packing.Cell h) :=
  (pages ((root v.1).1, v.2)).map (B.request hD hd idx v.1)

private theorem seat_inj {x y : Host P.V M D k d} (hh : (root x).1 = (root y).1)
    (he : B.seat x = B.seat y) : x = y :=
  lift_eq (fun h => Prod.ext hh (congrArg (fun i : Spot J (Number D k) M => i.2) h)) he

variable [Field F] [Fintype E] [Fintype V] [Fintype K]
  {e : E → ℕ} (p : Profile C e) (L u : ℕ) (q : Order.Rules S)
  (pages : P.V × Packing.Cell h → Option (Page F J (Number D k) A M r t))

structure Ready : Prop where
  active : ∀ v, ∃ f, pages (G.site v) = some (m.sheet q p v, f) ∧
    m.Observes v (fun j a => (j, a) ∈ f)
  inactive : ∀ v ∉ Set.range G.site, pages v = none

local notation "H" => G.layout hD hd p L

theorem print_active (hs : Ready (G := G) (m := m) p q pages) (v : Node S.Position (Sharing.radius k * d)) :
    ((B.requestAt hD hd idx pages ((H).place v)).bind fun a => a.emit L u) =
      some ((m.names p L u H idx).star ((H).routed (q.script p L) u) v) := by
  obtain ⟨f, hf, ha⟩ := hs.active (S.home (root v))
  have hh := home_eq (G := G) hD hd p L v
  rw [requestAt, hh, hf, Option.map_some, Option.bind_some]
  apply m.emit_eq q p L u H idx v (B.request hD hd idx ((H).place v).1 (_, f)) rfl ha (B.seat_eq hD hd p L v)
    _ (B.locates hD hd p L (root v))
  exact congrArg (B.guide hD hd idx) (congrArg Prod.fst hh)

theorem print_vacant (hs : Ready (G := G) (m := m) p q pages)
    (x : Host P.V M D k d × Packing.Cell h) (hx : x ∉ Set.range (H).place) :
    ((B.requestAt hD hd idx pages x).bind fun a => a.emit L u) = none := by
  by_cases hv : ((root x.1).1, x.2) ∈ Set.range G.site
  swap
  · simp [requestAt, hs.inactive _ hv]
  obtain ⟨v, he⟩ := hv
  obtain ⟨f, hf, _⟩ := hs.active v
  rw [requestAt, ← he, hf, Option.map_some, Option.bind_some]
  by_contra hne
  obtain ⟨w, hw, ha⟩ := m.emit_live q p L u v (B.request hD hd idx x.1 (m.sheet q p v, f))
    rfl (Option.isSome_iff_ne_none.mpr hne)
  have hh := home_eq (G := G) hD hd p L w
  rw [hw, he] at hh
  exact hx ⟨w, Prod.ext (B.seat_inj (Prod.mk.inj hh).1 ((B.seat_eq hD hd p L w).trans ha))
    (Prod.mk.inj hh).2⟩

end Compass
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-! # Building a directed presentation from printed occurrence rows -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical Rounds Coloring
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Sharing Place Profile Alphabet Node)

def Engine.seat {F A V I : Type} (U : Engine F A) (host : V ↪ B U.m) (block : I ↪ B U.h) :
    V × I ↪ U.scheme.Vtx :=
  ⟨fun x => (host x.1, block x.2, 0), fun _ _ h =>
    Prod.ext (host.injective (congrArg Prod.fst h)) (block.injective (congrArg (fun y => y.2.1) h))⟩

namespace Compass
variable {F T X E V K J A : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) T E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D W₀ R g k d : ℕ} {W : ℝ} {P : Input F a b h D W₀ R g W}
  {G : S.Geo P k} {m : Marking S J (Number D k) A} (T : Compass G m)
  (hD : D = 2 ^ d) (hd : 4 ≤ D) {e : E → ℕ} (p : Profile C e) (L u : ℕ) (q : Order.Rules S)

abbrev FinalLane (J A : Type) (M D k d : ℕ) := Layer (Lane J (Number D k) A M) (Sharing.radius k * d)

variable {U : Engine F (FinalLane J A M D k d)}
  (host : Host P.V M D k d ↪ B U.m) (block : Packing.Cell h ↪ B U.h)
  (idx : Host P.V M D k d → Host P.V M D k d → B U.d)
  (rows : U.scheme.format.obj)
  (pages : P.V × Packing.Cell h → Option (Page F J (Number D k) A M r t))

local notation "H" => G.layout hD hd p L

def vertex : Node S.Position (Sharing.radius k * d) ↪ U.scheme.Vtx :=
  (show Node S.Position (Sharing.radius k * d) ↪ _ from ⟨(H).place, (H).injective⟩).trans
    (U.seat host block)

structure Prints : Prop where
  pattern : ∀ i, U.scheme.pattern rows (U.seat host block i) =
    Print.pattern (T.requestAt hD hd idx pages i) L u U.ix
  padding : ∀ i ∉ Set.range (U.seat host block), U.scheme.pattern rows i = Star.vacant
  nav : ∀ v w, w ∈ (G.tree hD hd).adj v → (rows (host v)).1 (idx v w) = host w

def frame (hu : 0 < u) (hw : ∀ i, Diagram.padWidth u ((S.backdrop.emitted p L).width i) / u ≤ U.cap)
    (hs : Ready (G := G) (m := m) p q pages)
    (hr : T.Prints hD hd L u host block idx rows pages) :
    Frame U rows (m.names p L u H idx) ((H).routed (q.script p L) u) u where
  vertex := vertex (G := G) hD hd p L host block
  pos := hu
  width i := Diagram.dvd_padWidth hu _
  bound i := hw i.1
  active v := by
    change U.scheme.pattern rows (U.seat host block ((H).place v)) = _
    rw [hr.pattern, Print.pattern, T.print_active hD hd idx p L u q pages hs]
    rfl
  inactive v hv := by
    by_cases hx : v ∈ Set.range (U.seat host block)
    · obtain ⟨z, rfl⟩ := hx
      have hz : z ∉ Set.range (H).place := fun ⟨w, h⟩ => hv ⟨w, congrArg (U.seat host block) h⟩
      rw [hr.pattern, Print.pattern, T.print_vacant hD hd idx p L u q pages hs _ hz]
      rfl
    · exact hr.padding v hx
  address s i := by
    let x := (H).place (side ((H).pad u).route.net s i)
    let y := (H).place (side ((H).pad u).route.net (!s) i)
    have he : x.2 = y.2 ∧ y.1 ∈ (G.tree hD hd).adj x.1 := by
      have hi := ((H).pad u).edges i
      have hp (v : Node S.Position (Sharing.radius k * d)) : ((H).pad u).place v = (H).place v := by
        cases v <;> rfl
      simp only [Layout.Fanout.linked, hp] at hi
      unfold x y
      cases s
      · exact hi
      · exact ⟨hi.1.symm, (G.tree hD hd).adj_symm hi.2⟩
    change ((rows (host x.1)).1 (idx x.1 y.1), block x.2, (0 : B 0)) = (host y.1, block y.2, 0)
    rw [hr.nav _ _ he.2, he.1]

end Compass
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Children.Correct -/

/-! # Addressing child hosts by a parent and a fixed trie slot -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Children
open Assembly Coloring OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open scoped Classical

abbrev Header (m e : ℕ) := Format.vec m (.pair .bit (.vec e .bit))
abbrev Tape (m e : ℕ) := (Neighborhood.Rows m e).pair (Header m e)
abbrev Part (M D k d : ℕ) := Node (Sharing.Slot M D k) (Sharing.radius k * d)
abbrev degree (e w : ℕ) := (e + 1) * 1 + w

def parts (V : Type) (M D k d : ℕ) : Host V M D k d ≃ V × Part M D k d where
  toFun v := ((root v).1, lift Prod.snd v)
  invFun j := lift (Prod.mk j.1) j.2
  left_inv v := by cases v <;> rfl
  right_inv j := by rcases j with ⟨v, s|s⟩ <;> rfl

variable {V : Type} {M D k d m e w : ℕ}

def hop (g : B m → B e → B m) (i j : B m) : B ((e + 1) * 1) :=
  if i = j then 0 else if h : ∃ z, Neighborhood.expand 1 g i z = j then h.choose else 0

@[simp] theorem hop_self (g : B m → B e → B m) (i : B m) : hop g i i = 0 := if_pos rfl

theorem expand_hop {g : B m → B e → B m} {i j : B m} (h : Neighborhood.Reach g 1 i j) :
    Neighborhood.expand 1 g i (hop g i j) = j := by
  by_cases he : i = j
  · subst j
    rw [hop_self, Neighborhood.origin]
  obtain hh := Neighborhood.mem.mpr h
  rw [hop, if_neg he, dif_pos hh]
  exact hh.choose_spec

structure Shows (adj : V → Finset V) (old : V ↪ B m) (r : (Tape m e).obj) : Prop where
  live : ∀ i, (r.2 i).1 = true ↔ i ∈ Set.range old
  closed : ∀ v j, r.1 (old v) j ∈ Set.range old
  reciprocal : ∀ v j, r.1 v j ≠ v → ∃! i, r.1 (r.1 v j) i = v
  edge : ∀ v z, v ≠ z → (z ∈ adj v ↔ ∃ j, r.1 (old v) j = old z ∧ (r.2 (old v)).2 j = true)

variable (old : V ↪ B m) (slot : Part M D k d ↪ B w)

def host : Host V M D k d ↪ B (m + w) :=
  (parts V M D k d).toEmbedding.trans ((old.prodMap slot).trans (Match.rowIndex m w).symm.toEmbedding)

def idx (g : B m → B e → B m) (x y : Host V M D k d) : B (degree e w) :=
  (Match.rowIndex _ w).symm (hop g (old (root x).1) (old (root y).1), slot (lift Prod.snd y))

@[simp] theorem host_split (x : Host V M D k d) :
    Match.rowIndex m w (host old slot x) = (old (root x).1, slot (lift Prod.snd x)) :=
  (Match.rowIndex _ _).apply_symm_apply _

@[simp] theorem idx_split (g : B m → B e → B m) (x y : Host V M D k d) :
    Match.rowIndex ((e + 1) * 1) w (idx old slot g x y) =
      (hop g (old (root x).1) (old (root y).1), slot (lift Prod.snd y)) :=
  (Match.rowIndex _ _).apply_symm_apply _

variable {old} {adj : V → Finset V} {r : (Tape m e).obj} (p : Shows adj old r)

include p in
theorem Shows.reach {v z : V} (he : z ∈ insert v (adj v)) : Neighborhood.Reach r.1 1 (old v) (old z) := by
  rcases Finset.mem_insert.mp he with rfl | he
  · exact Neighborhood.Reach.refl ..
  by_cases h : v = z
  · subst z; exact Neighborhood.Reach.refl ..
  obtain ⟨j, hj, _⟩ := (p.edge _ _ h).mp he
  exact ⟨_, Or.inr ⟨j, hj⟩, rfl⟩

def Shows.steer (hb : 2 ^ ((e + 1) * 1) ≤ D ^ k + 1) : Sharing.Steering adj (D ^ k) where
  rank v z := (hop r.1 (old v) (old z)).castLE hb
  inject v x hx y hy eq := by
    have hh : hop r.1 (old v) (old x) = hop r.1 (old v) (old y) := Fin.castLE_injective hb eq
    exact old.injective ((expand_hop (p.reach hx)).symm.trans (hh ▸ expand_hop (p.reach hy)))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Children
end

/-! # Reading one-hop contacts and their return columns from short masks -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Children
open Assembly Coloring OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open scoped Classical
variable {V : Type} {M D k d m e w : ℕ}

abbrev hops (e : ℕ) := (e + 1) * 1
abbrev comparisons (a b : ℕ) := Format.vec a (.vec b (.vec a .bit))
abbrev Info (e : ℕ) := Format.pair (.pair .bit (.vec e .bit))
  (.pair (comparisons (hops e) e) (comparisons (hops e) (hops e)))
abbrev Query (m e : ℕ) := (Neighborhood.Rows m (hops e)).pair (.vec m (Info e))

def prepare (r : (Tape m e).obj) : (Query m e).obj :=
  let g := Neighborhood.expand 1 r.1
  (g, fun v => (r.2 v, Neighborhood.maskRows g r.1 v, Neighborhood.maskRows g g v))

def contact (x : (Info e).obj) (i : B (hops e)) : Prop :=
  i = 0 ∨ (x.2.2 0 0 i = false ∧ ∃ j, x.2.1 0 j i = true ∧ x.1.2 j = true)

def back (x : (Info e).obj) (i : B (hops e)) : B (hops e) :=
  if x.2.2 i 0 0 then 0 else if h : ∃ j, x.2.2 i j 0 = true then h.choose else 0

variable {adj : V → Finset V} {old : V ↪ B m} {r : (Tape m e).obj} (p : Shows adj old r)
  {v z : V} {i : B (hops e)}

include p in
theorem Shows.closed_expand (v : V) (i : B (hops e)) :
    Neighborhood.expand 1 r.1 (old v) i ∈ Set.range old := by
  obtain ⟨y, he, hy⟩ := (Neighborhood.mem
    (g := r.1) (r := 1) (x := old v)).mp ⟨i, rfl⟩
  change y = Neighborhood.expand 1 r.1 (old v) i at hy
  rw [← hy]
  rcases he with rfl|⟨j, rfl⟩
  · exact ⟨v, rfl⟩
  · exact p.closed v j

include p in
theorem Shows.contact_eq (he : Neighborhood.expand 1 r.1 (old v) i = old z) :
    contact ((prepare r).2 (old v)) i ↔
      z ∈ insert v (adj v) ∧ i = hop r.1 (old v) (old z) := by
  simp only [contact, prepare, Neighborhood.maskRows, Neighborhood.origin, he, decide_eq_true_eq,
    decide_eq_false_iff_not, old.injective.eq_iff]
  by_cases h : v = z
  · subst z
    simp
  have hi : i ≠ 0 := by
    rintro rfl
    exact h (old.injective (Neighborhood.origin.symm.trans he))
  have hk : i = hop r.1 (old v) (old z) :=
    Neighborhood.unique he (expand_hop (Neighborhood.mem.mp ⟨i, he⟩))
      (fun e => h (old.injective e.symm))
  rw [← p.edge _ _ h, Finset.mem_insert]
  exact ⟨fun he => ⟨.inr (he.resolve_left hi).2, hk⟩,
    fun he => .inr ⟨h, he.1.resolve_left (Ne.symm h)⟩⟩

theorem back_eq (v : B m) (i : B (hops e)) :
    back ((prepare r).2 v) i = hop r.1 (Neighborhood.expand 1 r.1 v i) v := by
  simp only [back, prepare, Neighborhood.maskRows, Neighborhood.origin, decide_eq_true_eq, hop]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Children
end

/-! # Testing a trie edge from two slots and a pair of short hop codes -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Children
open Assembly Coloring OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open scoped Classical
variable {V : Type} {M D k d m e w : ℕ}

def fixed : Part M D k d → Prop := Sum.elim Sharing.frozenSlot (fun _ => False)

variable (hD : D = 2 ^ d) (hd : 4 ≤ D) (hc : M ≤ D ^ k) (hb : 2 ^ (hops e) ≤ D ^ k + 1)

def link (f : (Info e).obj) (j : B (hops e)) (x y : Part M D k d) : Prop :=
  contact f j ∧ traceAdj (j = 0 ∧ root x = root y)
    (Sharing.frozenSlot (root x)) (Sharing.frozenSlot (root y))
    (Sharing.Geo.steeringCode hD hd hc (j.castLE hb, root y))
    (Sharing.Geo.steeringCode hD hd hc ((back f j).castLE hb, root x))
    (lift (fun _ => ()) x) (lift (fun _ => ()) y)

theorem root_part (x : Host V M D k d) : root (lift Prod.snd x) = (root x).2 := by
  cases x <;> rfl

theorem shape_part (x : Host V M D k d) :
    lift (fun _ => ()) (lift Prod.snd x) = lift (fun _ => ()) x := by cases x <;> rfl

variable {F T X E Z K : Type} {r t : ℕ}
    {C : Z → Surface.Cell F (M * r) (M * t) T E X} {a b : Wire} {Y : Alphabet K}
    {S : Sharing C a b Y} {h W₀ R g : ℕ} {W : ℝ} {P : Rounds.Input F a b h D W₀ R g W}
    {old : P.V ↪ B m} {u : (Tape m e).obj} (G : S.Geo P k)
    (p : Shows P.adj old u) (hs : G.steer = p.steer hb)
local notation "T₀" => (G.tree hD hd)
local notation "H" => Host P.V M D k d

theorem fixed_iff (x : H) : fixed (lift Prod.snd x) ↔ (T₀).fixed x := by
  cases x <;> rfl

theorem adj_root {x y : H} (he : y ∈ (T₀).adj x) : (root y).1 ∈ insert (root x).1 (P.adj (root x).1) :=
  (Finset.mem_product.mp (adj_near T₀ (fun _ => Finset.mem_product.mpr
    ⟨Finset.mem_insert_self .., Finset.mem_univ _⟩) he)).1

include hs in
theorem link_iff (x y : H) (i : B (hops e))
    (he : Neighborhood.expand 1 u.1 (old (root x).1) i = old (root y).1) :
    link hD hd hc hb ((prepare u).2 (old (root x).1)) i (lift Prod.snd x) (lift Prod.snd y) ↔
      y ∈ (T₀).adj x ∧ i = hop u.1 (old (root x).1) (old (root y).1) := by
  unfold link
  rw [p.contact_eq he, back_eq, he, root_part, root_part, shape_part, shape_part]
  have near (h : (root y).1 ∈ insert (root x).1 (P.adj (root x).1))
      (hi : i = hop u.1 (old (root x).1) (old (root y).1)) :
      y ∈ (T₀).adj x ↔ traceAdj (i = 0 ∧ (root x).2 = (root y).2)
        (Sharing.frozenSlot (root x).2) (Sharing.frozenSlot (root y).2)
        (Sharing.Geo.steeringCode hD hd hc (i.castLE hb, (root y).2))
        (Sharing.Geo.steeringCode hD hd hc ((hop u.1 (old (root y).1) (old (root x).1)).castLE hb, (root x).2))
        (lift (fun _ => ()) x) (lift (fun _ => ()) y) := by
    have hsame : (root x = root y) ↔ i = 0 ∧ (root x).2 = (root y).2 := by
      constructor
      · intro eq
        rw [hi, eq, hop_self]
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, hz⟩
        exact Prod.ext (old.injective (Neighborhood.origin.symm.trans he)) hz
    have code (a b : Bench P.V M D k) :
        (T₀).code a b = Sharing.Geo.steeringCode hD hd hc
          ((hop u.1 (old a.1) (old b.1)).castLE hb, b.2) := by
      change Sharing.Geo.steeringCode hD hd hc (G.steer.rank a.1 b.1, b.2) = _
      rw [hs]; rfl
    rw [adj_iff T₀ (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩), hsame, code, code, hi]
  constructor
  · rintro ⟨⟨h, hi⟩, eq⟩
    exact ⟨(near h hi).mpr eq, hi⟩
  · rintro ⟨h, hi⟩
    have hr := adj_root hD hd G h
    exact ⟨⟨hr, hi⟩, (near hr hi).mp h⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Children
end

/-! # Graph headers of the expanded trie -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Children
open Assembly Coloring OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open scoped Classical
variable {V : Type} {M D k d m e w : ℕ}
open Assembly.History.Reset
variable (slot : Part M D k d ↪ B w)
  (hD : D = 2 ^ d) (hd : 4 ≤ D) (hc : M ≤ D ^ k) (hb : 2 ^ (hops e) ≤ D ^ k + 1)

def valid (f : (Info e).obj) (s : B w) : Prop := f.1.1 = true ∧ s ∈ Set.range slot

def frozen (s : B w) : Prop := ∃ z, slot z = s ∧ fixed z

@[simp] theorem frozen_slot (x : Part M D k d) : frozen slot (slot x) ↔ fixed x := by
  simp [frozen, slot.injective.eq_iff]

def enabled (f : (Info e).obj) (s : B w) (j : B (degree e w)) : Prop :=
  let v := Match.rowIndex (hops e) w j
  f.1.1 = true ∧ ∃ x y, slot x = s ∧ slot y = v.2 ∧ link hD hd hc hb f v.1 x y

def record (f : (Info e).obj) (s : B w) : (Child.Suffix (hops e) w (degree e w)).obj :=
  ((decide (valid slot f s), decide (frozen slot s)), fun j =>
    let v := Match.rowIndex (hops e) w j
    if enabled slot hD hd hc hb f s j then
      ((true, decide (¬frozen slot s ∧ ¬frozen slot v.2)), BatchDescent.Trail.hop _ (some v.1), v.2)
    else ((false, false), BatchDescent.Trail.hop _ none, s))

def entries (u : (Tape m e).obj) : (Child.Input m (hops e) w (degree e w)).obj :=
  ((prepare u).1, fun i => record slot hD hd hc hb
    ((prepare u).2 (Match.rowIndex m w i).1) (Match.rowIndex m w i).2)

def graph (u : (Tape m e).obj) : (Child.Graph (m + w) (degree e w)).obj :=
  Child.build _ _ _ _ (entries slot hD hd hc hb u)

variable {old : V ↪ B m} {u : (Tape m e).obj} {adj : V → Finset V} (p : Shows adj old u)
local notation "net" => graph slot hD hd hc hb u
local notation "entry" => entries slot hD hd hc hb u
local notation "split" => Match.rowIndex m w
local notation "addr" => host old slot

include p in
theorem valid_iff (x : B (m + w)) :
    valid slot ((prepare u).2 (split x).1) (split x).2 ↔ x ∈ Set.range addr := by
  change (u.2 _).1 = true ∧ _ ↔ _
  rw [p.live]
  constructor
  · rintro ⟨⟨v, hv⟩, ⟨s, hs⟩⟩
    refine ⟨(parts V M D k d).symm (v, s), (split).injective ?_⟩
    have eq := (parts V M D k d).apply_symm_apply (v, s)
    rw [host_split]
    exact (congrArg (Prod.map old slot) eq).trans (Prod.ext hv hs)
  · rintro ⟨i, rfl⟩
    rw [host_split]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

include p in
theorem live (x : B (m + w)) : ((net).2 x).1.1 = true ↔ x ∈ Set.range addr := by
  change decide (valid slot ((prepare u).2 (split x).1) (split x).2) = true ↔ _
  rw [decide_eq_true_eq, valid_iff slot p]

theorem fixed_slot (x : Host V M D k d) :
    ((net).2 (addr x)).1.2 = true ↔ fixed (lift Prod.snd x) := by
  change decide (frozen slot (split (addr x)).2) = true ↔ _
  rw [decide_eq_true_eq, host_split, frozen_slot]

def used (x : B (m + w)) (j : B (degree e w)) :=
  enabled slot hD hd hc hb ((prepare u).2 (split x).1) (split x).2 j

theorem spare (x : B (m + w)) (j : B (degree e w)) (hj : ¬used slot hD hd hc hb (u:=u) x j) :
    (net).1 x j = x ∧ ((net).2 x).2 j = (false, false) := by
  have he : ((entry).2 x).2 j = ((false, false), BatchDescent.Trail.hop _ none, (split x).2) :=
    if_neg hj
  exact ⟨Child.build_stay entry x j (congrArg Prod.snd he), congrArg Prod.fst he⟩

include p in
theorem idle (x : B (m + w)) (hx : x ∉ Set.range addr) (j : B (degree e w)) :
    (net).1 x j = x := by
  refine (spare slot hD hd hc hb x j ?_).1
  rintro ⟨hv, s, t, he, _⟩
  exact hx ((valid_iff slot p x).mp ⟨hv, s, he⟩)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Children
end

/-! # The enabled columns are exactly the incident trie edges -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Children
open Assembly Coloring OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open scoped Classical
variable {V : Type} {M D k d m e w : ℕ}
open Assembly.History.Reset
variable (slot : Part M D k d ↪ B w)
  (hD : D = 2 ^ d) (hd : 4 ≤ D) (hc : M ≤ D ^ k) (hb : 2 ^ (hops e) ≤ D ^ k + 1)
variable {F T X E Z K : Type} {r t : ℕ}
    {C : Z → Surface.Cell F (M * r) (M * t) T E X} {a b : Wire} {Y : Alphabet K}
    {S : Sharing C a b Y} {h W₀ R g : ℕ} {W : ℝ} {P : Rounds.Input F a b h D W₀ R g W}
    {old : P.V ↪ B m} {u : (Tape m e).obj} (G : S.Geo P k)
    (p : Shows P.adj old u) (hs : G.steer = p.steer hb)
local notation "T₀" => (G.tree hD hd)
local notation "H" => Host P.V M D k d
local notation "net" => graph slot hD hd hc hb u
local notation "entry" => entries slot hD hd hc hb u
local notation "split" => Match.rowIndex m w
local notation "col" => Match.rowIndex (hops e) w
local notation "addr" => host old slot
local notation "ix" => idx old slot (Prod.fst u)
local notation "test" => used slot hD hd hc hb (u:=u)

include hs in
theorem columns (x : H) (j : B (degree e w)) :
    test (addr x) j ↔ ∃ y ∈ (T₀).adj x, ix x y = j := by
  unfold used enabled
  rw [host_split]
  have live := (p.live _).mpr ⟨(root x).1, rfl⟩
  constructor
  · rintro ⟨_, v, z, hv, hz, hl⟩
    have eq : v = lift Prod.snd x := slot.injective hv
    subst v
    obtain ⟨i, hi⟩ := p.closed_expand (root x).1 (col j).1
    let y := (parts P.V M D k d).symm (i, z)
    have hr : ((root y).1, lift Prod.snd y) = (i, z) := (parts P.V M D k d).apply_symm_apply _
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hr
    have he : Neighborhood.expand 1 u.1 (old (root x).1) (col j).1 = old (root y).1 := by rw [h₁, hi]
    obtain ⟨hadj, hh⟩ := (link_iff hD hd hc hb G p hs x y (col j).1 he).mp (h₂.symm ▸ hl)
    refine ⟨y, hadj, (col).injective ?_⟩
    rw [idx_split, h₂, hz, ← hh]
  · rintro ⟨y, hy, rfl⟩
    rw [idx_split]
    have he := expand_hop (p.reach (adj_root hD hd G hy))
    exact ⟨live, _, _, rfl, rfl, (link_iff hD hd hc hb G p hs x y _ he).mpr ⟨hy, rfl⟩⟩

include hs in
theorem used_column (x y : H) (hy : y ∈ (T₀).adj x) :
    (net).1 (addr x) (ix x y) = addr y ∧
      ((net).2 (addr x)).2 (ix x y) = (true, decide (y ∈ (T₀).core x)) := by
  have used := (columns slot hD hd hc hb G p hs x _).mpr ⟨y, hy, rfl⟩
  have he : ((entry).2 (addr x)).2 (ix x y) =
      ((true, decide (¬frozen slot (split (addr x)).2 ∧ ¬frozen slot (col (ix x y)).2)),
        BatchDescent.Trail.hop _ (some (col (ix x y)).1), (col (ix x y)).2) := if_pos used
  rw [host_split, idx_split] at he
  constructor
  · have hx := Child.build_hop entry (addr x) (ix x y) _ _ (congrArg Prod.snd he)
    dsimp only [Option.elim] at hx
    rw [host_split] at hx
    refine hx.trans ?_
    apply (split).symm_apply_eq.mpr
    rw [host_split]
    exact Prod.ext (expand_hop (p.reach (adj_root hD hd G hy))) rfl
  · refine (congrArg Prod.fst he).trans ?_
    simp only [frozen_slot, fixed_iff hD hd G, Trie.core, Finset.mem_filter, hy, true_and]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Children
end

/-! # Replicating each block label with its static child address -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Children
open Assembly Coloring OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open scoped Classical
variable {V : Type} {M D k d m e w : ℕ}
open Assembly.History.Reset
variable (slot : Part M D k d ↪ B w)
  (hD : D = 2 ^ d) (hd : 4 ≤ D) (hc : M ≤ D ^ k) (hb : 2 ^ (hops e) ≤ D ^ k + 1)

abbrev input (m e h l : ℕ) := Format.pair (Fmt.rows m e h (.addr l)) (Header m e)
abbrev labels (m h l w : ℕ) := Format.vec (m + w) (.vec h (.addr (l + w)))

abbrev output (m e h l w : ℕ) := Format.pair (Fmt.rows (m + w) (degree e w) h (.addr (l + w)))
  (.vec (m + w) (.pair (.pair .bit .bit) (.pair (Group.Flags (degree e w)) (.vec h (.addr (l + w))))))

variable {h l : ℕ}

def tape (r : (input m e h l).obj) : (Tape m e).obj := (fun i => (r.1 i).1, r.2)

def label (w : ℕ) (r : (input m e h l).obj) : (labels m h l w).obj :=
  fun i j => let v := Match.rowIndex m w i
    (Match.rowIndex l w).symm ((r.1 v.1).2 j, v.2)

def join (x : (Format.pair (Child.Graph (m + w) (degree e w)) (labels m h l w)).obj) :
    (output m e h l w).obj :=
  (fun i => (x.1.1 i, x.2 i), fun i => ((x.1.2 i).1, (x.1.2 i).2, x.2 i))

def write (r : (input m e h l).obj) : (output m e h l w).obj :=
  join (graph slot hD hd hc hb (tape r), label w r)

theorem label_at (r : (input m e h l).obj) (i : B (m + w)) (j : B h) :
    Match.rowIndex l w (label w r i j) =
      ((r.1 (Match.rowIndex m w i).1).2 j, (Match.rowIndex m w i).2) :=
  (Match.rowIndex l w).apply_symm_apply _

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Children
end

/-! # Correctness of the printed host graph -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Children
open Assembly Coloring OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open scoped Classical
variable {V : Type} {M D k d m e w : ℕ}
open Assembly.History.Reset
variable (slot : Part M D k d ↪ B w)
  (hD : D = 2 ^ d) (hd : 4 ≤ D) (hc : M ≤ D ^ k) (hb : 2 ^ (hops e) ≤ D ^ k + 1)
variable {F T X E Z K : Type} {r t : ℕ}
    {C : Z → Surface.Cell F (M * r) (M * t) T E X} {a b : Wire} {Y : Alphabet K}
    {S : Sharing C a b Y} {h W₀ R g : ℕ} {W : ℝ} {P : Rounds.Input F a b h D W₀ R g W}
    {old : P.V ↪ B m} {u : (Tape m e).obj} (G : S.Geo P k)
    (p : Shows P.adj old u) (hs : G.steer = p.steer hb)
local notation "T₀" => (G.tree hD hd)
local notation "H" => Host P.V M D k d
local notation "net" => graph slot hD hd hc hb u
local notation "addr" => host old slot
local notation "ix" => idx old slot (Prod.fst u)
local notation "test" => used slot hD hd hc hb (u:=u)

include hs

private theorem classify (x : H) (j : B (degree e w)) :
    (∃ y ∈ (T₀).adj x, ix x y = j) ∨
      ((net).1 (addr x) j = addr x ∧ ((net).2 (addr x)).2 j = (false, false)) := by
  by_cases h : test (addr x) j
  · exact .inl ((columns slot hD hd hc hb G p hs _ _).mp h)
  · exact .inr (spare slot hD hd hc hb _ _ h)

local notation "data" => used_column slot hD hd hc hb G p hs
local notation "inspect" => classify slot hD hd hc hb G p hs

theorem closed (v : H) (j : B (degree e w)) : (net).1 (addr v) j ∈ Set.range addr := by
  rcases inspect v j with ⟨z, hz, rfl⟩|⟨he, _⟩
  · exact ⟨z, (data _ _ hz).1.symm⟩
  · exact ⟨v, he.symm⟩

theorem reciprocal (i : B (m + w)) (j : B (degree e w)) (hn : (net).1 i j ≠ i) :
    ∃! t, (net).1 ((net).1 i j) t = i := by
  by_cases hi : i ∈ Set.range addr
  swap
  · exact (hn (idle slot hD hd hc hb p i hi j)).elim
  obtain ⟨v, rfl⟩ := hi
  rcases inspect v j with ⟨z, hz, rfl⟩|⟨he, _⟩
  swap
  · exact (hn he).elim
  rw [(data _ _ hz).1] at hn ⊢
  refine ⟨ix z v, (data _ _ ((T₀).adj_symm hz)).1, fun j he => ?_⟩
  rcases inspect z j with ⟨t, ht, rfl⟩|⟨hh, _⟩
  · exact congrArg (ix z) ((addr).injective ((data _ _ ht).1.symm.trans he))
  · exact (hn (hh.symm.trans he)).elim

theorem edge (v z : H) :
    z ∈ (T₀).adj v ↔ ∃ j, (net).1 (addr v) j = addr z ∧ (((net).2 (addr v)).2 j).1 = true := by
  constructor
  · intro h
    exact ⟨ix v z, (data _ _ h).1, congrArg Prod.fst (data _ _ h).2⟩
  rintro ⟨j, he, h⟩
  rcases inspect v j with ⟨t, ht, rfl⟩|⟨_, hh⟩
  · exact (addr).injective ((data _ _ ht).1.symm.trans he) ▸ ht
  · rw [hh] at h; cases h

theorem core (v z : H) :
    z ∈ (T₀).core v ↔ ∃ j, (net).1 (addr v) j = addr z ∧ (((net).2 (addr v)).2 j).2 = true := by
  constructor
  · intro h
    have hd := data _ _ (Finset.mem_filter.mp h).1
    exact ⟨ix v z, hd.1, by rw [hd.2]; exact decide_eq_true h⟩
  rintro ⟨j, he, h⟩
  rcases inspect v j with ⟨t, ht, rfl⟩|⟨_, hh⟩
  · have e := (addr).injective ((data _ _ ht).1.symm.trans he)
    subst z
    rw [(data _ _ ht).2] at h
    exact of_decide_eq_true h
  · rw [hh] at h; cases h

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Children
end

/-! # Short bundle names from a colored atlas and local key aliases -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Place item)
open scoped Classical

variable {F T V E X K : Type} [Fintype V] {r t M n B d h R q g : ℕ}
  {Y : Alphabet V} {a b : Wire} (s : Stage F (M * r) (M * t) T V E X) (A : Key.Source Y a b s)
  (c : Atlas V E B d h) (π : Palette c R q) (β : V ⊕ ℕ → K)

def coordinate (hc : ∀ v, (s.scene.cell v).stations.length ≤ n) (i : Place s.scene.cell) :
    Bool × Fin n := (decide ((item s.scene.cell i).label.role = .collector), Fin.castLE (hc i.1) i.2)

def marking (hc : ∀ v, (s.scene.cell v).stations.length ≤ n)
    (hs : A.src = c.src) (ht : A.dst = c.dst) (hR : 2 ≤ R) (hl : s.Layout c.src c.dst g)
    (hd : Distinct (c.near 1) s β) : Marking (Key.share s A) (Fin q) (Bool × Fin n) K where
  mark := π.mark
  number := coordinate s hc
  key := β ∘ Key.name s.hidden
  atCell i j h he := by
    obtain ⟨v, i⟩ := i
    obtain ⟨w, j⟩ := j
    change v = w at h
    subst w
    have eq : i = j := Fin.ext (congrArg (fun p : Bool × Fin n => p.2.val) he)
    rw [eq]
  atKey v j hj k hk he := (Key.name s.hidden).injective <|
    hd v v (.refl ..) _ (Key.mem_filter.mp hj) _ (Key.mem_filter.mp hk) he
  across e i j hi hj he := by
    apply (Key.name s.hidden).injective
    have h' : c.near 1 (A.src e) (A.dst e) := by rw [hs, ht]; exact c.near_edge e
    exact hd _ _ h' _ (Key.mem_filter.mp hi) _ (Key.mem_filter.mp hj) he
  marks e he := by
    apply π.distinguish _ he
    change c.near R (A.src e) (A.dst e)
    rw [hs, ht]
    exact (c.near_edge e).mono (by omega)
  seams v e f he hf eq := by
    have pair (j : E) (hj : uses (Key.share s A) v j) :
        c.near 1 v (A.src j) ∧ c.near 1 v (A.dst j) := by
      change A.src j = v ∨ A.dst j = v at hj
      rw [hs, ht] at hj ⊢
      rcases hj with rfl|rfl
      · exact ⟨.refl .., c.near_edge _⟩
      · exact ⟨(c.near_edge _).symm, .refl ..⟩
    have h₁ := π.injective_at hR (pair e he).1 (pair f hf).1 (Prod.mk.inj eq).1
    have h₂ := π.injective_at hR (pair e he).2 (pair f hf).2 (Prod.mk.inj eq).2
    rw [hs] at h₁
    rw [ht] at h₂
    exact c.links (Prod.ext h₁ h₂)
  ports v e he := by
    change A.src e = v ∨ A.dst e = v at he
    rw [hs, ht] at he
    obtain ⟨⟨j, z⟩, hj, rfl⟩ := List.mem_map.mp ((hl.incident v e).mpr he)
    exact ⟨z, hj⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Sphere.Waves.Window -/

/-!
# A fixed number of waves independent of the host size

The first coloring schedules disjoint motion regions. A second
coloring separates key names over the entire propagation radius.
An absent station slot is harmless. Motion never creates a pending
station at a new position between waves.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open scoped Classical
variable {F V E : Type} {m d h U q W : ℕ} {a : Atlas V E m d h}

/-- Separation still needed after `i` waves. -/
def horizon (U W i : ℕ) := 4 * U * (W - i) + 1

theorem horizon_one (U W i : ℕ) : 1 ≤ horizon U W i := by unfold horizon; omega

theorem horizon_step (U : ℕ) (i : Fin W) :
    2 * U + horizon U W (i.val + 1) + 2 * U = horizon U W i.val := by
  unfold horizon
  rw [show W - i.val = (W - (i.val + 1)) + 1 by omega]
  ring

structure Plan (F : Type) (π : Palette a (2 * U + 2) q) (W : ℕ) where
  count : Fin W → ℕ
  root : ∀ i, Fin (count i) ↪ V
  pos : ∀ i, Fin (count i) → F
  same : ∀ i j k, π.mark (root i j) = π.mark (root i k)

namespace Plan

variable {π : Palette a (2 * U + 2) q} (p : Plan F π W)

def targets (i : Fin W) : Set (V × F) := Set.range (fun j => (p.root i j, p.pos i j))

def remaining (j : ℕ) : Set (V × F) := {x | ∃ i : Fin W, j ≤ i.val ∧ x ∈ p.targets i}

theorem exhausted : p.remaining W = ∅ := by
  ext x
  simp only [remaining, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨i, h, _⟩
  exact Nat.not_le_of_gt i.isLt h

theorem remove (i : Fin W) : p.remaining i.val \ p.targets i ⊆ p.remaining (i.val + 1) := by
  rintro x ⟨⟨j, h, hx⟩, hi⟩
  have hn : j ≠ i := by rintro rfl; exact hi hx
  exact ⟨j, by have := Fin.val_injective.ne hn; omega, hx⟩

end Plan

namespace Palette

variable [Fintype V] (π : Palette a (2 * U + 2) q) {M : ℕ}

abbrev group (i : Fin q) := {v // π.mark v = i}

def roots (i : Fin q) : Fin (Fintype.card (π.group i)) ↪ V :=
  (Fintype.equivFin (π.group i)).symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem mem_roots (i : Fin q) (v : V) : v ∈ Set.range (π.roots i) ↔ π.mark v = i := by
  constructor
  · rintro ⟨j, rfl⟩
    exact ((Fintype.equivFin (π.group i)).symm j).2
  · intro h
    exact ⟨Fintype.equivFin (π.group i) ⟨v, h⟩, by simp [roots]⟩

/-- One phase per color and initial local slot. -/
def plan (name : V → Fin M → F) : Plan F π (q * M) where
  count i := Fintype.card (π.group (finProdFinEquiv.symm i).1)
  root i := π.roots (finProdFinEquiv.symm i).1
  pos i j := name (π.roots (finProdFinEquiv.symm i).1 j) (finProdFinEquiv.symm i).2
  same _ j k := ((π.mem_roots _ _).mp ⟨j, rfl⟩).trans ((π.mem_roots _ _).mp ⟨k, rfl⟩).symm

theorem plan_covers (name : V → Fin M → F) (v : V) (i : Fin M) :
    (v, name v i) ∈ (π.plan name).remaining 0 := by
  let j := finProdFinEquiv (π.mark v, i)
  have he : finProdFinEquiv.symm j = (π.mark v, i) := finProdFinEquiv.symm_apply_apply _
  obtain ⟨k, hk⟩ := (π.mem_roots (finProdFinEquiv.symm j).1 v).mpr (by rw [he])
  refine ⟨j, Nat.zero_le _, k, ?_⟩
  change (_, name _ _) = _
  exact Prod.ext hk (congrArg₂ name hk (congrArg Prod.snd he))

end Palette
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-!
# One phase of a localized surface expansion

A frame carries the mathematical stage as well as a short-name record.
Only the record, catalogs and choice indices are used to compute the
next record. The actual stage witnesses the contraction identity.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open scoped Classical
variable {F V E T X N J L : Type} [Field F] {r t m d h U R Q W : ℕ}
  {a : Atlas V E m d h} {π : Palette a (2 * U + 2) R}

structure Frame (plan : Plan F π W) (ref : Reference J L N V E T X)
    (origin : Stage F r t T V E X) (P g H Q i : ℕ) where
  stage : Stage F r t T V E X
  address : V ⊕ ℕ → Stamp Q W U
  record : Record F r t V E (Stamp Q W U) N
  match' : Matches ref.world address stage record
  clean : Clean (a.near (horizon U W i)) stage address i
  reach : origin.Reach P g H U stage
  layout : stage.Layout a.src a.dst g
  valid : stage.Valid U
  calm : Calm stage
  todo : pending stage ⊆ plan.remaining i

namespace Frame

variable {plan : Plan F π W} {ref : Reference J L N V E T X}
  {origin : Stage F r t T V E X} {P g H i : ℕ}

theorem stopped (x : Frame plan ref origin P g H Q W) : x.stage.Stopped := by
  intro v s hs n hn
  have he := x.todo (show (v, s.pos) ∈ pending x.stage from ⟨s, hs, rfl, n, hn⟩)
  rw [plan.exhausted] at he
  exact he

def info (size : V → ℕ) (x : Frame plan ref origin P g H Q i) := catalog size x.address x.stage

variable [Fintype V] [Fintype E] [Fintype F]
  (c : Palette a (horizon U W 0) Q) (p l : ℕ) [ExpChar F p] {M D : ℕ}
  (hF : M * (2 * D + 1) < Fintype.card F) (j : Fin W)
  (x : Frame plan ref origin (p ^ l) g H Q j.val)

def commands := π.wave le_rfl x.record (x.match'.incident x.layout)
  ref p l g H M D hF (plan.root j) (plan.pos j) (created c.mark j)

local notation "C" => commands c p l hF j x

instance (i : Fin (plan.count j)) : Fintype (C i).vertices :=
  inferInstanceAs (Fintype (π.vertices U (plan.root j i)))

theorem prepared : Wave.Prepared C x.record ref :=
  π.prepared _ _ _ _ _ _ _ _ _ _ _ _ _ _ (plan.same j)

theorem extent (v w : V) (h : Wave.Together C v w) : a.near (2 * U) v w := by
  rcases h with rfl|⟨i, hv, hw⟩
  · exact .refl _ _ _
  · have he := (π.vertex_range le_rfl).mp hv
    have hf := (π.vertex_range le_rfl).mp hw
    simpa [two_mul] using he.symm.join hf

theorem space (v w s t : V) (e : a.near (horizon U W (j.val + 1)) v w)
    (hv : Wave.Together C v s) (hw : Wave.Together C w t) :
    a.near (horizon U W j.val) s t := by
  rw [← horizon_step U j]
  exact ((extent c p l hF j x _ _ hv).symm.join e).join (extent c p l hF j x _ _ hw)

theorem weight_ordered (i : Fin (plan.count j)) :
    (C i).action.Ordered (created c.mark j (plan.root j i)) 0 U :=
  π.wave_ordered _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem targets : Set.range (Command.target ∘ C) = plan.targets j := by
  unfold Plan.targets
  congr 1
  funext i
  exact π.wave_target _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Frame
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-! # Advancing a clean frame by independent local scripts -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Frame

open scoped Classical
variable {F V E T X N J L : Type} [Field F] {r t m d h U R Q W : ℕ}
  {a : Atlas V E m d h} {π : Palette a (2 * U + 2) R}
  {plan : Plan F π W} {ref : Reference J L N V E T X}
  {origin : Stage F r t T V E X} {g H : ℕ}

variable [Fintype V] [Fintype E] [Fintype F]
  (c : Palette a (horizon U W 0) Q) (p l : ℕ) [ExpChar F p] {M D : ℕ}
  (hF : M * (2 * D + 1) < Fintype.card F) (j : Fin W)
  (x : Frame plan ref origin (p ^ l) g H Q j.val)

local notation "C" => commands c p l hF j x

omit [Fintype V] [Fintype E] [Fintype F] [ExpChar F p] in
private theorem known : Known x.stage := fun v k h => x.match'.known v k h

private theorem advance_clean {s : Stage F r t T V E X} {β : V ⊕ ℕ → Stamp Q W U}
    {i : Wave.Index C} (ho : Wave.Origins C i x.stage s x.address β) :
    Clean (a.near (horizon U W (j.val + 1))) s β (j.val + 1) := by
  apply ho.clean c.mark j x.clean ?_ (space c p l hF j x)
    (plan.root j) ?_ (weight_ordered c p l hF j x)
  · intro v w e
    apply c.distinguish (e.mono ?_)
    unfold horizon
    gcongr
    omega
  · intro i
    exact (π.vertex_range le_rfl).mpr (.refl _ _ _)

private theorem advance_todo {s : Stage F r t T V E X} {β : V ⊕ ℕ → Stamp Q W U}
    {i : Wave.Index C} (h : Wave.Finish C x.stage s x.address β i) :
    pending s ⊆ plan.remaining (j.val + 1) := by
  apply Set.Subset.trans _ (plan.remove j)
  intro v hv
  obtain ⟨hp, hn⟩ := h.pending hv
  rw [targets] at hn
  exact ⟨x.todo hp, hn⟩

/-- For each tuple of regional choices, the next frame has a record
and key catalogs computed by independent updates. Its contraction
has the product of the local branch weights. -/
theorem advance {keys : V → X → X → Prop} {ext : T → X → X → Prop}
    (ctrl : origin.Controls keys ext) (room : ∀ y, origin.Reach (p ^ l) g H U y → y.Room M D) :
    ∃ f : Wave.Index C → Frame plan ref origin (p ^ l) g H Q (j.val + 1),
      (∀ i, (f i).record = Wave.update C x.record i) ∧
      (∀ i size, info size (f i) = Wave.carryInfo C i (info size x)) ∧
      ∀ y, x.stage.value (p ^ l) y = ∑ i, (∏ v, (C v).action.weight (i v)) * (f i).stage.value (p ^ l) y := by
  have hp := prepared c p l hF j x
  obtain ⟨s, β, h, he⟩ := Wave.execute C hp.separate x.stage x.address (hp.inputs x.match')
    x.layout x.valid (fun y hy => room _ (x.reach.trans hy)) x.calm
  have o i := (h i).history.origins hp.separate (x.reach.controls ctrl) (known p l j x)
  let f (i : Wave.Index C) : Frame plan ref origin (p ^ l) g H Q (j.val + 1) :=
    { stage := s i, address := β i, record := Wave.update C x.record i
      match' := hp.outputs x.match' (h i)
      clean := advance_clean c p l hF j x (o i)
      reach := x.reach.trans (h i).reach
      layout := ⟨x.layout.loopless, (h i).reach.ports_eq.symm ▸ x.layout.incident,
        (h i).reach.ports_eq.symm ▸ x.layout.unique, (h i).reach.ports_eq.symm ▸ x.layout.degree⟩
      valid := (h i).valid, calm := (h i).calm, todo := advance_todo c p l hF j x (h i) }
  refine ⟨f, fun _ => rfl, fun i size => ?_, he⟩
  exact (h i).catalog hp.separate (o i) c.mark j x.clean
    (fun v a b => space c p l hF j x _ _ _ _ (.refl _ _ v)) (plan.root j)
    (weight_ordered c p l hF j x) (known p l j x) size

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Frame
end

/-! # Initializing a wave schedule from the original positions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open scoped Classical
variable {F V E T X N K J L : Type} [Field F] {r t m d h U R Q M P g H : ℕ}
  {a : Atlas V E m d h} (π : Palette a (2 * U + 2) R)
  (c : Palette a (horizon U (R * M) 0) Q)

def startName [NeZero Q] : V ⊕ ℕ → Stamp Q (R * M) U
  | .inl v => (c.mark v, none)
  | .inr _ => (0, none)

def Record.positions (G : Record F r t V E K N) (v : V) (i : Fin M) : F :=
  (((G.rows v)[i.val]?).map Entry.pos).getD 0

variable {ref : Reference J L N V E T X} {origin : Stage F r t T V E X}
  {G : Record F r t V E (Stamp Q (R * M) U) N}

/-- The plan tries every original slot once. Matching the metadata
ensures that all initial active positions are covered. -/
def Frame.initial [Fintype V] [NeZero Q] (h : Matches ref.world (startName c) origin G)
    (single : ∀ v, origin.footprint v = {.inl v}) (hcount : ∀ v, (origin.scene.cell v).stations.length ≤ M)
    (layout : origin.Layout a.src a.dst g) (hv : origin.Valid U) (hc : Calm origin) :
    Frame (π.plan (G.positions (M := M))) ref origin P g H Q 0 where
  stage := origin
  address := startName c
  record := G
  match' := h
  clean := by
    constructor
    · intro v w hv j hj k hk he
      simp only [single, Finset.mem_singleton] at hj hk
      subst j k
      exact congrArg Sum.inl (c.distinguish hv (congrArg Prod.fst he))
    · intro v j hj
      have e : j = .inl v := by simpa [single] using hj
      simp [e, earlier, startName]
  reach := .refl
  layout := layout
  valid := hv
  calm := hc
  todo := by
    rintro ⟨v, z⟩ ⟨b, hb, eq, hact⟩
    obtain ⟨i, hi⟩ := List.get_of_mem hb
    let j : Fin M := ⟨i.val, i.isLt.trans_le (hcount v)⟩
    have hlen : i.val < (G.rows v).length := (h.rows v).length_eq ▸ i.isLt
    have pos := ((h.rows v).get i.isLt hlen).pos
    change ((origin.scene.cell v).stations.get i).pos = _ at pos
    rw [hi, eq] at pos
    have he : G.positions v j = z := by
      simp only [Record.positions, j, List.getElem?_eq_getElem hlen, Option.map_some, Option.getD_some]
      exact pos.symm
    rw [← he]
    exact π.plan_covers (G.positions (M := M)) v j

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-!
# Printing a regional script input

Each end of a seam carries its pair of colors and energy. A panel
can be recovered uniquely from the set of colored cell records,
even if a neighborhood enumeration visits a cell repeatedly.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open Finset
open scoped Classical
variable {F K N J L V E : Type} {r t q U : ℕ}

structure Body (F : Type) (r t q : ℕ) (K N : Type) where
  rows : List (Entry F r t K N)
  ports : List ((Fin q × Fin q) × F × ℕ)
  footprint : Finset K

structure Tile (F : Type) (r t q : ℕ) (K N : Type) extends Body F r t q K N where
  catalog : Catalog K

def Record.body (a : Record F r t J L K N) (tag : L → Fin q × Fin q) (i : J) : Body F r t q K N :=
  ⟨a.rows i, (a.ports i).map fun v => (tag v.1, v.2, a.level v.1), a.footprint i⟩

namespace View
variable {a : Record F r t J L K N} {b : Record F r t V E K N} {f : J ↪ V} {g : L ↪ E}

theorem body (h : View b f g a) (tag : E → Fin q × Fin q) (i : J) :
    b.body tag (f i) = a.body (tag ∘ g) i := by
  simp [Record.body, h.rows, h.footprint, h.ports, h.level, Function.comp_def]

end View
namespace Panel

variable (p : Panel F r t q U K N)

def printed := univ.image (fun i : p.vertices => (i.val, p.input.body Subtype.val i))

/-- Every edge in the panel occurs in a port list. -/
def complete : Prop := ∀ j : p.edges, ∃ i u, (j, u) ∈ p.input.ports i

theorem colors : p.printed.image Prod.fst = p.vertices := by
  ext i
  simp [printed]

theorem endpoints (hc : p.complete) (j : Fin q × Fin q) :
    j ∈ p.edges ↔ ∃ i ∈ p.printed, ∃ x ∈ i.2.ports, x.1 = j := by
  constructor
  · intro hj
    obtain ⟨i, u, hu⟩ := hc ⟨j, hj⟩
    refine ⟨_, mem_image_of_mem _ (mem_univ i), _, List.mem_map_of_mem hu, rfl⟩
  · rintro ⟨i, hi, x, hx, rfl⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hi
    obtain ⟨⟨j, z⟩, _, rfl⟩ := List.mem_map.mp hx
    exact j.property

private theorem input_eq {S : Finset (Fin q)} {T : Finset (Fin q × Fin q)}
    (a b : Record F r t ↥S ↥T K N) (eq : ∀ i, a.body Subtype.val i = b.body Subtype.val i)
    (hc : ∀ j : T, ∃ i x, (j, x) ∈ a.ports i) : a = b := by
  obtain ⟨ar, ap, al, af⟩ := a
  obtain ⟨br, bp, bl, bf⟩ := b
  have hp (i : S) := congrArg Body.ports (eq i)
  change ∀ i : S, (ap i).map (fun x => (x.1.val, x.2, al x.1)) =
    (bp i).map (fun x => (x.1.val, x.2, bl x.1)) at hp
  congr 1
  · exact funext fun i => congrArg Body.rows (eq i)
  · funext i
    have he := congrArg (List.map (fun t => (t.1, t.2.1))) (hp i)
    apply (Subtype.val_injective.prodMap Function.injective_id).list_map
    simp only [List.map_map, Function.comp_def] at he
    exact he
  · funext j
    obtain ⟨i, z, h⟩ := hc j
    have hi : (j.val, z, al j) ∈ (bp i).map (fun x => (x.1.val, x.2, bl x.1)) := by
      rw [← hp]; exact List.mem_map_of_mem h
    obtain ⟨⟨k, y⟩, _, he⟩ := List.mem_map.mp hi
    have hk : k = j := Subtype.ext (congrArg Prod.fst he)
    subst k
    exact (congrArg (fun u => u.2.2) he).symm
  · exact funext fun i => congrArg Body.footprint (eq i)

/-- Printing loses no information on complete panels. -/
theorem unique (v : Panel F r t q U K N) (hc : p.complete) (hc' : v.complete)
    (hv : p.printed = v.printed) (h₁ : p.center.val = v.center.val)
    (h₂ : p.pos = v.pos) (h₃ : p.fresh = v.fresh) : p = v := by
  have ha : p.vertices = v.vertices := by rw [← p.colors, ← v.colors, hv]
  have hb : p.edges = v.edges := by ext j; rw [p.endpoints hc, v.endpoints hc', hv]
  obtain ⟨A, B, c, a, y, g⟩ := p
  obtain ⟨A', B', c', a', y', g'⟩ := v
  dsimp only at ha hb h₁ h₂ h₃
  subst A' B' y' g'
  have eq : c = c' := Subtype.ext h₁
  subst c'
  congr 1
  apply input_eq a a' _ hc
  intro i
  have h : (i.val, a.body Subtype.val i) ∈ (Panel.mk A B c a' y g).printed := by
    rw [← hv]; exact mem_image_of_mem _ (mem_univ i)
  obtain ⟨j, _, he⟩ := mem_image.mp h
  have hj : j = i := Subtype.ext (congrArg Prod.fst he)
  subst j
  exact (congrArg Prod.snd he).symm

end Panel
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-! # Reading the geometric neighborhood in short colors -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open Finset
open scoped Classical
variable {F V E K N : Type} {r t m d h U q : ℕ} [Fintype V] [Fintype E]

def Atlas.ball (a : Atlas V E m d h) (U : ℕ) (v : V) := univ.filter (a.near U v)

namespace Palette
variable {a : Atlas V E m d h} (π : Palette a (2 * U + 2) q)
    (G : Record F r t V E K N) (hG : Incident G a) (v : V) (z : F) (ν : ℕ → K)

include hG in
theorem panel_complete : (π.panel U G v z ν).complete := by
  intro j
  let e := π.seam U v j
  have inc : ∃ w, a.near U v w ∧ e ∈ (G.ports w).map Prod.fst := by
    rcases (π.seam_spec U v j).1 with h|h
    · exact ⟨a.src e, h, (hG.endpoints _ _).mpr (.inl rfl)⟩
    · exact ⟨a.dst e, h, (hG.endpoints _ _).mpr (.inr rfl)⟩
  obtain ⟨w, hw, he⟩ := inc
  obtain ⟨i, rfl⟩ := (π.vertex_range le_rfl).mpr hw
  rw [(π.view le_rfl hG).ports i, List.map_map] at he
  obtain ⟨⟨k, l⟩, hk, eq⟩ := List.mem_map.mp he
  have : k = j := (π.seam U v).injective eq
  subst k
  exact ⟨i, l, hk⟩

include hG in
theorem panel_printed : (π.panel U G v z ν).printed =
    (a.ball U v).image (fun i => (π.mark i, G.body π.edge i)) := by
  have eq : π.edge ∘ π.seam U v = Subtype.val := funext fun i => (π.seam_spec U v i).2
  have body (i : π.vertices U v) :
      (π.extract U v G).body Subtype.val i = G.body π.edge (π.vertex U v i) := by
    rw [(π.view le_rfl hG).body, eq]
  change univ.image (fun i : π.vertices U v => (i.val, (π.extract U v G).body Subtype.val i)) = _
  ext p
  simp only [mem_image, mem_univ, true_and, Atlas.ball, mem_filter_univ]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨π.vertex U v i, (π.vertex_spec U v i).1,
      Prod.ext (π.vertex_spec U v i).2 (body i).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i, rfl⟩ := (π.vertex_range le_rfl).mpr hw
    exact ⟨i, Prod.ext (π.vertex_spec U v i).2.symm (body i)⟩

omit [Fintype E] in
theorem vertex_at {w : V} (hv : a.near (U + 1) v w) (i : π.vertices U v) :
    π.mark w = i.val ↔ w = π.vertex U v i := by
  refine ⟨fun e => ?_, fun e => e ▸ (π.vertex_spec U v i).2⟩
  apply π.injective_at (by omega) hv ((π.vertex_spec U v i).1.mono (by omega))
  exact e.trans (π.vertex_spec U v i).2.symm

omit [Fintype V] in
theorem seam_at {w : V} (hv : a.near (U + 1) v w) (e : E) (he : a.src e = w ∨ a.dst e = w)
    (i : π.labels U v) : π.edge e = i.val ↔ e = π.seam U v i := by
  let j := π.seam U v i
  have ht := (π.seam_spec U v i).1.near
  refine ⟨fun h => ?_, fun e => e ▸ (π.seam_spec U v i).2⟩
  have both : π.edge e = π.edge j := h.trans (π.seam_spec U v i).2.symm
  obtain ⟨hs, hd⟩ := Prod.mk.inj both
  apply a.links
  rcases he with rfl|rfl
  · have hu : a.src e = a.src j := π.injective_at (by omega) hv ht.1 hs
    have hnear : a.near 1 (a.src e) (a.dst j) := by rw [hu]; exact a.near_edge j
    exact Prod.ext hu (π.injective_at (by omega) (a.near_edge e) hnear hd)
  · have hu : a.dst e = a.dst j := π.injective_at (by omega) hv ht.2 hd
    have hnear : a.near 1 (a.dst e) (a.src j) := by rw [hu]; exact (a.near_edge j).symm
    exact Prod.ext (π.injective_at (by omega) (a.near_edge e).symm hnear hs) hu

end Palette
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-!
# Replies from one local lookup

The reply lists the changed station rows, key catalogs and seam
levels by color. Receivers keep their original port order.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open Finset
open scoped Classical
variable {F K N J L V E : Type} {r t m d h U q : ℕ}

abbrev TileSet (F : Type) (r t q : ℕ) (K N : Type) := Finset (Fin q × Tile F r t q K N)

def Record.tile (G : Record F r t V E K N) (tag : E → Fin q × Fin q)
    (info : V → Catalog K) (v : V) : Tile F r t q K N := ⟨G.body tag v, info v⟩

structure Reply (F : Type) (r t q : ℕ) (K N : Type) where
  weight : F
  cell : Fin q → Option (List (Entry F r t K N) × Finset K × Catalog K)
  level : Fin q × Fin q → Option ℕ

def Reply.apply (x : Reply F r t q K N) (v : Fin q) (y : Tile F r t q K N) : Tile F r t q K N :=
  let data := (x.cell v).getD (y.rows, y.footprint, y.catalog)
  ⟨⟨data.1, y.ports.map (fun i => (i.1, i.2.1, (x.level i.1).getD i.2.2)), data.2.1⟩, data.2.2⟩

def Panel.reply (x : Panel F r t q U K N) (action : Script F r t x.vertices x.edges K N)
    (choice : action.I) (input : TileSet F r t q K N) : Reply F r t q K N where
  weight := action.weight choice
  cell v := if hv : v ∈ x.vertices then
      let i := ⟨v, hv⟩
      let seen := (action.result choice).footprint i
      some ((action.result choice).rows i, seen,
        collect seen (fun j : input => j.val.2.catalog) (action.fresh choice))
    else none
  level v := if hv : v ∈ x.edges then some ((action.result choice).level ⟨v, hv⟩) else none

def TileSet.bodies (s : TileSet F r t q K N) :=
  s.image (fun i => (i.1, i.2.toBody))

/-- The lookup is defined on arbitrary inputs. A malformed description
or an out-of-range selector gives no reply. -/
def TileSet.get [Field F] [Fintype F] (s : TileSet F r t q K N)
    (p l g H M D : ℕ) [ExpChar F p] (hF : M * (2 * D + 1) < Fintype.card F)
    (i : Fin q) (z : F) (f : Fin (U + 1) → K) (j : ℕ) : Option (Reply F r t q K N) :=
  if h : ∃ a : Panel F r t q U K N,
      a.complete ∧ a.printed = s.bodies ∧ a.center.val = i ∧ a.pos = z ∧ a.fresh = f then
    let a := h.choose
    let u := a.action p l g H M D hF
    if hj : j < Fintype.card u.I then
      some (a.reply u ((Fintype.equivFin u.I).symm ⟨j, hj⟩) s) else none
  else none

theorem TileSet.get_spec [Field F] [Fintype F] (s : TileSet F r t q K N)
    (p l g H M D : ℕ) [ExpChar F p] (hF : M * (2 * D + 1) < Fintype.card F)
    (x : Panel F r t q U K N) (hc : x.complete) (he : x.printed = s.bodies) (j : ℕ) :
    let u := x.action p l g H M D hF
    s.get p l g H M D hF x.center.val x.pos x.fresh j =
      if hj : j < Fintype.card u.I then
        some (x.reply u ((Fintype.equivFin u.I).symm ⟨j, hj⟩) s) else none := by
  have ex : ∃ a : Panel F r t q U K N,
      a.complete ∧ a.printed = s.bodies ∧ a.center.val = x.center.val ∧ a.pos = x.pos ∧ a.fresh = x.fresh :=
    ⟨x, hc, he, rfl, rfl, rfl⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ex.choose_spec
  have eq := ex.choose.unique x h₁ hc (h₂.trans he.symm) h₃ h₄ h₅
  rw [TileSet.get, dif_pos ex, eq]

namespace Palette
variable [Fintype V] {a : Atlas V E m d h} (π : Palette a (2 * U + 2) q)
    (G : Record F r t V E K N) (info : V → Catalog K) (v : V)

def tiles : TileSet F r t q K N :=
  (a.ball U v).image fun i => (π.mark i, G.tile π.edge info i)

theorem bodies [Fintype E] (hG : Incident G a) (z : F) (ν : ℕ → K) :
    (π.panel U G v z ν).printed = (π.tiles G info v).bodies := by
  rw [panel_printed π G hG, TileSet.bodies, tiles, image_image]
  rfl

theorem collect_eq (seen : Finset K) (fresh : List (K × ℕ)) :
    collect seen (fun i : π.tiles G info v => i.val.2.catalog) fresh =
      collect seen (info ∘ π.vertex U v) fresh := by
  ext ⟨k, d⟩
  simp only [mem_collect]
  have eq : (∃ i : π.tiles G info v, (k, d) ∈ i.val.2.catalog) ↔
      (∃ i, (k, d) ∈ (info ∘ π.vertex U v) i) := by
    constructor
    · rintro ⟨⟨_, h⟩, he⟩
      obtain ⟨w, hw, rfl⟩ := mem_image.mp h
      obtain ⟨j, rfl⟩ := (π.vertex_range le_rfl).mpr (mem_filter.mp hw).2
      exact ⟨j, he⟩
    · rintro ⟨j, h⟩
      let w := π.vertex U v j
      have hw : w ∈ a.ball U v := mem_filter_univ _ |>.mpr (π.vertex_spec U v j).1
      exact ⟨⟨_, mem_image_of_mem _ hw⟩, h⟩
  rw [eq]

end Palette
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-! # A cell receives at most one reply in a wave -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Frame
open scoped Classical
variable {F V E T X N J L : Type} [Field F] {r t m d h U R Q W : ℕ}
  {a : Atlas V E m d h} {π : Palette a (2 * U + 2) R}
  {plan : Plan F π W} {ref : Reference J L N V E T X}
  {origin : Stage F r t T V E X} {g H : ℕ}
  [Fintype V] [Fintype E] [Fintype F]
  (c : Palette a (horizon U W 0) Q) (p l : ℕ) [ExpChar F p] {M D : ℕ}
  (hF : M * (2 * D + 1) < Fintype.card F) (j : Fin W)
  (x : Frame plan ref origin (p ^ l) g H Q j.val)

local notation "C" => commands c p l hF j x
local notation "root" => plan.root j
variable (sel : Wave.Index (commands c p l hF j x)) (size : V → ℕ)

def panel (i : Fin (plan.count j)) :=
  π.panel U x.record (root i) (plan.pos j i) (created (U := U) c.mark j (root i))

def reply (i : Fin (plan.count j)) :=
  (panel c p l j x i).reply (C i).action (sel i) (π.tiles x.record (info size x) (root i))

local notation "ans" => reply c p l hF j x sel size
local notation "G" => Wave.update C x.record sel
local notation "Q'" => Wave.carryInfo C sel (info size x)

omit [Field F] [Fintype V] [Fintype E] [Fintype F] in
theorem sole {i k : Fin (plan.count j)} {v : V}
    (hi : a.near (U + 1) (root i) v) (hk : a.near (U + 1) (root k) v) : i = k :=
  (plan.root j).injective (π.distinguish ((hi.join hk.symm).mono (by omega)) (plan.same j i k))

private theorem no_vertex {v : V} (h : ∀ i, ¬a.near U (root i) v) :
    v ∉ Wave.vertices C := by
  rintro ⟨i, hi⟩
  exact h i ((π.vertex_range le_rfl).mp hi)

private theorem no_seam {e : E} (h : ∀ i, ¬a.touches U (root i) e) :
    e ∉ Wave.edges C := by
  rintro ⟨i, hi⟩
  exact h i ((π.seam_range le_rfl).mp hi)

private theorem local_data (v : V) (i : Fin (plan.count j)) (hv : a.near (U + 1) (root i) v) :
    ((G).rows v, (G).footprint v, Q' v) =
      ((ans i).cell (π.mark v)).getD (x.record.rows v, x.record.footprint v, info size x v) := by
  have sep := (prepared c p l hF j x).separate.vertex
  let u := root i
  by_cases h : π.mark v ∈ π.vertices U u
  · let w : (C i).vertices := ⟨π.mark v, h⟩
    have he : v = (C i).ref.vertex w := (π.vertex_at u hv w).mp rfl
    simp only [Wave.update, Wave.carryInfo]
    conv_lhs => rw [he]
    simp only [Wave.write_at _ _ _ sep i w]
    unfold reply Panel.reply
    simp only [panel, Palette.panel, show π.mark v ∈ π.vertices U (root i) from h,
      ↓reduceDIte, Option.getD_some, Palette.collect_eq]
    rfl
  · have hn : v ∉ Wave.vertices C := by
      apply no_vertex
      intro k hk
      have e := sole j hv (hk.mono (by omega))
      subst k
      obtain ⟨w, hw⟩ := (π.vertex_range le_rfl).mpr hk
      exact h (hw ▸ (π.vertex_spec U _ w).2.symm ▸ w.property)
    simp only [Wave.update, Wave.carryInfo, Wave.write_away _ _ _ v hn]
    simp only [reply, Panel.reply, panel, Palette.panel, show π.mark v ∉ π.vertices U (root i) from h,
      ↓reduceDIte, Option.getD_none]

private theorem local_level (v : V) (i : Fin (plan.count j)) (hv : a.near (U + 1) (root i) v)
    (e : E) (he : a.src e = v ∨ a.dst e = v) :
    (G).level e = ((ans i).level (π.edge e)).getD (x.record.level e) := by
  let u := root i
  by_cases h : π.edge e ∈ π.labels U u
  · let w : (C i).edges := ⟨π.edge e, h⟩
    have hw : e = (C i).ref.edge w := (π.seam_at u hv e he w).mp rfl
    simp only [Wave.update]
    conv_lhs => rw [hw]
    rw [Wave.write_at _ _ _ (prepared c p l hF j x).separate.edge i w]
    simp only [reply, Panel.reply, panel, Palette.panel, show π.edge e ∈ π.labels U (root i) from h,
      ↓reduceDIte, Option.getD_some]
    rfl
  · have hn : e ∉ Wave.edges C := by
      apply no_seam
      intro k hk
      have near : a.near (U + 1) (root k) v := he.elim (fun t => t ▸ hk.near.1) (fun t => t ▸ hk.near.2)
      have eq := sole j hv near
      subst k
      obtain ⟨w, hw⟩ := (π.seam_range le_rfl).mpr hk
      exact h (hw ▸ (π.seam_spec U _ w).2.symm ▸ w.property)
    simp only [Wave.update, Wave.write_away _ _ _ e hn]
    simp only [reply, Panel.reply, panel, Palette.panel, show π.edge e ∉ π.labels U (root i) from h,
      ↓reduceDIte, Option.getD_none]

omit [Fintype V] [Fintype E] [Fintype F] [ExpChar F p] in
private theorem incidents (v : V) (k : E × F) (hk : k ∈ x.record.ports v) :
    a.src k.1 = v ∨ a.dst k.1 = v :=
  ((x.match'.incident x.layout).endpoints _ _).mp (List.mem_map_of_mem hk)

theorem receive (v : V) (i : Fin (plan.count j)) (hv : a.near (U + 1) (root i) v) :
    (G).tile π.edge Q' v = (ans i).apply (π.mark v) (x.record.tile π.edge (info size x) v) := by
  have h := local_data c p l hF j x sel size v i hv
  unfold Record.tile Record.body Reply.apply
  dsimp only
  rw [← h]
  congr 2
  rw [List.map_map]
  apply List.map_congr_left
  intro k hk
  have e := local_level c p l hF j x sel size v i hv k.1 (incidents p l j x v k hk)
  exact congrArg (fun n => (π.edge k.1, k.2, n)) e

theorem untouched (v : V) (hv : ∀ i, ¬a.near (U + 1) (root i) v) :
    (G).tile π.edge Q' v = x.record.tile π.edge (info size x) v := by
  have hn : v ∉ Wave.vertices C :=
    no_vertex c p l hF j x (fun i h => hv i (h.mono (by omega)))
  have level (k : E × F) (hk : k ∈ x.record.ports v) : (G).level k.1 = x.record.level k.1 := by
    simp only [Wave.update]
    apply Wave.write_away
    apply no_seam c p l hF j x
    intro i hit
    rcases incidents p l j x v k hk with hl|hr
    · exact hv i (hl ▸ hit.near.1)
    · exact hv i (hr ▸ hit.near.2)
  simp only [Record.tile, Record.body, Wave.update, Wave.carryInfo, Wave.write_away _ _ _ v hn]
  congr 2
  apply List.map_congr_left
  intro k hk
  exact congrArg (fun n => (π.edge k.1, k.2, n)) (level k hk)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Frame
end

/-!
# A wave on short records

There is one record per host and block. The two colors and the
original positions never change. Vacant cells have no tile.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset Coloring Assembly
open scoped Classical
variable {F V E T X J L N : Type} {m d h r t U R Q M : ℕ}

abbrev Metadata (F : Type) (r t R Q U M : ℕ) (N : Type) :=
  Option (Fin R × Fin Q × (Fin M → F) × Tile F r t R (Stamp Q (R * M) U) N)


namespace Atlas
variable (a : Atlas V E m d h)

/-- An unoccupied address is explicitly vacant. -/
def fill {α : Type} (f : V → α) : B m × B h → Option α :=
  Function.extend a.coord (some ∘ f) (fun _ => none)

theorem fill_at {α : Type} (f : V → α) (i : V) : a.fill f (a.coord i) = some (f i) :=
  a.coord.injective.extend_apply _ _ _

theorem fill_away {α : Type} (f : V → α) {i : B m × B h} (hi : i ∉ Set.range a.coord) :
    a.fill f i = none := Function.extend_apply' _ _ _ hi

def around (k : ℕ) (v : B m × B h) (i : B ((d + 1) * k)) : B m × B h :=
  (Neighborhood.expand k a.graph v.1 i, v.2)

@[simp] theorem around_zero (k : ℕ) (v : B m × B h) : a.around k v 0 = v :=
  Prod.ext (Neighborhood.origin) rfl

theorem around_iff (k : ℕ) (x y : V) :
    (∃ i, a.around k (a.coord x) i = a.coord y) ↔ a.near k x y := by
  constructor
  · rintro ⟨i, e⟩
    have hb := congrArg Prod.snd e
    have hc := congrArg Prod.fst e
    exact ⟨hb, Neighborhood.mem.mp ⟨i, hc⟩⟩
  · rintro ⟨hb, hh⟩
    obtain ⟨i, hi⟩ := Neighborhood.mem.mpr hh
    exact ⟨i, Prod.ext hi hb⟩

end Atlas

/-- Erase the extra fields before looking up a panel. -/
def visible {I : Type} [Fintype I] (f : I → Metadata F r t R Q U M N) :
    TileSet F r t R (Stamp Q (R * M) U) N :=
  univ.biUnion fun i => (f i).elim ∅ (fun v => {(v.1, v.2.2.2)})

namespace Palette

variable {a : Atlas V E m d h} (π : Palette a (2 * U + 2) R)
  (c : Palette a (horizon U (R * M) 0) Q) (pos : V → Fin M → F)
  (G : Record F r t V E (Stamp Q (R * M) U) N) (info : V → Catalog (Stamp Q (R * M) U))

def records : B m × B h → Metadata F r t R Q U M N :=
  a.fill (fun v => (π.mark v, c.mark v, pos v, G.tile π.edge info v))

theorem records_at (v : V) :
    π.records c pos G info (a.coord v) = some (π.mark v, c.mark v, pos v, G.tile π.edge info v) :=
  a.fill_at _ _

theorem records_away {i : B m × B h} (hi : i ∉ Set.range a.coord) :
    π.records c pos G info i = none := a.fill_away _ hi

theorem window [Fintype V] (v : V) :
    visible (π.records c pos G info ∘ a.around U (a.coord v)) = π.tiles G info v := by
  ext z
  simp only [visible, mem_biUnion, mem_univ, true_and, Function.comp_apply, tiles, mem_image,
    Atlas.ball, mem_filter_univ]
  constructor
  · rintro ⟨i, hi⟩
    by_cases he : a.around U (a.coord v) i ∈ Set.range a.coord
    · obtain ⟨w, hw⟩ := he
      rw [← hw, records_at] at hi
      exact ⟨w, (a.around_iff U v w).mp ⟨i, hw.symm⟩, (mem_singleton.mp hi).symm⟩
    · rw [records_away _ _ _ _ _ he] at hi
      simp at hi
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i, hi⟩ := (a.around_iff U v w).mpr hw
    exact ⟨i, by rw [hi, records_at]; simp⟩

end Palette
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Wiring -/

/-!
# Reading a short neighbor address from colors

Only occupied cells have a color. Colors can repeat between blocks
and outside the neighborhood of a cell.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print

open Coloring Assembly Surface.Local
open scoped Classical

abbrev Step (d : ℕ) := B ((d + 1) * 1)
abbrev Sight (d : ℕ) (X : Type) := Step d → Step d → X

variable {d m h q R : ℕ} {X V E : Type}

def search (f : Step d → Option X) (x : X) : Step d :=
  if f 0 = some x then 0 else if H : ∃ i, f i = some x then H.choose else 0

theorem search_hit (f : Step d → Option X) (x : X) (h : ∃ i, f i = some x) :
    f (search f x) = some x := by
  unfold search
  rw [dif_pos h]
  split_ifs with h'
  · exact h'
  · exact h.choose_spec

def Sight.turn (o : Sight d (Option X)) (x y : X) : Step d :=
  search (o (search (o 0) x)) y

def scan (a : Atlas V E m d h) (f : B m × B h → X) (x : B m × B h) : Sight d X :=
  fun i j => f (a.around 1 (a.around 1 x i) j)

variable {a : Atlas V E m d h} (π : Palette a R q) (hR : 2 ≤ R)

def colors (v : V) := scan a (a.fill π.mark) (a.coord v)

include hR in
theorem recognized {v w : V} (h : a.near 1 v w) (i : Step d) :
    a.fill π.mark (a.around 1 (a.coord v) i) = some (π.mark w) ↔
      a.around 1 (a.coord v) i = a.coord w := by
  constructor
  · intro e
    by_cases hi : a.around 1 (a.coord v) i ∈ Set.range a.coord
    · obtain ⟨z, hz⟩ := hi
      rw [← hz, a.fill_at] at e
      exact hz.symm.trans (congrArg a.coord (π.injective_at hR
        ((a.around_iff 1 v z).mp ⟨i, hz.symm⟩) h (Option.some.inj e)))
    · simp [a.fill_away _ hi] at e
  · intro e; rw [e, a.fill_at]

include hR in
theorem located {v w : V} (h : a.near 1 v w) :
    a.around 1 (a.coord v) (search (colors π v 0) (π.mark w)) = a.coord w := by
  have hf (i) : colors π v 0 i = some (π.mark w) ↔ a.around 1 (a.coord v) i = a.coord w := by
    simpa only [colors, scan, Atlas.around_zero] using recognized π hR h i
  exact (hf _).mp (search_hit _ _ (by
    obtain ⟨i, hi⟩ := (a.around_iff 1 v w).mpr h
    exact ⟨i, (hf i).mpr hi⟩))

include hR in
theorem turn_eq {v w : V} (h : a.near 1 v w) (x : Fin q) :
    (colors π v).turn (π.mark w) x = search (colors π w 0) x := by
  unfold Sight.turn
  congr 1
  funext i
  change a.fill π.mark (a.around 1 (a.around 1 (a.coord v) _) i) = _
  rw [located π hR h]
  simp [colors, scan]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-!
# Cell data recovered from the terminal motion record

The exterior widths are read at the original immobile marks. The
new information consists of two chunk shapes per station and one per
seam end. Absolute motion-history indices are replaced by aliases.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical Surface Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Place item Profile secondList)

abbrev Vector (M : ℕ) := Fin M → ℕ

structure Shapes (M : ℕ) where
  rows : List (Vector M × Vector M)
  ports : List (Vector M)

variable {F T V E X J I K N Z : Type} {r t M n q : ℕ}
  {s : Stage F (M * r) (M * t) T V E X}

def shapeStamp (s : Stage F (M * r) (M * t) T V E X) (p : Profile s.scene.cell s.scene.level) (v : V) :
    Shapes M where
  rows := (secondList s.scene.cell v).map fun i =>
    (fun j => ((p.1 (.inr i)).val j).val, fun j => ((p.2 i).val j).val)
  ports := (s.scene.cell v).ports.map fun i j => ((p.1 (.inl i.1)).val j).val

def indexed {A : Type} (l : List A) := List.ofFn fun i : Fin l.length => (i.val, l.get i)

def ofTile (u : Tile F (M * r) (M * t) q K N) (mark : Fin q) (number : ℕ → Role → Z)
    (ext : Option N → Bool → ℕ) (b : Shapes M) : Sheet F (Fin q) Z K M r t where
  mark := mark
  rows := (indexed u.rows).zipWith (fun ⟨j, x⟩ d =>
    ⟨number j x.role, x.pos, ext x.name, x.reads, x.reads.toFinset, x.label, d.1, d.2⟩) b.rows
  ports := u.ports.zipWith (fun j d => ⟨j.1, j.2.1, d⟩) b.ports
  catalog := u.catalog.image (fun j => (j.1, Key.info (M * t) j.2))

variable {R : Reference J I N V E T X} {β : V ⊕ ℕ → K}
  {B : Record F (M * r) (M * t) V E K N} (h : Matches R.world β s B)

theorem indexed_rows (v : V) :
    indexed (B.rows v) = (secondList s.scene.cell v).map (fun i => (i.2.val, h.row i)) := by
  have he : (s.scene.cell v).stations.length = (B.rows v).length := (h.rows v).length_eq
  unfold indexed secondList
  rw [List.map_map, ← List.ofFn_eq_map]
  apply List.ext_get
  · simp [he]
  · intro i hi hj
    rw [List.get_ofFn, List.get_ofFn]
    rfl

variable [Fintype V] {Y : Alphabet V} {a b : Wire} {Q : Key.Source Y a b s}
  (m : Marking (Key.share s Q) (Fin q) Z K) (hkey : m.key = β ∘ Key.name s.hidden)

include h hkey

theorem footprint (v : V) : ((Key.share s Q).seen v).image m.key = B.footprint v := by
  rw [← h.footprint v]
  ext i
  simp only [Finset.mem_image, hkey, Function.comp_apply]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨_, Key.mem_filter.mp hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨k, rfl⟩ := Key.exists_name _ _ (h.known v j hj)
    exact ⟨k, Key.mem_filter.mpr hj, rfl⟩

private theorem visible (i : Place s.scene.cell) :
    ((Key.share s Q).reads i).image m.key = (h.row i).reads.toFinset := by
  obtain ⟨u, hu, hd⟩ := (h.represents i).label
  rw [← hu]
  ext j
  simp only [Finset.mem_image, hkey, Function.comp_apply, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨_, List.mem_toFinset.mp (hd.1.symm ▸ Key.mem_filter.mp hk), rfl⟩
  · rintro ⟨k, hk, rfl⟩
    have ht := hd.1 ▸ List.mem_toFinset.mpr hk
    obtain ⟨j, rfl⟩ := Key.exists_name _ _ ((h.represents i).known k ht)
    exact ⟨j, Key.mem_filter.mpr ht, rfl⟩

theorem ofTile_eq (L : Order.Rules (Key.share s Q)) (size : V → ℕ) (number : ℕ → Role → Z)
    (ext : V → Option N → Bool → ℕ) (p : Profile s.scene.cell s.scene.level)
    (hnum : ∀ i, m.number i = number i.2.val (h.row i).role)
    (hext : ∀ i b, cond b (L.right.ports i).length (L.left.ports i).length = ext i.1 (h.row i).name b)
    (hlabel : ∀ i, L.label i = (h.row i).label ∧ (L.reads i).map m.key = (h.row i).reads)
    (hinfo : ∀ k, ((Key.alphabet Y (M * t) s.hidden).width k, L.signal k) =
      Key.info (M * t) (kind size s.hidden (Key.name s.hidden k))) (v : V) :
    ofTile ⟨B.body m.edge v, catalog size β s v⟩ (m.mark v) number (ext v) (shapeStamp s p v) =
      m.sheet L p v := by
  have hp : (s.scene.cell v).ports = B.ports v := by
    have hh := h.ports v
    change (s.scene.cell v).ports = (B.ports v).map id at hh
    simpa using hh
  unfold ofTile Marking.sheet
  congr 1
  · change (indexed (B.rows v)).zipWith _ (shapeStamp s p v).rows = _
    rw [indexed_rows h]
    simp only [shapeStamp, List.zipWith_map_left, List.zipWith_map_right, List.zipWith_self]
    apply List.map_congr_left
    intro i hi
    obtain ⟨l, _, heq⟩ := List.mem_map.mp hi
    have hj : i.1 = v := congrArg Sigma.fst heq.symm
    have hl := hlabel i
    have hv := visible h m hkey i
    have he := (h.represents i).pos
    simp only [Marking.rowData, hnum i, he, hl.1, hl.2, hv, hext, hj]
  · change ((B.ports v).map _).zipWith _ (shapeStamp s p v).ports = _
    rw [← hp]
    simp only [shapeStamp, List.zipWith_map_left, List.zipWith_map_right, List.zipWith_self]
    rfl
  · change (catalog size β s v).image _ = ((Key.share s Q).seen v).image _
    have hi (j : Key V s.hidden) :
        m.entry L j = (β (Key.name s.hidden j), Key.info (M * t) (kind size s.hidden (Key.name s.hidden j))) :=
      Prod.ext (congrFun hkey j) (hinfo j)
    ext x
    simp only [catalog, Finset.image_image, Finset.mem_image, Function.comp_apply, hi]
    constructor
    · rintro ⟨j, hj, hx⟩
      obtain ⟨k, rfl⟩ := Key.exists_name _ _ (h.known v _ hj)
      exact ⟨k, Key.mem_filter.mpr hj, hx⟩
    · rintro ⟨k, hk, hx⟩
      exact ⟨_, Key.mem_filter.mp hk, hx⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-!
# Local tests for a global profile

Only the source records the shape of a seam. Unused selector fields
have quota zero, so their only possible assignment is zero.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Sharing Profile Place secondList item)

structure Quotas (J Z : Type) where
  mark : J
  rows : List (Z × ℕ × ℕ)
  ports : List ((J × J) × ℕ)

variable {F U X E V K J Z A I : Type} {M r t : ℕ}

def Quotas.items (q : Quotas J Z) : Set (Axis J Z × ℕ) :=
  {k | (∃ p ∈ q.ports, p.1.1 = q.mark ∧ k = (.inl p.1.2, p.2)) ∨
    (∃ i ∈ q.rows, k = (.inr (false, i.1), i.2.1) ∨ k = (.inr (true, i.1), i.2.2))}

def quota (q : Option (Quotas J Z)) (i : Axis J Z) : ℕ :=
  if h : ∃ n, ∃ t ∈ q, (i, n) ∈ t.items then h.choose else 0

def Quotas.stamp (q : Quotas J Z) (f : J → Axis J Z → Vector M) : Shapes M where
  rows := q.rows.map fun i => (f q.mark (.inr (false, i.1)), f q.mark (.inr (true, i.1)))
  ports := q.ports.map fun p => f p.1.1 (.inl p.1.2)

namespace Marking
variable {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} (m : Marking S J Z A) (e : E → ℕ)

def quotas (v : V) : Quotas J Z :=
  ⟨m.mark v, (secondList C v).map fun i => (m.number i, (item C i).a, (item C i).b),
    (C v).ports.map fun p => (m.edge p.1, e p.1)⟩

theorem row_here (v : V) (i : Place C) : i ∈ secondList C v ↔ i.1 = v := by
  constructor
  · rintro hi
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
    rfl
  · rintro rfl
    exact List.mem_map.mpr ⟨i.2, List.mem_finRange _, rfl⟩

theorem items (v : V) (i : Axis J Z) (n : ℕ) :
    (i, n) ∈ (m.quotas e v).items ↔ ∃ j, m.address j = (v, i) ∧ cost C e j = n := by
  constructor
  · rintro (⟨_, hp, he, hi⟩|⟨_, hx, hi⟩)
    · obtain ⟨⟨j, w⟩, hj, rfl⟩ := List.mem_map.mp hp
      have hs : S.src j = v := by
        rcases S.meets v (j, w) hj with h|h
        · exact h
        · exact (m.marks j (he.trans (congrArg m.mark h.symm))).trans h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
      exact ⟨.inl (.inl j), Prod.ext hs rfl, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have he := (row_here v j).mp hj
      rcases hi with hi|hi <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
      · exact ⟨.inl (.inr j), Prod.ext he rfl, rfl⟩
      · exact ⟨.inr j, Prod.ext he rfl, rfl⟩
  · rintro ⟨(j|j)|j, hj, rfl⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj
    · obtain ⟨w, hw⟩ := m.ports (S.src j) j (.inl rfl)
      exact .inl ⟨_, List.mem_map_of_mem hw, rfl, rfl⟩
    · exact .inr ⟨_, List.mem_map_of_mem ((row_here _ j).mpr rfl), .inl rfl⟩
    · exact .inr ⟨_, List.mem_map_of_mem ((row_here _ j).mpr rfl), .inr rfl⟩

variable (loc : V ↪ I) (qs : I → Option (Quotas J Z))
  (hl : ∀ v, qs (loc v) = some (m.quotas e v)) (hv : ∀ i ∉ Set.range loc, qs i = none)

include hl hv in
theorem target_eq (i : I) (j : Axis J Z) :
    quota (qs i) j = Pick.target (m.shapeSeat loc) (cost C e) (i, j) := by
  have he (n : ℕ) : (∃ t ∈ qs i, (j, n) ∈ t.items) ↔
      ∃ k, m.shapeSeat loc k = (i, j) ∧ cost C e k = n := by
    constructor
    · rintro ⟨t, ht, hj⟩
      by_cases hi : i ∈ Set.range loc
      · obtain ⟨v, rfl⟩ := hi
        rw [hl] at ht
        cases Option.some.inj ht
        obtain ⟨k, hk, rfl⟩ := (m.items e v j n).mp hj
        exact ⟨k, congrArg (Prod.map loc id) hk, rfl⟩
      · simp [hv i hi] at ht
    · rintro ⟨k, hk, rfl⟩
      change (loc (m.address k).1, (m.address k).2) = (i, j) at hk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      exact ⟨_, hl _, (m.items ..).mpr ⟨k, rfl, rfl⟩⟩
  unfold quota Pick.target
  split_ifs with ht
  · obtain ⟨k, hk, he⟩ := (he _).mp ht.choose_spec
    exact he.symm.trans ((m.shapeSeat loc).injective.extend_apply _ _ _).symm |>.trans
      (congrArg _ hk)
  · symm
    apply Function.extend_apply'
    rintro ⟨k, hk⟩
    exact ht ⟨_, (he _).mpr ⟨k, hk, rfl⟩⟩

end Marking
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-! # Extracting shape budgets, shapes and their scalar signs locally -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical Surface Surface.Local Finset
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Place item Profile secondList)

variable {F T V E X J I K N Z : Type} {r t M q : ℕ}
  {s : Stage F (M * r) (M * t) T V E X}

def ofBody (b : Body F r t q K N) (mark : Fin q) (number : ℕ → Role → Z) : Quotas (Fin q) Z :=
  ⟨mark, (indexed b.rows).map fun ⟨i, x⟩ => (number i x.role, x.a, x.b),
    b.ports.map fun j => (j.1, j.2.2)⟩

variable [Fintype V] {Y : Alphabet V} {a b : Wire} {Q : Key.Source Y a b s}
  {R : Reference J I N V E T X} {β : V ⊕ ℕ → K}
  {B : Record F (M * r) (M * t) V E K N} (h : Matches R.world β s B)
  (m : Marking (Key.share s Q) (Fin q) Z K)

theorem ofBody_eq (number : ℕ → Role → Z) (hnum : ∀ i, m.number i = number i.2.val (h.row i).role)
    (v : V) : ofBody (B.body m.edge v) (m.mark v) number = m.quotas s.scene.level v := by
  have hp : (s.scene.cell v).ports = B.ports v := by
    have hh := h.ports v
    change (s.scene.cell v).ports = (B.ports v).map id at hh
    simpa using hh
  have he (i : E) : s.scene.level i = B.level i := h.level i
  simp only [ofBody, Record.body, Marking.quotas, indexed_rows h, ← hp, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i _
    exact Prod.ext (hnum i).symm (Prod.ext (h.represents i).left.symm (h.represents i).right.symm)
  · apply List.map_congr_left
    intro i _
    exact Prod.ext rfl (he i.1).symm

theorem stamp_eq {I : Type} (loc : V ↪ I) (p : Profile s.scene.cell s.scene.level)
    {z : ℕ} (hz : ∀ j, cost s.scene.cell s.scene.level j < 2 ^ z) (v : V)
    (read : Fin q → Axis (Fin q) Z → Vector M)
    (ha : ∀ w, (w = v ∨ ∃ e, uses (Key.share s Q) v e ∧ Q.src e = w) → ∀ i j,
      read (m.mark w) i j = ((m.select loc _ hz).write p (loc w, i) j).val) :
    (m.quotas s.scene.level v).stamp read = shapeStamp s p v := by
  simp only [Marking.quotas, Quotas.stamp, shapeStamp, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hh := (Marking.row_here _ _).mp hi
    subst v
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · exact (ha _ (.inl rfl) _ _).trans (m.select_first loc _ hz p i j)
    · exact (ha _ (.inl rfl) _ _).trans (m.select_second loc _ hz p i j)
  · apply List.map_congr_left
    intro i hi
    exact funext fun j => (ha _ (.inr ⟨i.1, Q.meets v i hi, rfl⟩) _ _).trans
      (m.select_seam loc _ hz p i.1 j)

private theorem shuffle_map {A B : Type} (f : A → B) (g : B → Vector M) (l : List A) :
    Plant.shuffle g (List.finRange M) (l.map f) = Plant.shuffle (g ∘ f) (List.finRange M) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, Plant.shuffle, ih, Function.comp_apply, List.map_map, Function.comp_def]

def Shapes.sign (F : Type) [Field F] (p : Shapes M) : F :=
  (-1) ^ Plant.shuffle id (List.finRange M) (p.rows.map Prod.fst ++ p.ports) *
  (-1) ^ Plant.shuffle id (List.finRange M) (p.rows.map Prod.snd)

theorem sign_stamp [Field F] (p : Profile s.scene.cell s.scene.level) :
    ∏ v, (shapeStamp s p v).sign F = p.sign := by
  unfold Layout.Profile.sign
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro v _
  let f (i : Layout.Marked s.scene.cell) (j : Fin M) := ((p.1 (Layout.source s.scene.cell i)).val j).val
  let g (i : Place s.scene.cell) (j : Fin M) := ((p.2 i).val j).val
  have ha : (shapeStamp s p v).rows.map Prod.fst ++ (shapeStamp s p v).ports =
      (Layout.firstList s.scene.cell v).map f := by
    simp only [Layout.firstList, shapeStamp, List.map_append, List.map_map]
    rfl
  have hb : (shapeStamp s p v).rows.map Prod.snd = (secondList s.scene.cell v).map g := by
    simp only [shapeStamp, List.map_map]; rfl
  rw [Shapes.sign, ha, hb, shuffle_map, shuffle_map]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-!
# A single window for the final shape selection

A window contains the indicated station widths, the terminal records
and the proposed shape digits. Its score rejects invalid digits.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical Surface Surface.Local Coloring

structure Face (F : Type) (r t q : ℕ) (K N : Type) where
  ext : Option N → Bool → ℕ
  color : Fin q
  tile : Tile F r t q K N

abbrev Ballot (M q D k z : ℕ) := Axis (Fin q) (Number D k) → Digits M z

abbrev Lens (F K N : Type) (M r t q D k z d : ℕ) :=
  Sight d (Option (Face F (M * r) (M * t) q K N) × Ballot M q D k z)

variable {F K N : Type} {M r t q D k z d : ℕ}

def number (h : 0 < D ^ k) (i : ℕ) (j : Role) : Number D k :=
  (decide (j = .collector), ⟨i % D ^ k, Nat.mod_lt _ h⟩)

namespace Lens
variable (v : Lens F K N M r t q D k z d) (h : 0 < D ^ k)

def tone : Sight d (Option (Fin q)) := fun i j => (v i j).1.map Face.color

def nearby (j : Fin q) := v 0 (search (v.tone 0) j)
def read (x : Fin q) (j : Axis (Fin q) (Number D k)) : Vector M :=
  fun i => ((v.nearby x).2 j i).val

def ask := (v 0 0).1.map fun x => ofBody x.tile.toBody x.color (number h)

def valid := ∀ i, tally ((v 0 0).2 i) = quota (v.ask h) i

def plan (x : Face F (M * r) (M * t) q K N) : Shapes M :=
  (ofBody x.tile.toBody x.color (number h)).stamp v.read

def score [Field F] : F :=
  if v.valid h then (v 0 0).1.elim 1 (fun x => (v.plan h x).sign F) else 0

def keys : Finset (Fin q × K) :=
  Finset.univ.biUnion fun j => ((v.nearby j).1.elim ∅ (fun x => x.tile.footprint)).image (j, ·)

theorem keys_at (j : Fin q) (a : K) :
    (j, a) ∈ v.keys ↔ a ∈ (v.nearby j).1.elim ∅ (fun x => x.tile.footprint) := by
  simp [keys]

def page : Option (Page F (Fin q) (Number D k) K M r t) :=
  (v 0 0).1.map (fun x => (ofTile x.tile x.color (number h) x.ext (v.plan h x), v.keys))

end Lens

variable {V E : Type} {m b R : ℕ} {a : Atlas V E m d b} (π : Palette a R q)
  (f : V → Face F (M * r) (M * t) q K N) (sel : B m × B b → Ballot M q D k z)

def lens (a : Atlas V E m d b) (f : V → Face F (M * r) (M * t) q K N)
    (sel : B m × B b → Ballot M q D k z) (x : B m × B b) : Lens F K N M r t q D k z d :=
  scan a (fun i => (a.fill f i, sel i)) x

theorem center (x : B m × B b) : lens a f sel x 0 0 = (a.fill f x, sel x) := by
  simp [lens, scan]

variable (hf : ∀ i, (f i).color = π.mark i)
include hf

theorem tones (v : V) : (lens a f sel (a.coord v)).tone = colors π v := by
  have e (i) : (a.fill f i).map Face.color = a.fill π.mark i := by
    by_cases h : i ∈ Set.range a.coord
    · obtain ⟨w, rfl⟩ := h
      simp [a.fill_at, hf]
    · simp [a.fill_away _ h]
  exact funext fun i => funext fun j => e _

theorem close_by (hR : 2 ≤ R) {v w : V} (h : a.near 1 v w) :
    (lens a f sel (a.coord v)).nearby (π.mark w) = (some (f w), sel (a.coord w)) := by
  rw [Lens.nearby, tones π f sel hf]
  simp only [lens, scan, Atlas.around_zero, located π hR h, Atlas.fill_at]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-! # Agreement between terminal labels and the physical drawing -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print

open Surface Surface.Local Coloring Finset
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Alphabet Key Profile)
open scoped Classical

variable {F T V E X K N : Type} [Fintype V] {r t M q D k m d b R z : ℕ}
  {s : Stage F (M * r) (M * t) T V E X} {Y : Alphabet V} {x y : Wire} {Q : Key.Source Y x y s}
  {a : Atlas V E m d b} (π : Palette a R q) (hp : 0 < D ^ k)
  (W : Marking (Key.share s Q) (Fin q) (Number D k) K) (rules : Order.Rules (Key.share s Q))
  (f : V → Face F (M * r) (M * t) q K N)

structure Aligned : Prop where
  radius : 2 ≤ R
  mark : W.mark = π.mark
  color : ∀ i, (f i).color = π.mark i
  near : ∀ i, a.near 1 (Q.src i) (Q.dst i)
  quotas : ∀ i, ofBody (f i).tile.toBody (f i).color (number hp) = W.quotas s.scene.level i
  keys : ∀ i, (f i).tile.footprint = ((Key.share s Q).seen i).image W.key
  sheet : ∀ p i, ofTile (f i).tile (f i).color (number hp) (f i).ext (shapeStamp s p i) =
    W.sheet rules p i

namespace Aligned
variable {π hp W rules f} (A : Aligned π hp W rules f)
  (hz : ∀ j, cost s.scene.cell s.scene.level j < 2 ^ z)
  (p : Profile s.scene.cell s.scene.level) (sel : B m × B b → Ballot M q D k z)

abbrev ballots (_ : Aligned π hp W rules f) (hz : ∀ j, cost s.scene.cell s.scene.level j < 2 ^ z)
    (p : Profile s.scene.cell s.scene.level) : B m × B b → Ballot M q D k z :=
  fun v i => (W.select a.coord _ hz).write p (v, i)

include A

theorem connected {e : E} {v w : V} (hv : uses (Key.share s Q) v e) (hw : uses (Key.share s Q) w e) :
    a.near 1 v w := by
  rcases hv with rfl|rfl <;> rcases hw with rfl|rfl
  · exact .refl ..
  · exact A.near _
  · exact (A.near _).symm
  · exact .refl ..

theorem observes (v : V) :
    W.Observes v (fun j k => (j, k) ∈ (lens a f sel (a.coord v)).keys) := by
  apply W.observes
  intro i hi w hw e
  rw [Lens.keys_at, A.mark, close_by π f sel A.color A.radius (A.connected hi hw)]
  simp only [Option.elim_some, A.keys]

theorem plan (v : V) : (lens a f (A.ballots hz p) (a.coord v)).plan hp (f v) = shapeStamp s p v := by
  rw [Lens.plan, A.quotas]
  apply stamp_eq W a.coord p hz
  intro w hw i j
  have hn : a.near 1 v w := by
    rcases hw with rfl|⟨e, he, rfl⟩
    · exact .refl ..
    · exact A.connected he (.inl rfl)
  rw [Lens.read, A.mark, close_by π f _ A.color A.radius hn]

theorem page (v : V) :
    (lens a f (A.ballots hz p) (a.coord v)).page hp =
      some (W.sheet rules p v, (lens a f (A.ballots hz p) (a.coord v)).keys) := by
  rw [Lens.page, center, Atlas.fill_at, Option.map_some, A.plan hz p v, A.sheet]

theorem valid_iff :
    (∀ i, (lens a f sel i).valid hp) ↔
      ((W.select a.coord _ hz).read (fun i => sel i.1 i.2)).isSome := by
  let qs i := (lens a f sel i).ask hp
  have ha (v) : qs (a.coord v) = some (W.quotas s.scene.level v) := by
    simp [qs, Lens.ask, center, Atlas.fill_at, A.quotas]
  have hv (i) (h : i ∉ Set.range a.coord) : qs i = none := by
    simp [qs, Lens.ask, center, a.fill_away _ h]
  rw [W.select_some]
  change (∀ i j, _ = quota (qs i) j) ↔ _
  simp only [W.target_eq s.scene.level a.coord qs ha hv, center, Pick.accepts, Prod.forall]

theorem score [Field F] :
    ∏ i, (lens a f sel i).score hp =
      ((W.select a.coord _ hz).read (fun i => sel i.1 i.2)).elim 0 Layout.Profile.sign := by
  cases he : (W.select a.coord _ hz).read (fun i => sel i.1 i.2) with
  | none =>
    have hf : ¬ ∀ i, (lens a f sel i).valid hp := by rw [A.valid_iff hz sel, he]; simp
    obtain ⟨i, hi⟩ := not_forall.mp hf
    exact prod_eq_zero (mem_univ i) (if_neg hi)
  | some p =>
    have hw := ((W.select a.coord _ hz).valid _ _).mp he
    have ht : sel = A.ballots hz p := funext fun i => funext fun j => congrFun hw (i, j)
    have hv : ∀ i, (lens a f sel i).valid hp := (A.valid_iff hz sel).mpr (by simp [he])
    subst sel
    simp only [Option.elim_some, Lens.score, hv, ite_true, center]
    rw [← sign_stamp p, ← prod_subset (subset_univ (univ.map a.coord)), prod_map]
    · simp [Atlas.fill_at, A.plan]
    · intro i _ hi
      have ha : i ∉ Set.range a.coord := by simpa [Set.mem_range] using hi
      simp [a.fill_away _ ha]

end Aligned
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-!
# Recovering relay addresses from a two-step view

The origin has index zero. Every other neighboring host occurs
once after deduplication. This determines both orientations of a link.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical Coloring Assembly Surface.Local
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Sharing Node)

variable {V E : Type} {m d h R q : ℕ} {a : Atlas V E m d h} (π : Palette a R q)

theorem turn_hop (hR : 2 ≤ R) {v w u : V} (hv : a.near 1 v w) (hu : a.near 1 w u) :
    (colors π v).turn (π.mark w) (π.mark u) = Children.hop a.graph (a.coord w).1 (a.coord u).1 := by
  rw [turn_eq π hR hv]
  by_cases e : (a.coord w).1 = (a.coord u).1
  · have := a.coord.injective (Prod.ext e hu.1)
    subst u
    simp [search, colors, scan, Atlas.fill_at]
  · exact Neighborhood.unique (congrArg Prod.fst (located π hR hu)) (Children.expand_hop hu.2) (Ne.symm e)

variable {D k n M b : ℕ}

def wiring (hD : D = 2 ^ n) (hd : 4 ≤ D) (hc : M ≤ D ^ k) (hb : 2 ^ ((d + 1) * 1) ≤ D ^ k + 1)
    (slot : Children.Part M D k n ↪ B b) (o : Sight d (Option (Fin q))) :
    Guide (Spot (Fin q) (Number D k) M) (Sharing.radius k * n) (Children.degree d b) where
  branch x y j :=
    let code := Sharing.Geo.steeringCode hD hd hc ((o.turn x.1 y.1).castLE hb, y.2)
    if Sharing.frozenSlot x.2 then code else fun i => if i.val < j.val then code i else false
  next x y := (Match.rowIndex _ b).symm (o.turn (root x).1 (root y).1, slot (lift Prod.snd y))

variable {F T X K Z : Type} [Field F] [Fintype V] [Fintype E] [Fintype K]
  {r t : ℕ} {C : V → Surface.Cell F (M * r) (M * t) T E X} {x y : Wire} {Y : Layout.Alphabet K}
  {S : Sharing C x y Y} {T₀ R₀ g : ℕ} {W : ℝ} {P : Rounds.Input F x y h D T₀ R₀ g W}
  (G : S.Geo P k) (L : Marking S (Fin q) (Number D k) Z) (old : P.V ↪ B m)
  (hb : 2 ^ ((d + 1) * 1) ≤ D ^ k + 1)

structure CircuitMap : Prop where
  coord : ∀ i, (a.coord i).1 = old (G.site i).1
  slot : ∀ i, L.spot i = (π.mark (S.home i), G.slot i)
  rank : ∀ v w, G.steer.rank v w = (Children.hop a.graph (old v) (old w)).castLE hb
  near : ∀ e, a.near 1 (S.src e) (S.dst e)
  radius : 2 ≤ R

namespace CircuitMap
variable {π G L old hb} (A : CircuitMap π G L old hb)
  (hD : D = 2 ^ n) (hd : 4 ≤ D) (slot : Children.Part M D k n ↪ B b)
  {e : E → ℕ} (p : Layout.Profile C e) (j u : ℕ)

local notation "H" => G.layout hD hd p j
local notation "net" => S.backdrop.emitted p j
local notation "guide" => wiring hD hd G.chunks hb slot
local notation "idx" => Children.idx old slot a.graph

include A

theorem contact (i : (net).E) : a.near 1 (S.home ((net).src i)) (S.home ((net).dst i)) := by
  rcases i with ⟨i, z|z|z⟩|⟨i, z⟩|⟨i, z⟩|⟨i, z⟩
  · exact .refl ..
  · exact A.near _
  · exact .refl ..
  · exact A.near _
  · exact .refl ..
  · exact .refl ..

theorem linked {i : (net).E} {v w : S.Position} (hv : touches net v i) (hw : touches net w i) :
    a.near 1 (S.home v) (S.home w) := by
  rcases hv with rfl|rfl <;> rcases hw with rfl|rfl
  · exact .refl ..
  · exact A.contact p j i
  · exact (A.contact p j i).symm
  · exact .refl ..

theorem follows {v : S.Position} (i : (net).E) (hi : touches net v i) :
    Follows H L.spot (guide (colors π (S.home v))).branch i := by
  intro s
  have he := turn_hop π A.radius (A.linked p j hi (touches_side net s i))
    (A.linked p j (touches_side net s i) (touches_side net (!s) i))
  rw [A.slot, A.slot]
  funext l
  simp only [wiring, he, A.coord]
  unfold Layout.Trie.address
  simp only [Sharing.Geo.place, A.rank]
  rfl

theorem go (v w : Node S.Position (Sharing.radius k * n))
    (hnear : a.near 1 (S.home (root v)) (S.home (root w))) :
    (guide (colors π (S.home (root v)))).next (lift L.spot v) (lift L.spot w) = pointer H idx v w := by
  have he := turn_hop π A.radius (.refl a 1 _) hnear
  have hs (z : Node S.Position (Sharing.radius k * n)) :
      lift Prod.snd (lift L.spot z) = lift Prod.snd ((H).place z).1 := by
    cases z with
    | inl i => exact congrArg (fun z => Sum.inl z.2) (A.slot i)
    | inr i => exact congrArg (fun z => Sum.inr (z.2, i.2)) (A.slot i.1)
  have ht (z : Node S.Position (Sharing.radius k * n)) :
      (root ((H).place z).1).1 = (G.site (S.home (root z))).1 := by cases z <;> rfl
  simp only [wiring, root_lift, A.slot, he, A.coord, hs, pointer, Children.idx, ht]

theorem emit (rules : Order.Rules S) (v : Node S.Position (Sharing.radius k * n))
    (req : Request F (Fin q) (Number D k) Z M r t (Sharing.radius k * n) (Children.degree d b))
    (hs : req.sheet = L.sheet rules p (S.home (root v)))
    (ho : L.Observes (S.home (root v)) req.known) (hv : req.seat = lift L.spot v)
    (hg : req.guide = guide (colors π (S.home (root v)))) :
    req.emit j u = some ((L.names p j u H idx).star ((H).routed (rules.script p j) u) v) := by
  rw [Request.emit, hv, hg, hs, root_lift, L.inventory_eq rules p j _ _ ho]
  apply congrArg some
  symm
  apply printed H u L.lane (L.unique p j) (pointer H idx) (rules.script p j) L.spot v (L.same p j _)
    _ (fun i hi => A.follows hD hd slot p j i hi)
  intro s i hi
  apply A.go hD hd slot p j
  exact A.linked p j (hi ▸ end_root H u s i) (end_root H u (!s) i)

end CircuitMap
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Sphere.Waves.Scenario -/

/-!
# One selector per occurrence

Active cells select a local branch by its ordinal. The unused
positions have one valid word, zero, so they do not multiply the
contraction in small characteristic.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript.Selector
open Finset
open scoped Classical
variable {V J : Type} {L : ℕ} [NeZero L] (addr : J ↪ V)
  (S : J → Type) [∀ j, Fintype (S j)] (fits : ∀ j, Fintype.card (S j) ≤ L)

def scatter (x : ∀ j, S j) : V → Fin L :=
  Function.extend addr (fun j => Fin.castLE (fits j) (Fintype.equivFin _ (x j))) (fun _ => 0)

theorem scatter_at (x : ∀ j, S j) (j : J) :
    (scatter addr S fits x (addr j)).val = (Fintype.equivFin (S j) (x j)).val := by
  rw [scatter, addr.injective.extend_apply]
  rfl

theorem scatter_away (x : ∀ j, S j) (v : V) (h : v ∉ Set.range addr) :
    scatter addr S fits x v = 0 := Function.extend_apply' _ _ _ h

def scattered : Selector (∀ j, S j) (V → Fin L) where
  write := scatter addr S fits
  read t := if h : ∃ x, t = scatter addr S fits x then some h.choose else none
  valid t x := by
    split_ifs with h
    · constructor
      · intro he; rw [← Option.some.inj he]; exact h.choose_spec
      · intro he
        congr 1
        funext j
        apply (Fintype.equivFin _).injective
        apply Fin.ext
        rw [← scatter_at addr S fits, ← scatter_at addr S fits, ← h.choose_spec, ← he]
    · exact iff_of_false (by simp) (fun e => h ⟨x, e⟩)

theorem scattered_present (t : V → Fin L) (on : ∀ j, (t (addr j)).val < Fintype.card (S j))
    (off : ∀ v ∉ Set.range addr, t v = 0) : ∃ x, t = scatter addr S fits x := by
  let x j := (Fintype.equivFin (S j)).symm ⟨_, on j⟩
  refine ⟨x, funext fun v => ?_⟩
  by_cases h : v ∈ Set.range addr
  · obtain ⟨j, rfl⟩ := h
    apply Fin.ext
    rw [scatter_at]
    exact (congrArg Fin.val ((Fintype.equivFin (S j)).apply_symm_apply ⟨_, on j⟩)).symm
  · rw [off v h, scatter_away _ _ _ _ _ h]

variable [Fintype V] [Fintype J] {F : Type} [CommMonoidWithZero F]

theorem scattered_weight (t : V → Fin L) (weight : (j : J) → S j → F) (w : V → F)
    (on : ∀ j, w (addr j) = if h : (t (addr j)).val < Fintype.card (S j)
        then weight j ((Fintype.equivFin _).symm ⟨_, h⟩) else 0)
    (off : ∀ v ∉ Set.range addr, w v = if t v = 0 then 1 else 0) :
    (∏ v, w v) = ((scattered addr S fits).read t).elim 0 (fun x => ∏ j, weight j (x j)) := by
  cases h : (scattered addr S fits).read t with
  | none =>
    by_contra! hn
    have live (v : V) : w v ≠ 0 := fun e => hn (prod_eq_zero (mem_univ v) e)
    obtain ⟨x, hx⟩ := scattered_present addr S fits t
      (fun j => by by_contra! hn; exact live (addr j) (by rw [on, dif_neg (not_lt.mpr hn)]))
      (fun v hv => by by_contra! hn; exact live v (by rw [off v hv, if_neg hn]))
    rw [((scattered addr S fits).valid t x).mpr hx] at h
    contradiction
  | some x =>
    have he : t = scatter addr S fits x := ((scattered addr S fits).valid _ _).mp h
    let active := univ.image addr
    have hw : (∏ v ∈ active, w v) = ∏ v, w v := prod_subset (subset_univ _) (by
      intro v _ hv
      have hi : v ∉ Set.range addr := by simpa [active] using hv
      rw [off v hi, he, scatter_away _ _ _ _ _ hi, if_pos rfl])
    rw [← hw, show active = univ.image addr from rfl, prod_image addr.injective.injOn]
    apply prod_congr rfl
    intro j _
    simp only [on, he, scatter_at, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

end OAI.LinearAlgebra.MatrixExponent.Transcript.Selector
end

/-!
# A local weighted lookup at the initiator

The lookup receives records indexed by a fixed neighborhood walk.
The origin is always entry zero. Repeated addresses are erased before
reconstructing the intrinsic panel.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open Coloring
open scoped Classical

variable {F V E T X J L N : Type} [Field F] [Fintype F]
  {r t m d h U R Q M g H D : ℕ} (p l : ℕ) [ExpChar F p]
  (hF : M * (2 * D + 1) < Fintype.card F) (j : Fin (R * M))

local notation "Meta" => Metadata F r t R Q U M N
local notation "Msg" => Reply F r t R (Stamp Q (R * M) U) N

def selected (u : Meta) := u.map Prod.fst = some (finProdFinEquiv.symm j).1

def send (g H : ℕ) (s : B ((d + 1) * U) → Meta) (i : ℕ) : Option Msg :=
  match s 0 with
  | none => none
  | some (v, k, pos, _) =>
    if v = (finProdFinEquiv.symm j).1 then
      (visible s).get p l g H M D hF v (pos (finProdFinEquiv.symm j).2)
        (fun i : Fin (U + 1) => created (fun _ : Unit => k) j () i.val) i
    else none

theorem send_off (s : B ((d + 1) * U) → Meta) (i : ℕ) (e : ¬selected j (s 0)) :
    send p l hF j g H s i = none := by
  unfold send selected at *
  cases e' : s 0 with
  | none => rfl
  | some y =>
    obtain ⟨v, k, pos, w⟩ := y
    simp only [e', Option.map_some, Option.some.injEq] at e
    simp only [if_neg e]

def charge (g H : ℕ) (s : B ((d + 1) * U) → Meta) (i : ℕ) : F :=
  if selected j (s 0) then (send p l hF j g H s i).elim 0 Reply.weight
    else if i = 0 then 1 else 0

namespace Frame
variable [Fintype V] [Fintype E] {a : Atlas V E m d h}
  {π : Palette a (2 * U + 2) R} {ref : Reference J L N V E T X} {pos : V → Fin M → F}
  {origin : Stage F r t T V E X} (c : Palette a (horizon U (R * M) 0) Q)
  (x : Frame (π.plan pos) ref origin (p ^ l) g H Q j.val) (size : V → ℕ)

local notation "C" => commands c p l hF j x
local notation "I" => Fin (Plan.count (π.plan pos) j)
local notation "root" => Plan.root (π.plan pos) j
local notation "A" => π.records c pos x.record (info size x)

omit [Fintype F] [Fintype E] [ExpChar F p] in
theorem selected_iff (v : B m × B h) :
    selected j (A v) ↔ v ∈ Set.range ((root).trans a.coord) := by
  by_cases h : v ∈ Set.range a.coord
  · obtain ⟨w, rfl⟩ := h
    simp only [selected, Palette.records_at, Option.map_some, Option.some.injEq]
    rw [← π.mem_roots]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, congrArg a.coord hi⟩, fun ⟨i, hi⟩ => ⟨i, a.coord.injective hi⟩⟩
  · rw [Palette.records_away _ _ _ _ _ h]
    exact iff_of_false (by simp [selected]) (fun ⟨i, e⟩ => h ⟨_, e⟩)

theorem send_at (i : I) (z : ℕ) :
    send p l hF j g H (A ∘ a.around U (a.coord (root i))) z =
      if h : z < Fintype.card (C i).action.I then
        some ((panel c p l j x i).reply (C i).action ((Fintype.equivFin _).symm ⟨z, h⟩)
          (π.tiles x.record (info size x) (root i))) else none := by
  let v := root i
  have eq : π.mark v = (finProdFinEquiv.symm j).1 := (π.mem_roots _ _).mp ⟨i, rfl⟩
  unfold send
  simp only [Function.comp_apply, Atlas.around_zero, Palette.records_at, Palette.window]
  rw [if_pos eq]
  let y := panel c p l j x i
  have he := (π.tiles x.record (info size x) v).get_spec p l g H M D hF y
    (π.panel_complete _ (x.match'.incident x.layout) _ _ _)
    (π.bodies _ _ _ (x.match'.incident x.layout) _ _) z
  exact he

end Frame
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-! # Charging and broadcasting regional scripts on the fixed host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Frame
open Coloring Transcript
open scoped Classical

variable {F V E T X J L N : Type} [Field F] [Fintype F] [Fintype V] [Fintype E]
  {r t m d h U R Q M g H D k : ℕ} {a : Atlas V E m d h}
  {π : Palette a (2 * U + 2) R} {ref : Reference J L N V E T X} {pos : V → Fin M → F}
  {origin : Stage F r t T V E X} (c : Palette a (horizon U (R * M) 0) Q)
  (p l : ℕ) [ExpChar F p] (hF : M * (2 * D + 1) < Fintype.card F) (j : Fin (R * M))
  (x : Frame (π.plan pos) ref origin (p ^ l) g H Q j.val) (size : V → ℕ)

local notation "C" => commands c p l hF j x
local notation "I" => Fin (Plan.count (π.plan pos) j)
local notation "root" => Plan.root (π.plan pos) j
local notation "A" => π.records c pos x.record (info size x)

def budget (F : Type) (P g H M D U : ℕ) : ℕ := breadth P g H M D (Nat.card F + 1) ^ ((U + 1) * (M + 1))

variable (bk : budget F (p ^ l) g H M D U ≤ 2 ^ k)

include bk in
theorem fits (i : I) : Fintype.card (C i).action.I ≤ 2 ^ k :=
  (π.wave_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans bk

def code : Selector (Wave.Index C) (B m × B h → B k) :=
  Selector.scattered ((root).trans a.coord) _ (fits c p l hF j x bk)

local notation "S" => code c p l hF j x bk

def issue (tape : B m × B h → B k) (v : B m × B h) :=
  send p l hF j g H (A ∘ a.around U v) (tape v).val

theorem charge_prod (tape : B m × B h → B k) :
    (∏ v, charge p l hF j g H (A ∘ a.around U v) (tape v).val) =
      ((S).read tape).elim 0 (fun i => ∏ v, (C v).action.weight (i v)) := by
  apply Selector.scattered_weight
  · intro i
    have h := (selected_iff p l j c x size _).mpr (Set.mem_range_self i)
    change selected j (A (a.coord (root i))) at h
    change charge p l hF j g H (A ∘ a.around U (a.coord (root i))) _ = _
    simp only [charge, Function.comp_apply, Atlas.around_zero, h, ↓reduceIte, send_at]
    split_ifs <;> rfl
  · intro v hv
    have h := mt (selected_iff p l j c x size v).mp hv
    simp only [charge, Function.comp_apply, Atlas.around_zero, if_neg h, Fin.val_eq_zero_iff]

theorem issue_at (i : I) (z : Wave.Index C) :
    issue c p l hF j x size ((S).write z) (a.coord (root i)) =
      some (reply c p l hF j x z size i) := by
  have eq := Selector.scatter_at ((root).trans a.coord) _ (fits c p l hF j x bk) z i
  change (((S).write z) (a.coord (root i))).val = _ at eq
  unfold issue
  rw [send_at, eq]
  simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply, reply]

omit [Fintype E] in
theorem issue_away (tape : B m × B h → B k) {v : B m × B h} (hv : v ∉ Set.range ((root).trans a.coord)) :
    issue c p l hF j x size tape v = none := by
  apply send_off
  rw [Function.comp_apply, Atlas.around_zero, selected_iff]
  exact hv

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Frame
end

/-! # Short selectors in finite extensions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
open Sphere.Surface

/-- The common selector budget includes the field elements used by a
movement step. Their contribution grows logarithmically with the field. -/
def selectorBits (A D M T Q : ℕ) :=
  (A * (1 + Nat.clog 2 (T + 1)) + Nat.clog 2 (Q + 1) * 2) * ((D ^ 5 + 1) * (M + 1))

theorem selector_bound (g ℓ D P b : ℕ) :
    ∃ A : ℕ, ∀ {T d : ℕ}, Scales g ℓ D T P b d → ∀ F : Type,
      let M := room ℓ D g
      let H := energy ℓ D (d * b)
      let N := depth ℓ D g P (d * b)
      let k := selectorBits A D M T (Nat.card F)
      M * (2 * N + 1) < A * (1 + T) ^ A ∧
      initialChoices ℓ D b d ≤ 2 ^ k ∧ Local.Frame.budget F P (2 * g) H M N (D ^ 5) ≤ 2 ^ k ∧
      finalChoices g ℓ D P b d ≤ 2 ^ k := by
  obtain ⟨A, hA⟩ := choice_bound g ℓ D P b
  refine ⟨A, ?_⟩
  intro T d sc F M H N k
  obtain ⟨hr, hv⟩ := hA sc
  let a := initialChoices ℓ D b d
  let x := moveChoices g ℓ D P b d
  let c := finalChoices g ℓ D P b d
  let L := (D ^ 5 + 1) * (M + 1)
  let t := 1 + Nat.clog 2 (T + 1)
  let q := Nat.clog 2 (Nat.card F + 1)
  change a * x * c ≤ 2 ^ (A * t) at hv
  have ha : 0 < a := by unfold a initialChoices; positivity
  have hc : 0 < c := by unfold c finalChoices; positivity
  have hx : 0 < x := by unfold x moveChoices branches breadth window; positivity
  have hb : branches P (2 * g) H M N ≤ x := Nat.le_self_pow (by positivity) _
  have h₀ : A * t ≤ k := (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (show 0 < L by unfold L; positivity))
  have hall : a * x * c ≤ 2 ^ k := hv.trans (Nat.pow_le_pow_right (by decide) h₀)
  refine ⟨hr, (Nat.le_mul_of_pos_right a hx).trans ((Nat.le_mul_of_pos_right _ hc).trans hall),
    ?_, (Nat.le_mul_of_pos_left c (Nat.mul_pos ha hx)).trans hall⟩
  have hcore : (M + 1) * window P (2 * g) H N ^ 2 * (N + 1) ≤ 2 ^ (A * t) :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (M * (2 * N) + 1) ^ 2)).trans
      (hb.trans ((Nat.le_mul_of_pos_left x ha).trans ((Nat.le_mul_of_pos_right _ hc).trans hv)))
  change ((M + 1) * window P (2 * g) H N ^ 2 * (N + 1) * (Nat.card F + 1) ^ 2) ^ L ≤ 2 ^ ((A * t + q * 2) * L)
  conv_rhs => rw [pow_mul (2 : ℕ) (A * t + q * 2), pow_add (2 : ℕ) (A * t), pow_mul (2 : ℕ) q]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul hcore (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)) _

end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
end

/-!
# Routing the reply by a second neighborhood lookup

Repeated addresses at the origin carry identical replies. At an
occupied site, all replies come from the same initiator.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Coloring
open scoped Classical
variable {F V E T X J L N : Type} [Field F] [Fintype F]
  {r t m d h U R Q M g H D b : ℕ} (p l : ℕ) [ExpChar F p]
  (hF : M * (2 * D + 1) < Fintype.card F) (j : Fin (R * M))

local notation "Meta" => Metadata F r t R Q U M N

private def chooseReply {α β : Type} (f : α → Option β) :=
  if h : ∃ i v, f i = some v then some h.choose_spec.choose else none

private theorem choose_some {α β : Type} (f : α → Option β) (v : β)
    (h : ∃ i, f i = some v) (hu : ∀ i w, f i = some w → w = v) :
    chooseReply f = some v := by
  have e : ∃ i v, f i = some v := ⟨h.choose, v, h.choose_spec⟩
  rw [chooseReply, dif_pos e, hu _ _ e.choose_spec.choose_spec]

private theorem choose_none {α β : Type} (f : α → Option β) (h : ∀ i, f i = none) :
    chooseReply f = none := by simp [chooseReply, h]

def route (g H : ℕ) (data : B ((d + 1) * (U + 1)) → B ((d + 1) * U) → Meta)
    (index : B ((d + 1) * (U + 1)) → ℕ) : Meta :=
  let msg := chooseReply (fun i => send p l hF j g H (data i) (index i))
  (data 0 0).map fun u => (u.1, u.2.1, u.2.2.1, msg.elim u.2.2.2 (fun m => m.apply u.1 u.2.2.2))

namespace Frame
variable [Fintype V] [Fintype E] {a : Atlas V E m d h}
  {π : Palette a (2 * U + 2) R} {ref : Reference J L N V E T X} {pos : V → Fin M → F}
  {origin : Stage F r t T V E X} (c : Palette a (horizon U (R * M) 0) Q)
  (x : Frame (π.plan pos) ref origin (p ^ l) g H Q j.val) (size : V → ℕ)
  (bk : budget F (p ^ l) g H M D U ≤ 2 ^ b)
  (sel : Wave.Index (commands c p l hF j x))

local notation "C" => commands c p l hF j x
local notation "I" => Fin (Plan.count (π.plan pos) j)
local notation "root" => Plan.root (π.plan pos) j
local notation "A" => π.records c pos x.record (info size x)
local notation "S" => code c p l hF j x bk
local notation "A'" => π.records c pos (Wave.update C x.record sel) (Wave.carryInfo C sel (info size x))

theorem routed (v : B m × B h) :
    route p l hF j g H (fun i => A ∘ a.around U (a.around (U + 1) v i))
      (fun i => ((S).write sel (a.around (U + 1) v i)).val) = A' v := by
  let recv i := issue c p l hF j x size ((S).write sel) (a.around (U + 1) v i)
  unfold route
  simp only [Function.comp_apply, Atlas.around_zero]
  change (A v).map (fun u => (u.1, u.2.1, u.2.2.1,
    (chooseReply recv).elim u.2.2.2 (fun m => m.apply u.1 u.2.2.2))) = _
  by_cases e : v ∈ Set.range a.coord
  swap
  · rw [Palette.records_away _ _ _ _ _ e, Palette.records_away _ _ _ _ _ e]
    rfl
  obtain ⟨w, rfl⟩ := e
  rw [Palette.records_at, Palette.records_at]
  have cand (i u) (hu : recv i = some u) :
      ∃ k : I, a.near (U + 1) (root k) w ∧ u = reply c p l hF j x sel size k := by
    let v := a.around (U + 1) (a.coord w) i
    have hc : v ∈ Set.range ((root).trans a.coord) := by
      by_contra hn
      have h := issue_away c p l hF j x size ((S).write sel) hn
      exact Option.some_ne_none u (hu.symm.trans h)
    obtain ⟨k, hk⟩ := hc
    change a.coord (root k) = v at hk
    refine ⟨k, ((a.around_iff _ _ _).mp ⟨i, hk.symm⟩).symm, ?_⟩
    change issue c p l hF j x size ((S).write sel) v = some u at hu
    rw [← hk, issue_at] at hu
    exact Option.some.inj hu.symm
  by_cases h : ∃ k : I, a.near (U + 1) (root k) w
  · obtain ⟨k, hk⟩ := h
    have hm : chooseReply recv = some (reply c p l hF j x sel size k) := by
      apply choose_some
      · obtain ⟨i, hi⟩ := (a.around_iff _ _ _).mpr hk.symm
        exact ⟨i, by unfold recv; rw [hi, issue_at]⟩
      · intro i u hu
        obtain ⟨k', hk', rfl⟩ := cand i u hu
        rw [sole j hk' hk]
    rw [hm, receive c p l hF j x sel size w k hk]
    rfl
  · push Not at h
    have hm : chooseReply recv = none := choose_none _ (by
      intro i
      cases e : recv i with
      | none => rfl
      | some u =>
        obtain ⟨k, hk, _⟩ := cand i u e
        exact (h k hk).elim)
    rw [hm, untouched c p l hF j x sel size w h]
    rfl

end Frame
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-!
# Common format of an entire wave schedule

The fields of a world may vary with the preceding expansion choices.
Only short metadata records are materialized. Exterior bits pass
through unchanged, in a separate format.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Assembly Coloring
open scoped Classical

/-- Common numerical parameters across the family of input states. -/
structure Design where
  r : ℕ
  t : ℕ
  m : ℕ
  d : ℕ
  h : ℕ
  U : ℕ
  R : ℕ
  Q : ℕ
  M : ℕ
  g : ℕ
  H : ℕ
  D : ℕ
  p : ℕ
  l : ℕ

namespace Design
variable (a : Design)

abbrev row (F N : Type) := Metadata F a.r a.t a.R a.Q a.U a.M N
abbrev waves := a.R * a.M
abbrev chart := a.p ^ a.l
abbrev port (j : ℕ) := Fmt.rows a.m a.d a.h (.addr j)
abbrev Menu (F N A : Type) (j : ℕ) := B j → A × a.row F N

end Design

/-- A scenario supplies the interpretation of the records and a linear
closure, which may sum over the private selectors of all its cells. -/
structure Scenario (F N A : Type) [Field F] (a : Design) (x y : Wire) where
  V : Type
  E : Type
  T : Type
  X : Type
  J : Type
  L : Type
  [fv : Fintype V]
  [fe : Fintype E]
  atlas : Atlas V E a.m a.d a.h
  π : Palette atlas (2 * a.U + 2) a.R
  c : Palette atlas (horizon a.U a.waves 0) a.Q
  ref : Reference J L N V E T X
  origin : Stage F a.r a.t T V E X
  pos : V → Fin a.M → F
  size : V → ℕ
  header : B a.m × B a.h → A
  controls : ∃ keys ext, origin.Controls keys ext
  room : ∀ z, origin.Reach a.chart a.g a.H a.U z → z.Room a.M a.D
  close : Val x → Val y → (X → F) →ₗ[F] F

attribute [instance] Scenario.fv Scenario.fe

namespace Scenario

variable {F N A : Type} [Field F] {a : Design} {x y : Wire} (w : Scenario F N A a x y)
  {j : ℕ}

abbrev At (i : ℕ) := Frame (w.π.plan w.pos) w.ref w.origin a.chart a.g a.H a.Q i

def stored {i : ℕ} (s : w.At i) (v : B a.m × B a.h) : A × a.row F N :=
  (w.header v, w.π.records w.c w.pos s.record (s.info w.size) v)

structure Code (i : ℕ) (menu : a.Menu F N A j) where
  frame : w.At i
  tape : (a.port j).obj
  host : ∀ v, (tape v).1 = w.atlas.graph v
  read : ∀ v, menu ((tape v.1).2 v.2) = w.stored frame v

def eval {i : ℕ} (s : w.At i) (z : Val x) (u : Val y) : F :=
  w.close z u (s.stage.value a.chart)

end Scenario

universe v
variable {F N A : Type} [Field F] {x y : Wire} {a : Design} {I : Type v} {j : ℕ}

def snapshot (w : I → Scenario F N A a x y) (Z : Format) (payload : I → Val x → Val y → Z.obj)
    (i : ℕ) (menu : a.Menu F N A j) : Snapshot.{v} F x y where
  state := Σ s, (w s).Code i menu
  eval s := (w s.1).eval s.2.frame
  port := (a.port j).pair Z
  encode s p q := (s.2.tape, payload s.1 p q)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end


