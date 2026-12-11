-- Prove2me | Definitions.hex_1d.hex_f3.Def_SQChunk067e
-- name    : SQChunk067e
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:03:09.797039+00:00
-- url     : https://prove2.me/theorems/1df3f801-daea-5751-b6bf-f7874fa5c40a
-- title:
--   SQChunk067e
-- statement:
--   SQChunk067e is a chunk in the squareexp development, the routed 067 successor importing only the published Def_SQChunk066g module together with three Mathlib modules. It develops the sparse encoding of deterministic successor sequences, the associated Stage and reachability bounds, and the control estimates for the Sphere Surface Stage.

import Definitions.hex_66.hex_07.Def_SQChunk066g
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Sphere.Control.Reorder -/

/-!
# Recording a sequence with few interruptions

It suffices to name the first entry and the position and value just
after each interruption of the deterministic successor rule.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Control
open Finset
open scoped Classical
variable {α : Type} {n k : ℕ} (next : α → α)

def Sparse (f : Fin n → α) (k : ℕ) : Prop :=
  ∃ s : Finset (Fin n), s.card ≤ k ∧
    ∀ i j : Fin n, i.val + 1 = j.val → i ∉ s → f j = next (f i)

private abbrev Log (α : Type) (n k : ℕ) := Fin (k + 1) → Option (Fin n × α)

private def Encodes (a : Log α n k) (f : Fin n → α) : Prop :=
  (∀ s i v, a s = some (i, v) → f i = v) ∧
    ∀ i : Fin n, (∃ s v, a s = some (i, v)) ∨
      ∃ j : Fin n, j.val + 1 = i.val ∧ f i = next (f j)

private theorem Encodes.unique {a : Log α n k} {f g : Fin n → α}
    (h : Encodes next a f) (e : Encodes next a g) : f = g := by
  funext i
  induction hn : i.val using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases named : ∃ s v, a s = some (i, v)
    · obtain ⟨s, v, hv⟩ := named
      exact (h.1 s i v hv).trans (e.1 s i v hv).symm
    obtain ⟨j, hj, hu⟩ := (h.2 i).resolve_left named
    obtain ⟨l, hl, hv⟩ := (e.2 i).resolve_left named
    rw [hu, hv, show l = j from Fin.ext (by omega), ih j.val (by omega) j rfl]

private theorem Sparse.encodes {f : Fin n → α} (h : Sparse next f k) :
    ∃ a : Log α n k, Encodes next a f := by
  obtain ⟨s, hk, h⟩ := h
  let e := s.equivFin
  let pos (i : Fin n) := if hi : i.val + 1 < n then (⟨i.val + 1, hi⟩ : Fin n) else i
  let first := if hn : 0 < n then some (⟨0, hn⟩ : Fin n) else none
  let rest (i : Fin k) :=
    if hi : i.val < s.card then some (pos (e.symm ⟨i.val, hi⟩).val) else none
  let p : Fin (k + 1) → Option (Fin n) := Fin.cons first rest
  refine ⟨fun i => (p i).map (fun j => (j, f j)), ?_, ?_⟩
  · intro a i v ha
    obtain ⟨j, _, h⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  intro i
  have named (j) (hj : p j = some i) :
      ∃ s v, (p s).map (fun j => (j, f j)) = some (i, v) := ⟨j, f i, by simp [hj]⟩
  by_cases hi : i.val = 0
  · apply Or.inl (named 0 ?_)
    simp only [p, Fin.cons_zero, first, dif_pos (by omega : 0 < n)]
    exact congrArg some (Fin.ext hi.symm)
  let j : Fin n := ⟨i.val - 1, by omega⟩
  have hj : j.val + 1 = i.val := by dsimp [j]; omega
  by_cases hs : j ∈ s
  · let q := e ⟨j, hs⟩
    refine .inl (named (Fin.castLE hk q).succ ?_)
    have he : pos j = i := by simp [pos, hj]
    simp [p, rest, q, he]
  · exact .inr ⟨j, hj, h j i hj hs⟩

theorem card_sparse [Fintype α] (n k : ℕ) :
    Fintype.card {f : Fin n → α // Sparse next f k} ≤ (n * Fintype.card α + 1) ^ (k + 1) := by
  choose g hg using fun f : {f : Fin n → α // Sparse next f k} => Sparse.encodes next f.property
  have hh : Function.Injective g := by
    intro i j h
    exact Subtype.ext (Encodes.unique next (h ▸ hg i) (hg j))
  simpa [Log] using Fintype.card_le_of_injective g hh

end OAI.LinearAlgebra.MatrixExponent.Sphere.Control
end

/-!
# A uniform local script

The index set and coefficient of each branch are chosen from a region
record. They must work in every larger graph realizing that record.
The domain of hidden-state indices can differ among those graphs.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset
open scoped Classical
variable {F T V E X J L K N : Type} {r t P g H U M D : ℕ}

def pending (s : Stage F r t T V E X) : Set (V × F) :=
  {q | ∃ u ∈ (s.scene.cell q.1).stations, u.pos = q.2 ∧ ∃ n, u.label.role = .active n}

def Calm (s : Stage F r t T V E X) : Prop :=
  ∀ v u, u ∈ (s.scene.cell v).stations → u.label.role.clock = 0

/-- Every seam traversable within the crossing allowance has its
other endpoint in the region. -/
def Covers (ports : J → List (L × F)) (v : J) : ℕ → Prop
  | 0 => True
  | n + 1 => ∀ p ∈ ports v, ∃ w y, w ≠ v ∧ (p.1, y) ∈ ports w ∧ Covers ports w n

structure Script (F : Type) (r t : ℕ) (J L K N : Type) where
  I : Type
  [finite : Fintype I]
  weight : I → F
  result : I → Record F r t J L K N
  fresh : I → List (K × ℕ)

attribute [instance] Script.finite

def Script.Ordered (h : Script F r t J L K N) (ν : ℕ → K) (n U : ℕ) :=
  ∀ i, n + (h.fresh i).length ≤ U ∧ ∀ j : Fin (h.fresh i).length, ((h.fresh i).get j).1 = ν (n + j.val)

variable [Field F]

structure Update (P g H U : ℕ) (R : Reference J L N V E T X) (β β' : V ⊕ ℕ → K)
    (s q : Stage F r t T V E X) (a : Record F r t J L K N) (fresh : List (K × ℕ)) : Prop where
  reach : s.Reach P g H U q
  valid : q.Valid U
  match' : Matches R β' q a
  outside : Outside (Set.range R.vertex) (Set.range R.edge) R.key s q β β' fresh

def Script.Executes [Fintype V] [Fintype E] (script : Script F r t J L K N) (P g H U : ℕ)
    (R : Reference J L N V E T X) (β : V ⊕ ℕ → K) (s : Stage F r t T V E X)
    (allowed : Set (V × F)) (f : X → F) : Prop :=
  ∃ (q : script.I → Stage F r t T V E X) (γ : script.I → V ⊕ ℕ → K),
    (∀ i, Update P g H U R β (γ i) s (q i) (script.result i) (script.fresh i) ∧
      Calm (q i) ∧ pending (q i) ⊆ allowed) ∧
    ∀ x, f x = ∑ i, script.weight i * (q i).value P x

def Script.Runs (script : Script F r t J L K N) (a : Record F r t J L K N)
    (P g H U M D : ℕ) (v : J) (z : F) : Prop :=
  ∀ {V E T X : Type} [Fintype V] [Fintype E] (R : Reference J L N V E T X)
    (β : V ⊕ ℕ → K) (s : Stage F r t T V E X) (src dst : E → V),
    Matches R β s a → s.Layout src dst g → s.Valid U →
    (∀ y, s.Reach P g H U y → y.Room M D) → Calm s →
    script.Executes P g H U R β s (pending s \ {(R.vertex v, z)}) (s.value P)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-! # Composition of uniform region scripts -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset
open scoped Classical
variable {F T V E X J L K N : Type} [Field F] [Fintype E] [Fintype V]
  {r t P g H U M D : ℕ}
variable {R : Reference J L N V E T X} {β β' : V ⊕ ℕ → K}
  {s q : Stage F r t T V E X} {a : Record F r t J L K N}
  {f : X → F} {A : Set (V × F)} {ν : ℕ → K} {n : ℕ}

omit [Fintype V] [Fintype E] in
theorem Update.refl (h : Matches R β s a) (hv : s.Valid U) : Update P g H U R β β s s a [] :=
  ⟨.refl, hv, h, .refl⟩

namespace Script

def pure (a : Record F r t J L K N) : Script F r t J L K N :=
  ⟨Unit, fun _ => 1, fun _ => a, fun _ => []⟩

theorem ordered_pure (a : Record F r t J L K N) (h : n ≤ U) : (pure a).Ordered ν n U :=
  fun _ => ⟨h, fun i => i.elim0⟩

theorem executes_pure (h : Update P g H U R β β' s q a []) (hc : Calm q) (hp : pending q ⊆ A) :
    (pure a).Executes P g H U R β s A (q.value P) :=
  ⟨fun _ => q, fun _ => β', fun _ => ⟨h, hc, hp⟩, fun x => by change _ = ∑ _ : Unit, (1 : F) * q.value P x; simp⟩

variable {w : Script F r t J L K N}

def times (w : Script F r t J L K N) (k : F) := {w with weight := fun i => k * w.weight i}

theorem Executes.times (h : w.Executes P g H U R β s A f) (k : F) :
    (w.times k).Executes P g H U R β s A (fun x => k * f x) := by
  obtain ⟨q, γ, hg, he⟩ := h
  refine ⟨q, γ, hg, fun x => ?_⟩
  change k * f x = ∑ i, (k * w.weight i) * (q i).value P x
  rw [he, mul_sum]
  simp only [mul_assoc]

def prepend (s : Script F r t J L K N) (v : List (K × ℕ)) :=
  {s with fresh := fun i => v ++ s.fresh i}

omit [Field F] in
theorem Ordered.emit (h : w.Ordered ν (n + 1) U) (m : ℕ) :
    (w.prepend [(ν n, m)]).Ordered ν n U := by
  intro i
  obtain ⟨h, he⟩ := h i
  change n + ((ν n, m) :: w.fresh i).length ≤ U ∧ _
  refine ⟨by simp only [List.length_cons]; omega, ?_⟩
  change ∀ j : Fin ((w.fresh i).length + 1), (( (ν n, m) :: w.fresh i).get j).1 = ν (n + j.val)
  intro j
  refine Fin.cases rfl (fun j => ?_) j
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he j

theorem Executes.before {l} (h : w.Executes P g H U R β' q A f)
    (step : Update P g H U R β β' s q a l) :
    (w.prepend l).Executes P g H U R β s A f := by
  obtain ⟨z, γ, hg, he⟩ := h
  refine ⟨z, γ, fun i => ?_, he⟩
  obtain ⟨hr, hc, hp⟩ := hg i
  exact ⟨⟨step.reach.trans hr.reach, hr.valid, hr.match', step.outside.trans hr.outside⟩, hc, hp⟩

theorem Executes.prior (h : w.Executes P g H U R β' q A f)
    (step : Update P g H U R β β' s q a []) : w.Executes P g H U R β s A f :=
  h.before step

variable {I : Type} [Fintype I] (k : I → F) (u : I → Script F r t J L K N)

def sum : Script F r t J L K N where
  I := Σ i, (u i).I
  weight i := k i.1 * (u i.1).weight i.2
  result i := (u i.1).result i.2
  fresh i := (u i.1).fresh i.2

theorem ordered_sum (h : ∀ i, (u i).Ordered ν n U) : (sum k u).Ordered ν n U :=
  fun i => h i.1 i.2

theorem executes_sum (f : I → X → F) (h : ∀ i, (u i).Executes P g H U R β s A (f i)) :
    (sum k u).Executes P g H U R β s A (fun x => ∑ i, k i * f i x) := by
  unfold Executes at h
  choose q γ hq he using h
  refine ⟨fun i => q i.1 i.2, fun i => γ i.1 i.2, fun i => hq i.1 i.2, fun x => ?_⟩
  change _ = ∑ i : Σ i, (u i).I, _
  simp only [he, mul_sum, Fintype.sum_sigma, sum, mul_assoc]

end Script
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-! # Running one mover uniformly in all ambient graphs -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset
open scoped Classical

structure Params where
  P : ℕ
  g : ℕ
  H : ℕ
  U : ℕ
  M : ℕ
  D : ℕ

structure Job (F : Type) (r t : ℕ) (J L K N : Type) where
  a : Record F r t J L K N
  v : J
  x : Entry F r t K N
  tail : List (Entry F r t K N)
  n : ℕ
  row : a.rows v = x :: tail
  active : x.role = .active n

variable {F T V E X J L K N : Type} {r t : ℕ}

def idle (A : Set (V × F)) (v : V) (u : Station F r t (Tag V T) X) :=
  u.label.role.clock = 0 ∧ (∀ n, u.label.role = .active n → (v, u.pos) ∈ A)

theorem idle_done {s : Stage F r t T V E X} {A : Set (V × F)}
    (h : ∀ v u, u ∈ (s.scene.cell v).stations → idle A v u) :
    Calm s ∧ pending s ⊆ A := by
  refine ⟨fun v u hu => (h v u hu).1, ?_⟩
  rintro ⟨v, z⟩ ⟨u, hu, he, n, hn⟩
  change u.pos = z at he
  exact he ▸ (h v u hu).2 n hn

variable [Field F]

/-- An ambient graph and arbitrary input functions interpreting a
given region record. Moving outside the region is excluded by Covers. -/
structure World (p : Params) (a : Record F r t J L K N) where
  T : Type
  X : Type
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  R : Reference J L N V E T X
  β : V ⊕ ℕ → K
  s : Stage F r t T V E X
  src : E → V
  dst : E → V
  allowed : Set (V × F)
  match' : Matches R β s a
  layout : s.Layout src dst p.g
  valid : s.Valid p.U
  room : ∀ y, s.Reach p.P p.g p.H p.U y → y.Room p.M p.D

attribute [instance] World.fv World.fe
variable {p : Params} {a a' : Record F r t J L K N}

def World.next (w : World p a) {q γ h} (u : Update p.P p.g p.H p.U w.R w.β γ w.s q a' h) :
    World p a' where
  T := w.T
  X := w.X
  V := w.V
  E := w.E
  R := w.R
  β := γ
  s := q
  src := w.src
  dst := w.dst
  allowed := w.allowed
  match' := u.match'
  layout := by
    have layout {q} (h : w.s.Reach p.P p.g p.H p.U q) : q.Layout w.src w.dst p.g := by
      induction h with
      | refl => exact w.layout
      | tail _ h ih => exact h.layout ih
    exact layout u.reach
  valid := u.valid
  room _ h := w.room _ (u.reach.trans h)

variable (m : Job F r t J L K N)

structure Task (p : Params) extends World p m.a where
  rest : s.Ct
  raw : s.St
  located : s.scene.cell (R.vertex m.v) = rest.insert raw
  others : ∀ u ∈ rest.stations, idle allowed (R.vertex m.v) u
  away : ∀ k, k ≠ R.vertex m.v → ∀ u ∈ (s.scene.cell k).stations, idle allowed k u

namespace Task
variable {m} (q : Task m p)

private theorem aligned : Represents q.R q.β q.s.hidden q.raw m.x ∧
    List.Forall₂ (Represents q.R q.β q.s.hidden) q.rest.stations m.tail := by
  have e := q.match'.rows m.v
  rw [q.located, m.row] at e
  exact List.forall₂_cons.mp e

private def recast (u : Station F r t T X) (x : F) (a b : ℕ) (h : u.a = a) (g : u.b = b) :
    Station F r t T X :=
  ⟨x, a, b, u.label, fun x i j => u.table x (h.symm ▸ i) (g.symm ▸ j)⟩

omit [Field F] in
private theorem recast_eq (u : Station F r t T X) (x : F) (a b : ℕ)
    (h : u.a = a) (g : u.b = b) (e : u.pos = x) : recast u x a b h g = u := by
  subst_vars
  rfl

/-- Present the ambient station with the dimensions of the intrinsic record. -/
def mover := recast q.raw m.x.pos m.x.a m.x.b q.aligned.1.left q.aligned.1.right

theorem mover_eq : q.mover = q.raw := recast_eq _ _ _ _ _ _ q.aligned.1.pos

theorem here : q.s.scene.cell (q.R.vertex m.v) = q.rest.insert q.mover := by
  rw [mover_eq, q.located]

theorem rows : Represents q.R q.β q.s.hidden q.mover m.x ∧
    List.Forall₂ (Represents q.R q.β q.s.hidden) q.rest.stations m.tail := by
  rw [mover_eq]
  exact q.aligned

def move : Move q.s :=
  ⟨q.R.vertex m.v, q.rest, q.mover, m.n, q.here, q.rows.1.role.trans m.active,
    fun u h => (q.others u h).1, fun v h u h' => (q.away v h u h').1⟩

def executes (x : Script F r t J L K N) (f : q.X → F) :=
  x.Executes p.P p.g p.H p.U q.R q.β q.s q.allowed f

end Task

def Job.fuel (p : Params) := (p.U - m.n) * (p.M + 1) + m.tail.length

def Params.limit (p : Params) (F : Type) := breadth p.P p.g p.H p.M p.D (Nat.card F + 1)

def Params.fan (p : Params) (F : Type) := width p.P p.g p.H p.D (Nat.card F + 1)

omit [Field F] in
theorem Params.limit_pos (p : Params) (F : Type) : 0 < p.limit F := by
  unfold limit breadth window; positivity

omit [Field F] in
theorem Params.fan_pos (p : Params) (F : Type) : 0 < p.fan F := by
  unfold fan width window; positivity

def Job.Bounded (p : Params) (ν : ℕ → K) (b : ℕ) (f : ∀ q : Task m p, q.X → F) :=
  ∃ s : Script F r t J L K N, s.Ordered ν m.n p.U ∧
    Fintype.card s.I ≤ b ∧ ∀ q : Task m p, q.executes s (f q)

def Job.Solvable (p : Params) (ν : ℕ → K) :=
  m.Bounded p ν (p.fan F * p.limit F ^ (m.fuel p - 1))

def Job.Solves (p : Params) (ν : ℕ → K) :=
  m.Bounded p ν (p.limit F ^ m.fuel p) (fun q => q.s.value p.P)

def Job.Subtasks (p : Params) (ν : ℕ → K) :=
  ∀ l : Job F r t J L K N, l.fuel p < m.fuel p → l.n ≤ p.U →
    Covers l.a.ports l.v (p.U - l.n) → l.Solves p ν

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-! # Intrinsic energies, marks and order signs -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset
open scoped Classical
variable {F J L K N T E V X : Type} {r t : ℕ}

theorem split_match {A B : Type} {R : A → B → Prop} {xs : List A}
    {p q : List B} {x : B} (h : List.Forall₂ R xs (p ++ x :: q)) :
    ∃ a b u, xs = a ++ u :: b ∧ List.Forall₂ R a p ∧ R u x ∧ List.Forall₂ R b q := by
  induction p generalizing xs with
  | nil =>
    cases h with
    | cons hu hx => exact ⟨[], _, _, rfl, .nil, hu, hx⟩
  | cons y p ih =>
    cases h with
    | @cons i _ _ _ hu he =>
      obtain ⟨a, b, u, eq, hp, hq, hz⟩ := ih he
      exact ⟨i::a, b, u, congrArg (i :: ·) eq, .cons hu hp, hq, hz⟩

theorem image_match {A B C : Type} {R : A → B → Prop} {xs : List A} {ys : List B}
    {f : A → C} {g : B → C} (h : List.Forall₂ R xs ys) (he : ∀ a b, R a b → f a = g b) :
    xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, he _ _ h, ih]

def eA (us : List (Entry F r t K N)) := (us.map Entry.a).sum
def eB (us : List (Entry F r t K N)) := (us.map Entry.b).sum

variable {R : Reference J L N V E T X} {β : V ⊕ ℕ → K} {ns : List ℕ}
  {xs : List (Station F r t (Tag V T) (Stack X t ns))} {ys : List (Entry F r t K N)}

theorem match_a (h : List.Forall₂ (Represents R β ns) xs ys) : sumA xs = eA ys :=
  congrArg List.sum (image_match h fun _ _ h => h.left)

theorem match_b (h : List.Forall₂ (Represents R β ns) xs ys) : sumB xs = eB ys :=
  congrArg List.sum (image_match h fun _ _ h => h.right)

theorem match_pos (h : List.Forall₂ (Represents R β ns) xs ys) :
    xs.map Station.pos = ys.map Entry.pos := image_match h fun _ _ h => h.pos

theorem match_role (h : List.Forall₂ (Represents R β ns) xs ys) :
    xs.map (fun u => (u.pos, u.label.role)) = ys.map (fun u => (u.pos, u.role)) :=
  image_match h fun _ _ h => Prod.ext h.pos h.role

variable {s : Stage F r t T V E X} {a : Record F r t J L K N}

theorem Matches.portWeight (h : Matches R β s a) (l : List (L × F)) :
    Surface.portWeight s.scene.level (l.map (Prod.map R.edge id)) = Surface.portWeight a.level l := by
  simp [Surface.portWeight, Function.comp_def, h.level]

def Record.sites (a : Record F r t J L K N) (v : J) :=
  ((a.rows v).map Entry.pos ++ (a.ports v).map Prod.snd).toFinset

theorem Matches.sites (h : Matches R β s a) (i : J) : (s.scene.cell (R.vertex i)).sites = a.sites i := by
  simp [Cell.sites, Cell.positions, Record.sites, match_pos (h.rows i), h.ports, Function.comp_def]

namespace Job

variable (m : Job F r t J L K N)

def B := (m.tail.map Entry.pos).toFinset
def seams := ((m.a.ports m.v).map Prod.snd).toFinset
def A := m.B ∪ m.seams
def d := (m.x.a + eA m.tail + portWeight m.a.level (m.a.ports m.v)) / 2
def e := (m.x.b + eB m.tail) / 2
def order (P : ℕ) := Motion.poleOrder P m.d m.e m.B
def threshold (p : Params) := p.P * m.x.a + m.x.b + 2 * p.P * p.H

end Job

namespace Task

variable [Field F] {p : Params} {m : Job F r t J L K N} (q : Task m p)

theorem ports : q.rest.ports = (m.a.ports m.v).map (Prod.map q.R.edge id) := by
  have h := q.match'.ports m.v
  rw [q.here] at h
  exact h

theorem inserts : q.rest.inserts = m.B := congrArg List.toFinset (match_pos q.rows.2)

theorem seams : q.rest.seams = m.seams := by simp [Cell.seams, Job.seams, q.ports, Function.comp_def]

theorem sites : q.rest.sites = m.A := by rw [Cell.sites_eq, q.inserts, q.seams]; rfl

theorem orderA : (q.s.scene.cell (q.R.vertex m.v)).orderA q.s.scene.level = m.d := by
  rw [q.here]
  change (m.x.a + sumA q.rest.stations + portWeight q.s.scene.level q.rest.ports) / 2 = _
  rw [match_a q.rows.2, q.ports, q.match'.portWeight]
  rfl

theorem orderB : (q.s.scene.cell (q.R.vertex m.v)).orderB = m.e := by
  rw [q.here]
  change (m.x.b + sumB q.rest.stations) / 2 = _
  rw [match_b q.rows.2]; rfl

end Task
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-! # Uniform scalar combinations and expiration -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset Function
open scoped Classical
variable {F J L K N : Type} [Field F] {r t : ℕ} {p : Params}
  {m : Job F r t J L K N} {ν : ℕ → K}

theorem Script.card_pure (a : Record F r t J L K N) : Fintype.card (Script.pure a).I = 1 :=
  Fintype.card_unit

theorem Script.card_sum {I : Type} [Fintype I] (w : I → F) (f : I → Script F r t J L K N)
    {k : ℕ} (h : ∀ i, Fintype.card (f i).I ≤ k) :
    Fintype.card (Script.sum w f).I ≤ Fintype.card I * k := by
  change Fintype.card (Σ i, (f i).I) ≤ _
  rw [Fintype.card_sigma]
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

theorem Job.vacuous {b : ℕ} (hb : 0 < b) (hn : m.n ≤ p.U) (h : ¬ Nonempty (Task m p)) (f) :
    m.Bounded p ν b f :=
  ⟨Script.pure m.a, Script.ordered_pure _ hn, by rw [Script.card_pure]; exact hb, fun q => (h ⟨q⟩).elim⟩

theorem Job.combine {I : Type} [Fintype I] (w : I → F) (f : I → ∀ q : Task m p, q.X → F)
    (h : ∀ i, m.Solvable p ν (f i)) (fuel : 0 < m.fuel p)
    (count : Fintype.card I ≤ p.M * window p.P p.g p.H p.D) :
    m.Bounded p ν (p.limit F ^ m.fuel p) (fun q x => ∑ i, w i * f i q x) := by
  unfold Solvable Bounded at h
  choose s hs hc he using h
  refine ⟨Script.sum w s, Script.ordered_sum w s hs, ?_, fun q => Script.executes_sum w s _ (fun i => he i q)⟩
  calc
    _ ≤ Fintype.card I * (p.fan F * p.limit F ^ (m.fuel p - 1)) := Script.card_sum w s hc
    _ ≤ (p.M + 1) * window p.P p.g p.H p.D * (p.fan F * p.limit F ^ (m.fuel p - 1)) :=
      Nat.mul_le_mul_right _ (count.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    _ = p.limit F * p.limit F ^ (m.fuel p - 1) := by
      rw [← mul_assoc]
      congr 1
      unfold Params.limit Params.fan breadth width; ring
    _ = _ := by rw [← pow_succ', Nat.sub_add_cancel fuel]

theorem Task.finished (q : Task m p) (c : q.s.Ct) (n : ℕ)
    (hc : ∀ a ∈ c.stations, idle q.allowed (q.R.vertex m.v) a) :
    let s := {q.s.put (q.R.vertex m.v) c with expired := n}
    Calm s ∧ pending s ⊆ q.allowed := by
  apply idle_done
  intro v a ha
  change a ∈ (update q.s.scene.cell (q.R.vertex m.v) c v).stations at ha
  by_cases hv : v = q.R.vertex m.v
  · subst v; rw [update_self] at ha; exact hc a ha
  · rw [update_of_ne hv] at ha; exact q.away v hv a ha

theorem Job.expire (he : m.n = p.U) : m.Solves p ν := by
  let r := m.a.edit m.v (m.x.freeze :: m.tail)
  refine ⟨Script.pure r, Script.ordered_pure r he.le, by rw [Script.card_pure]; exact pow_pos (p.limit_pos F) _, fun q => ?_⟩
  let v := q.R.vertex m.v
  let u := {q.mover with label := {q.mover.label with role := Role.collector}}
  let c := q.rest.insert u
  let s := q.s.freeze v q.rest q.mover
  have hstep : q.s.Step p.P p.g p.H p.U s :=
    .expire _ _ _ _ q.here (q.rows.1.role.trans (m.active.trans (congrArg Role.active he))) q.move.ready
  have hu : Update p.P p.g p.H p.U q.R q.β q.β q.s s r [] :=
    ⟨.single hstep, q.valid.freeze _ _ _ q.here q.move.ready,
      q.match'.edit m.v c _ (by rw [q.here]; rfl) (.cons q.rows.1.freeze q.rows.2) _,
      Outside.edit v (Set.mem_range_self m.v) c _⟩
  obtain ⟨hc, hp⟩ := q.finished c (q.s.expired + 1) (by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · simp [idle, u, Role.clock]
    · exact q.others _ ha)
  change q.executes (Script.pure r) (q.s.value p.P)
  rw [Stage.freeze_value _ _ _ q.here]
  exact Script.executes_pure hu hc hp

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-! # Two locally identified seam sockets -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset Motion Stage
open scoped Classical
variable {F J L K N : Type} {r t : ℕ} {p : Params} {m : Job F r t J L K N}

structure Gate (m : Job F r t J L K N) where
  i : L
  w : J
  z : F
  y : F
  left₁ : List (L × F)
  left₂ : List (L × F)
  right₁ : List (L × F)
  right₂ : List (L × F)
  ne : m.v ≠ w
  left : m.a.ports m.v = left₁ ++ (i, z) :: left₂
  right : m.a.ports w = right₁ ++ (i, y) :: right₂

namespace Gate

variable (G : Gate m)

theorem of_cover (hc : Covers m.a.ports m.v (p.U - m.n)) (hn : m.n < p.U) {z : F}
    (hz : z ∈ m.seams) : ∃ G : Gate m, G.z = z ∧ Covers m.a.ports G.w (p.U - (m.n + 1)) := by
  obtain ⟨⟨i, y⟩, hi, hy⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  change y = z at hy
  subst y
  rw [show p.U - m.n = (p.U - (m.n + 1)) + 1 by omega] at hc
  obtain ⟨w, y, ne, hw, ht⟩ := hc (i, z) hi
  obtain ⟨l, k, hl⟩ := List.append_of_mem hi
  obtain ⟨a, b, hr⟩ := List.append_of_mem hw
  exact ⟨⟨i, w, z, y, l, k, a, b, ne.symm, hl, hr⟩, rfl, ht⟩

def level := m.a.level G.i
def na := eA m.tail + portWeight m.a.level (G.left₁ ++ G.left₂)
def nb (_ : Gate m) := eB m.tail
def fa := eA (m.a.rows G.w) + portWeight m.a.level (G.right₁ ++ G.right₂)
def C := m.a.sites G.w

variable [Field F] (q : Task m p)

def near : q.s.Sock := ⟨G.left₁.map (Prod.map q.R.edge id), G.left₂.map (Prod.map q.R.edge id),
  q.rest.stations⟩
def far : q.s.Sock := ⟨G.right₁.map (Prod.map q.R.edge id), G.right₂.map (Prod.map q.R.edge id),
  (q.s.scene.cell (q.R.vertex G.w)).stations⟩

theorem near_eq : (G.near q).plug (q.R.edge G.i) G.z = q.rest := by
  have h := q.ports
  rw [G.left, List.map_append, List.map_cons] at h
  change (⟨_, q.rest.stations⟩ : q.s.Ct) = _
  rw [show (G.near q).before ++ (q.R.edge G.i, G.z) :: (G.near q).after = q.rest.ports from h.symm]

theorem far_eq : (G.far q).plug (q.R.edge G.i) G.y = q.s.scene.cell (q.R.vertex G.w) := by
  have h := q.match'.ports G.w
  rw [G.right, List.map_append, List.map_cons] at h
  change (⟨_, (q.s.scene.cell (q.R.vertex G.w)).stations⟩ : q.s.Ct) = _
  rw [show (G.far q).before ++ (q.R.edge G.i, G.y) :: (G.far q).after = _ from h.symm]

theorem nearA : (G.near q).base.bigA q.s.scene.level = G.na := by
  unfold na near Socket.base Cell.bigA
  dsimp only
  rw [match_a q.rows.2, ← List.map_append, q.match'.portWeight]

theorem nearB : sumB (G.near q).stations = G.nb := match_b q.rows.2

theorem farA : (G.far q).base.bigA q.s.scene.level = G.fa := by
  unfold fa far Socket.base Cell.bigA
  dsimp only
  rw [match_a (q.match'.rows G.w), ← List.map_append, q.match'.portWeight]

theorem available_ports :
    Unused (q.R.edge G.i) (G.near q).base.ports ∧ Unused (q.R.edge G.i) (G.far q).base.ports ∧
    ∀ k, k ≠ q.R.vertex m.v → k ≠ q.R.vertex G.w → Unused (q.R.edge G.i) (q.s.ports k) := by
  let v := q.R.vertex m.v
  let w := q.R.vertex G.w
  let i := q.R.edge G.i
  have l : ((G.near q).plug i G.z).ports = q.s.ports v := by
    unfold Stage.ports; rw [q.here, G.near_eq]; rfl
  have r : ((G.far q).plug i G.y).ports = q.s.ports w := congrArg Cell.ports (G.far_eq q)
  refine ⟨(G.near q).unused i G.z (by rw [l]; exact q.layout.unique _),
    (G.far q).unused i G.y (by rw [r]; exact q.layout.unique _), fun k hv hw a ha e => ?_⟩
  have hl := (q.layout.incident v i).mp (List.mem_map.mpr ⟨_, l ▸ (G.near q).mem i G.z, rfl⟩)
  have hr := (q.layout.incident w i).mp (List.mem_map.mpr ⟨_, r ▸ (G.far q).mem i G.y, rfl⟩)
  have ht := (q.layout.incident k i).mp (List.mem_map.mpr ⟨a, ha, e⟩)
  have ne : v ≠ w := q.R.vertex.injective.ne G.ne
  grind

include q in
theorem room :
    m.A.card ≤ p.M ∧ G.C.card ≤ p.M ∧
    m.x.a + m.x.b + (G.level + G.na) + G.nb ≤ p.D ∧ G.level + G.fa ≤ p.D ∧
    (m.a.rows G.w).length ≤ p.M := by
  have h := q.room _ .refl
  obtain ⟨h₁, h₂⟩ := q.move.room h
  change q.rest.sites.card ≤ _ at h₁
  rw [q.sites] at h₁
  change m.x.a + m.x.b + q.rest.bigA _ + sumB q.rest.stations ≤ _ at h₂
  have e : q.rest.bigA q.s.scene.level = G.level + G.na := by
    rw [← G.near_eq q, Socket.bigA, q.match'.level, G.nearA]; rfl
  rw [e, match_b q.rows.2] at h₂
  obtain ⟨h₃, h₄⟩ := h (q.R.vertex G.w)
  have size := (q.s.scene.cell (q.R.vertex G.w)).sizes h₃
  rw [q.match'.sites] at size
  have ee := (q.match'.rows G.w).length_eq
  simp only [Cell.positions, List.length_append, List.length_map] at h₃
  rw [← G.far_eq q, Socket.bigA, q.match'.level, G.farA] at h₄
  exact ⟨h₁, size, h₂, (Nat.le_add_right _ _).trans h₄, by omega⟩

end Gate
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-! # Choosing the same seam expansion in every ambient graph -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Gate

open Finset Motion Stage
open scoped Classical
variable {F J L K N : Type} [Field F] [Fintype F] {r t : ℕ} {p : Params} {m : Job F r t J L K N}

variable (G : Gate m)

def nearSet (_ : Gate m) := fresh m.A
def farSet (P : ℕ) := powered P (fresh G.C)

def root (P : ℕ) (i : G.farSet P) : F := (mem_image.mp i.property).choose

abbrev indices (P : ℕ) (j : ℤ) := Hop P ((G.level + m.x.a + G.na) / 2) G.level m.x.a j G.nearSet (G.farSet P)

variable (d l : ℕ) [ExpChar F d] (hP : p.P = d ^ l) (hF : p.M * (2 * p.D + 1) < Fintype.card F)
  (j : ℤ) (hj : m.threshold p ≤ -j)

def path (q : Task m p) : Passage p.P q.mover where
  z := G.z
  y := G.y
  A := powered p.P m.A
  B := m.B
  C := powered p.P G.C
  U := G.nearSet
  V := G.farSet p.P
  root := G.root p.P
  hroot i := (mem_image.mp i.property).choose_spec.2
  hz := mem_image_of_mem _ (by rw [← q.sites, ← G.near_eq q, Socket.sites]; exact mem_insert_self ..)
  hy := mem_image_of_mem _ (by unfold C; rw [← q.match'.sites, ← G.far_eq q, Socket.sites]; exact mem_insert_self ..)
  hb := by
    rw [← q.inserts]
    exact disjoint_right.mp (q.rest.disjoint (q.move.distinct q.valid).1)
      (q.rest.mem_seams (G.near_eq q ▸ (G.near q).mem (q.R.edge G.i) G.z))
  hu := by rw [hP, powered_iff, ← q.sites]; exact (q.move.distinct q.valid).2
  hu' := by rw [← q.inserts]; exact fun e => (q.move.distinct q.valid).2 (q.rest.inserts_sub e)
  hU := disjoint_left.mpr (fun _ h e => (mem_sdiff.mp h).2 (mem_union_left _ e))
  hV := disjoint_left.mpr (by
    intro x hx he
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rw [hP, powered_iff] at he
    exact (mem_sdiff.mp hy).2 he)
  e := G.level
  a := G.na
  b := G.nb
  c := G.fa
  sizeU := by
    obtain ⟨hA, _, h, _, _⟩ := G.room q
    have hB := (card_le_card (show m.B ⊆ m.A from subset_union_left)).trans hA
    exact (Nat.mul_le_mul hB (by change (m.x.b + G.nb) / 2 ≤ _; omega)).trans_lt (fresh_size hA hF)
  sizeV := by
    obtain ⟨_, hC, h, h', _⟩ := G.room q
    have hs : (G.farSet p.P).card = (fresh G.C).card := by
      rw [farSet, powered, hP, card_image_of_injective _ (power_injective d l)]
    rw [hs]
    refine (Nat.mul_le_mul (card_image_le.trans hC) ?_).trans_lt (fresh_size hC hF)
    change (G.level + m.x.a + G.fa) / 2 ≤ _
    omega
  H := p.H
  j := j
  low := hj

theorem fits (q : Task m p) :
    (G.path d l hP hF j hj q).Fits (G.near q).base (G.far q).base q.s.scene.level := by
  refine ⟨?_, ⟨(G.far q).base.inserts, ?_⟩, G.nearA q, G.nearB q, G.farA q⟩
  · have he := G.near_eq q
    have hs : m.A = insert G.z (G.near q).base.sites := by rw [← q.sites, ← he, Socket.sites]
    have hn := (G.near q).avoids _ _ (by rw [he]; exact (q.move.distinct q.valid).1)
    change Cell.Fixed p.P _ ((powered p.P m.A).erase (G.z ^ p.P)) m.B
    rw [hP]
    exact (G.near q).base.fixed_erase d l _ hn _ _ (by rw [hs]; exact subset_insert ..)
      (by rw [← q.inserts, ← he]; rfl)
  · have he := G.far_eq q
    have hs : G.C = insert G.y (G.far q).base.sites := by unfold C; rw [← q.match'.sites, ← he, Socket.sites]
    have hn := (G.far q).avoids _ _ (he.symm ▸ q.valid.distinct (q.R.vertex G.w))
    change Cell.Fixed p.P _ ((powered p.P G.C).erase (G.y ^ p.P)) _
    rw [hP]
    exact (G.far q).base.fixed_erase d l _ hn _ _ (by rw [hs]; exact subset_insert ..) Subset.rfl

theorem uniform (q v : Task m p) (i : G.indices p.P j) :
    (G.path d l hP hF j hj q).signed q.s.scene.level (G.near q) (G.far q) d l hP i =
      (G.path d l hP hF j hj v).signed v.s.scene.level (G.near v) (G.far v) d l hP i := by
  have left (q : Task m p) (e k : ℕ) : (G.near q).sign q.s.scene.level e k =
      (-1 : F) ^ ((k + eA m.tail + portWeight m.a.level G.left₁) * e) := by
    simp only [Socket.sign, near, match_a q.rows.2, q.match'.portWeight]
  have right (q : Task m p) (e k : ℕ) : (G.far q).sign q.s.scene.level e k =
      (-1 : F) ^ ((k + eA (m.a.rows G.w) + portWeight m.a.level G.right₁) * e) := by
    simp only [Socket.sign, far, match_a (q.match'.rows G.w), q.match'.portWeight]
  simp only [Passage.signed, left, right]
  rcases p with ⟨P, g, H, U, M, D⟩
  change P = d ^ l at hP
  subst P
  rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Gate
end

/-! # Rotating one recorded station to the front of a cell -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset Function Stage
open scoped Classical
variable {F J L K N V E T X : Type} [Field F] [Fintype V] [Fintype E] {r t : ℕ}
  {p : Params} {a : Record F r t J L K N} {s : Stage F r t T V E X}
  {R : Reference J L N V E T X} {β : V ⊕ ℕ → K}

def rotSign (ls : List (Entry F r t K N)) (u : Entry F r t K N) : F :=
  (-1) ^ (eA ls * u.a + eB ls * u.b)

theorem Matches.rotate (h : Matches R β s a) (valid : s.Valid p.U) (j : J)
    (l rest : List s.St) (u : s.St) (ls ts : List (Entry F r t K N)) (v : Entry F r t K N)
    (here : (s.scene.cell (R.vertex j)).stations = l ++ u :: rest)
    (hl : List.Forall₂ (Represents R β s.hidden) l ls)
    (ht : List.Forall₂ (Represents R β s.hidden) rest ts) (hu : Represents R β s.hidden u v) :
    let s' := s.reord (R.vertex j) l [u] rest
    Update p.P p.g p.H p.U R β β s s' (a.edit j (v :: (ls ++ ts))) [] ∧
      ∀ f : Test F r t, Signed f → s.observe p.P (R.vertex j) f =
        fun x => rotSign ls v * s'.observe p.P (R.vertex j) f x := by
  intro s'
  have perm : (s.scene.cell (R.vertex j)).stations.Perm ([u] ++ l ++ rest) := by
    rw [here]
    exact List.perm_middle
  refine ⟨⟨.single (.perm _ _ _ perm), valid.perm _ _ perm, ?_, Outside.put _ (Set.mem_range_self j) _⟩, ?_⟩
  · exact h.edit j ⟨(s.scene.cell (R.vertex j)).ports, u :: (l ++ rest)⟩ _ rfl (.cons hu (List.rel_append hl ht)) s.expired
  · intro f hf
    have e := s.scene.rotate (P := p.P) (R.vertex j) f hf l [u] rest (by simpa using here)
    have ha : sumA [u] = v.a := by simp [sumA, hu.left]
    have hb : sumB [u] = v.b := by simp [sumB, hu.right]
    rw [match_a hl, match_b hl, ha, hb] at e
    funext x
    unfold observe
    rw [funext e, trace_mul]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-! # Resuming a move or stopping at a collector -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open scoped Classical
variable {F J L K N : Type} [Field F] {r t : ℕ} {m : Job F r t J L K N} {p : Params} {ν : ℕ → K}

def Script.Resumes (f : Script F r t J L K N) (p : Params) (a : Record F r t J L K N) (v : J) : Prop :=
  ∀ (w : World p a) (c : w.s.Ct) (u : w.s.St), w.s.scene.cell (w.R.vertex v) = c.insert u →
    (∀ z ∈ c.stations, idle w.allowed (w.R.vertex v) z) →
    (∀ k, k ≠ w.R.vertex v → ∀ z ∈ (w.s.scene.cell k).stations, idle w.allowed k z) →
    f.Executes p.P p.g p.H p.U w.R w.β w.s w.allowed (w.s.value p.P)

theorem Job.Subtasks.resume (rec : m.Subtasks p ν) (a : Record F r t J L K N) (v : J)
    (x : Entry F r t K N) (xs : List (Entry F r t K N)) (n : ℕ)
    (row : a.rows v = x::xs) (role : x.role = .active n ∨ x.role = .collector) (hn : n ≤ p.U)
    (safe : Covers a.ports v (p.U - n)) (decr : (p.U - n) * (p.M + 1) + xs.length < m.fuel p) :
    ∃ f : Script F r t J L K N, f.Ordered ν n p.U ∧
      Fintype.card f.I ≤ p.limit F ^ (m.fuel p - 1) ∧ f.Resumes p a v := by
  rcases role with ha|hc
  · let j : Job F r t J L K N := ⟨a, v, x, xs, n, row, ha⟩
    obtain ⟨f, hf, hc, he⟩ := rec j decr hn safe
    have hd : j.fuel p ≤ m.fuel p - 1 := Nat.le_pred_of_lt decr
    exact ⟨f, hf, hc.trans (Nat.pow_le_pow_right (p.limit_pos F) hd), fun w c u hv h₁ h₂ => he ⟨w, c, u, hv, h₁, h₂⟩⟩
  refine ⟨Script.pure a, Script.ordered_pure _ hn, by rw [Script.card_pure]; exact pow_pos (p.limit_pos F) _, fun w c u hv h₁ h₂ => ?_⟩
  have h := w.match'.rows v
  rw [hv, row] at h
  have hrole := (List.forall₂_cons.mp h).1.role.trans hc
  have closed : Calm w.s ∧ pending w.s ⊆ w.allowed := by
    apply idle_done
    intro i z hz
    by_cases e : i = w.R.vertex v
    · subst i; rw [hv] at hz
      rcases List.mem_cons.mp hz with rfl|hz
      · simp [idle, hrole, Role.clock]
      · exact h₁ z hz
    · exact h₂ i e z hz
  exact Script.executes_pure (.refl w.match' w.valid) closed.1 closed.2

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Sphere.Control.View -/

/-! # A uniform fusion script -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset Motion Stage
open scoped Classical
variable {F J L K N : Type} [Field F] {r t : ℕ} {p : Params}
  {m : Job F r t J L K N} {ν : ℕ → K}

def Job.test (m : Job F r t J L K N) (P : ℕ) (z : F) (j : ℤ) : Test F r t :=
  coefficient P (powered P m.A) m.B z j

def Job.evalAt (m : Job F r t J L K N) (p : Params) (z : F) (j : ℤ) (q : Task m p) :=
  q.s.observe p.P (q.R.vertex m.v) (m.test p.P z j)

def Job.pairs (m : Job F r t J L K N) (P : ℕ) (u : Entry F r t K N) (j : ℤ) :=
  (Motion.pairs P m.d m.e j).filter
    (fun i => 0 ≤ fusedEnergy u.a m.x.a i.1 ∧ 0 ≤ fusedEnergy u.b m.x.b i.2)

private theorem Task.prepare (q : Task m p) (a : q.s.St) (c : q.s.Ct)
    (ha : a ∈ q.rest.stations) (he : q.rest.positions.Perm (a.pos :: c.positions))
    (hc : c.inserts ⊆ q.rest.inserts) (d l : ℕ) [ExpChar F d] (hP : p.P = d ^ l) :
      let A := powered p.P m.A
      let B := m.B
      a.pos ^ p.P ∈ A ∧ a.pos ∈ B ∧ q.mover.pos ^ p.P ∉ A ∧ q.mover.pos ∉ B ∧
        c.Fixed p.P (A.erase (a.pos ^ p.P)) (B.erase a.pos) := by
  rw [← q.sites, ← q.inserts, hP]
  have hv := q.move.distinct q.valid
  have ht : a.pos ∉ c.sites := fun h =>
    (List.nodup_cons.mp (he.nodup_iff.mp hv.1)).1 (List.mem_toFinset.mp h)
  have hs : c.sites ⊆ q.rest.sites := fun i hi =>
    List.mem_toFinset.mpr (he.mem_iff.mpr (.tail _ (List.mem_toFinset.mp hi)))
  have hb := q.rest.mem_inserts ha
  exact ⟨mem_image_of_mem _ (q.rest.inserts_sub hb), hb, (powered_iff _ _ _ _).not.mpr hv.2,
    fun h => hv.2 (q.rest.inserts_sub h), c.fixed_erase d l a.pos ht _ _ hs
      (fun i hi => mem_erase.mpr ⟨fun h => ht (h ▸ c.inserts_sub hi), hc hi⟩)⟩

theorem Job.absorb (q₀ : Task m p) (rec : m.Subtasks p ν) (hn : m.n ≤ p.U) (safe : Covers m.a.ports m.v (p.U - m.n))
    (a : Entry F r t K N) (ha : a ∈ m.tail) (d l : ℕ) [ExpChar F d] (hP : p.P = d ^ l)
    (j : ℤ) (hj : j ≤ if a.role = .collector then (p.g * m.threshold p : ℕ) else 0) :
    m.Solvable p ν (m.evalAt p a.pos j) := by
  obtain ⟨ls, rs, hxs⟩ := List.append_of_mem ha
  let I := m.pairs p.P a j
  let M (i : I) := m.a.edit m.v (a.merge m.x i.val :: (ls ++ rs))
  have cont (i : I) : ∃ f : Script F r t J L K N, f.Ordered ν m.n p.U ∧
      Fintype.card f.I ≤ p.limit F ^ (m.fuel p - 1) ∧ f.Resumes p (M i) m.v := by
    refine rec.resume _ _ (a.merge m.x i.val) (ls ++ rs) _ (by simp [M, Record.edit]) ?_ hn safe ?_
    · simp only [Entry.merge, m.active]; split_ifs <;> simp
    · simp only [fuel, hxs, List.length_append, List.length_cons]; omega
  choose f hf hc hg using cont
  have size : Fintype.card I ≤ p.fan F := by
    have bound : j ≤ (p.g * (p.P * p.D + p.D + 2 * p.P * p.H) : ℕ) := by
      have ht := q₀.move.threshold_le (H := p.H) (P := p.P) (q₀.room _ .refl)
      change m.threshold p ≤ _ at ht
      have := Nat.mul_le_mul_left p.g ht
      split_ifs at hj <;> omega
    obtain ⟨hA, hB⟩ := (q₀.s.scene.cell (q₀.R.vertex m.v)).order_bounds q₀.s.scene.level
      (q₀.room _ .refl _).2
    rw [q₀.orderA] at hA
    rw [q₀.orderB] at hB
    rw [Fintype.card_coe]
    refine (card_filter_le _ _).trans ((pairs_card hA hB bound).trans ?_)
    unfold Params.fan width
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  let sig := rotSign (m.x::ls) a
  let res := Script.sum (fun _ : I => (1 : F)) f
  refine ⟨res.times sig, Script.ordered_sum (fun _ : I => (1 : F)) f hf,
    (Script.card_sum (fun _ : I => (1 : F)) f hc).trans (Nat.mul_le_mul_right _ size), fun q => ?_⟩
  let v := q.R.vertex m.v
  let b := q.mover
  obtain ⟨xs, ys, u, er, hl, hu, hr⟩ := split_match (hxs ▸ q.rows.2)
  let c : q.s.Ct := ⟨q.rest.ports, xs++ys⟩
  let s := q.s.reord v (b::xs) [u] ys
  have here : (q.s.scene.cell v).stations = (b::xs) ++ u :: ys := by simp [v, b, q.here, Cell.insert, er]
  obtain ⟨upd, eqn⟩ := q.match'.rotate (p := p) q.valid m.v (b::xs) ys u (m.x::ls) rs a here
    (.cons q.rows.1 hl) hr hu
  have loc : s.scene.cell v = (c.insert b).insert u := by simp [s, reord, put, Scene.put, v, q.here, Cell.insert, c]
  have moved : b.label.role = .active m.n := q.rows.1.role.trans m.active
  have other (w) (h : w ≠ v) : s.scene.cell w = q.s.scene.cell w := by
    simp [s, reord, put, Scene.put, h]
  have idle' : ∀ w ∈ u :: c.stations, idle q.allowed v w := by
    intro w hw
    apply q.others
    rw [er]; exact List.perm_middle.mem_iff.mpr hw
  have ready : s.Ready v (u :: c.stations) := by
    refine ⟨fun w h => (idle' w h).1, fun w hw z hz => ?_⟩
    rw [other _ hw] at hz
    exact (q.away _ hw _ hz).1
  have hperm : q.rest.positions.Perm (u.pos :: c.positions) := by
    simp only [Cell.positions, er, c, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    exact List.perm_middle
  have hm : u ∈ q.rest.stations := by rw [er]; simp
  have hc : c.inserts ⊆ q.rest.inserts := by
    simp only [Cell.inserts, c, er, List.map_append, List.map_cons, List.toFinset_append, List.toFinset_cons]
    exact union_subset_union Subset.rfl (subset_insert _ _)
  obtain ⟨HA, HB, HA', HB', fixed⟩ := q.prepare _ _ hm hperm hc d l hP
  have eA : (s.scene.cell v).orderA s.scene.level = m.d := by
    rw [← q.orderA, loc, q.here]
    simp only [Cell.orderA, s, reord, put, Scene.put, Cell.insert, c, er, sumA, List.map_cons, List.sum_cons,
      List.map_append, List.sum_append, b]
    omega
  have eB : (s.scene.cell v).orderB = m.e := by
    rw [← q.orderB, loc, q.here]
    simp only [Cell.orderB, s, reord, put, Scene.put, Cell.insert, c, er, sumB, List.map_cons, List.sum_cons, List.map_append, List.sum_append, b]
    omega
  let U (i : I) := mergeAt u b (u.label.join b.label) i.val
  let Q (i : I) := s.put v (c.insert (U i))
  have pairs : merges p.P u b ((s.scene.cell v).orderA s.scene.level) (s.scene.cell v).orderB j = I := by
    rw [eA, eB]
    simp only [I, merges, Job.pairs, hu.left, hu.right, b, q.rows.1.left, q.rows.1.right]
  have update (i : I) : Update p.P p.g p.H p.U q.R q.β q.β s (Q i) (M i) [] := by
    have hb : j ≤ if u.label.role = .collector then (p.g * (energyOf p.P b + 2 * p.P * p.H) : ℕ) else 0 := by
      rw [hu.role]; exact hj
    have hstep : s.Step p.P p.g p.H p.U (Q i) :=
      .merge _ _ _ _ _ _ loc moved ready _ _ (by erw [pairs]; exact i.property) hb
    refine ⟨.single hstep, upd.valid.merge v c u b _ loc moved ready i.val, ?_, Outside.put _ (Set.mem_range_self m.v) _⟩
    have step := upd.match'.edit m.v (c.insert (U i)) (a.merge m.x i.val :: (ls++rs))
      (by rw [loc]; rfl) (.cons (hu.merge q.rows.1 (by rw [moved]; simp) _) (List.rel_append hl hr)) s.expired
    simp only [Record.edit, Function.update_idem] at step
    exact step
  have branch (i : I) : (f i).Executes p.P p.g p.H p.U q.R q.β s q.allowed ((Q i).value p.P) := by
    let w := (q.toWorld.next upd).next (update i)
    have e : (Q i).scene.cell v = c.insert (U i) := by
      simp only [Q, put, Scene.put]
      erw [Function.update_self]
    have away z (hz : z ≠ v) : (Q i).scene.cell z = q.s.scene.cell z := by
      exact (Function.update_of_ne hz (c.insert (U i)) s.scene.cell).trans (other z hz)
    have h := hg i w c (U i) e (fun x hx => idle' x (.tail _ hx)) (by
      intro z hz y hy
      change y ∈ ((Q i).scene.cell z).stations at hy
      rw [away z hz] at hy
      exact q.away _ hz _ hy)
    exact h.prior (update i)
  have value : s.observe p.P v (m.test p.P a.pos j) = fun x => ∑ i : I, (1 : F) * (Q i).value p.P x := by
    have e := s.scene.merge d l v c u b loc (u.label.join b.label) _ _
      (by rwa [← hP]) HB (by rwa [← hP]) HB' (by rwa [← hP]) j
    rw [← hP] at e
    dsimp only at e
    erw [pairs, hu.pos] at e
    funext x
    unfold observe Job.test
    rw [funext e, trace_sum]
    simp only [one_mul]
    rfl
  have h := Script.executes_sum (fun _ : I => (1 : F)) f _ branch
  rw [← value] at h
  change (res.times sig).Executes _ _ _ _ _ _ _ _ (q.s.observe _ _ _)
  rw [eqn (m.test p.P a.pos j) (coefficient_signed _ _ _ _ _)]
  exact (h.prior upd).times _

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-! # Crossing a seam inside a common local script -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Gate

open Finset Motion Stage Function
open scoped Classical
variable {F J L K N : Type} [Field F] [Fintype F] {r t : ℕ} {p : Params}
  {m : Job F r t J L K N} {ν : ℕ → K}

variable (G : Gate m)

def result (P : ℕ) (key : K) (j : ℤ) (i : G.indices P j) :=
  m.a.cross m.v G.w G.i m.x key i.2.1.val (G.root P i.2.2.2) i.height i.2.2.1.val

variable (d l : ℕ) [ExpChar F d] (hP : p.P = d ^ l) (hF : p.M * (2 * p.D + 1) < Fintype.card F)
  (j : ℤ) (hj : m.threshold p ≤ -j)

def out (q : Task m p) (i : G.indices p.P j) := q.s.advance (G.path d l hP hF j hj q)
  (q.R.vertex m.v) (q.R.vertex G.w) (q.R.edge G.i) (G.near q) (G.far q) (lowering F r) i

theorem enact (q : Task m p) (hn : m.n < p.U) (k : K) (i : G.indices p.P j) :
    Update p.P p.g p.H p.U q.R q.β (allocate q.β q.s.hidden.length k) q.s
      (G.out d l hP hF j hj q i) (G.result p.P k j i) [(k, m.x.b)] := by
  let a := G.path d l hP hF j hj q
  have ha : q.mover.label.role = .active m.n := q.rows.1.role.trans m.active
  have hv : q.s.scene.cell (q.R.vertex m.v) = ((G.near q).plug (q.R.edge G.i) a.z).insert q.mover := by
    change _ = ((G.near q).plug _ G.z).insert _
    rw [G.near_eq, q.here]
  have hw := (G.far_eq q).symm
  have ne := q.R.vertex.injective.ne G.ne
  have step : q.s.Step p.P p.g p.H p.U (G.out d l hP hF j hj q i) :=
    .cross _ _ _ _ _ _ _ a _ i m.n hv hw ne (q.match'.level G.i) rfl ha hn q.move.ready rfl
  have fresh₁ : i.2.1.val ∉ ((G.near q).plug (q.R.edge G.i) G.z).positions := by
    rw [G.near_eq]
    intro h
    have h' : i.2.1.val ∈ q.rest.sites := List.mem_toFinset.mpr h
    rw [q.sites] at h'
    exact (mem_sdiff.mp i.2.1.property).2 h'
  have fresh₂ : G.root p.P i.2.2.2 ∉ ((G.far q).plug (q.R.edge G.i) G.y).positions := by
    rw [G.far_eq]
    intro h
    have h' : G.root p.P i.2.2.2 ∈ (q.s.scene.cell (q.R.vertex G.w)).sites := List.mem_toFinset.mpr h
    rw [q.match'.sites] at h'
    exact (mem_sdiff.mp (mem_image.mp i.2.2.2.property).choose_spec.1).2 h'
  exact ⟨.single step,
    q.valid.advance _ _ _ _ _ _ a _ i m.n hv hw ne ha hn q.move.ready fresh₁ fresh₂,
    q.match'.advance a _ _ _ _ _ i m.x k hv hw G.ne (by rw [m.row]; rfl) (by rw [ha]; simp),
    Outside.advance a (Set.mem_range_self m.v) (Set.mem_range_self G.w) (Set.mem_range_self G.i)
      _ _ _ i k⟩

theorem follows (q : Task m p) (hn : m.n < p.U) (k : K) (i : G.indices p.P j)
    (S : Script F r t J L K N) (hS : S.Resumes p (G.result p.P k j i) G.w) :
    q.executes (S.prepend [(k, m.x.b)]) ((G.out d l hP hF j hj q i).value p.P) := by
  let a := G.path d l hP hF j hj q
  let u := G.enact d l hP hF j hj q hn k i
  let w := q.toWorld.next u
  let z := G.out d l hP hF j hj q i
  let v := q.R.vertex G.w
  let c : z.Ct := (q.s.scene.cell v).pull Prod.fst id
  let arrives := a.arrives (q.mover.label.take q.s.hidden.length) (lowering F r) i
  have he : z.scene.cell v = c.insert arrives := by
    simp only [z, out, v, Stage.advance, Scene.crossed, update_self, Passage.right]
    change (((G.far q).plug _ G.y).pull Prod.fst id).insert _ = _
    rw [G.far_eq]; rfl
  have hi : ∀ x ∈ c.stations, idle q.allowed v x := by
    intro x hx
    obtain ⟨x, hxin, rfl⟩ := List.mem_map.mp hx
    exact q.away _ (q.R.vertex.injective.ne G.ne.symm) x hxin
  have other : ∀ j, j ≠ v → ∀ x ∈ (z.scene.cell j).stations, idle q.allowed j x := by
    intro y hy x hx
    change y ≠ q.R.vertex G.w at hy
    simp only [z, out, Stage.advance, Scene.crossed, update_of_ne hy] at hx
    by_cases h : y = q.R.vertex m.v
    · subst y
      rw [update_self] at hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨rfl, fun _ h => by cases h⟩
      · obtain ⟨x, hxin, rfl⟩ := List.mem_map.mp hx
        exact q.others x hxin
    rw [update_of_ne h] at hx
    obtain ⟨x, hxin, rfl⟩ := List.mem_map.mp hx
    exact q.away y h x hxin
  exact (hS w c arrives he hi other).before u

theorem value (q w : Task m p) :
    m.evalAt p G.z j q = fun x =>
      ∑ i : G.indices p.P j, (G.path d l hP hF j hj w).signed w.s.scene.level (G.near w) (G.far w) d l hP i *
        (G.out d l hP hF j hj q i).value p.P x := by
  let a := G.path d l hP hF j hj q
  have hv : q.s.scene.cell (q.R.vertex m.v) = ((G.near q).plug (q.R.edge G.i) a.z).insert q.mover := by
    change _ = ((G.near q).plug _ G.z).insert _
    rw [G.near_eq, q.here]
  obtain ⟨hl, hr, other⟩ := G.available_ports q
  have h := q.s.scene.cross a _ _ _ _ _ (Tag.leave q.s.hidden.length) (q.mover.label.take q.s.hidden.length)
    d l hP (G.fits d l hP hF j hj q) (q.R.vertex.injective.ne G.ne)
    (q.match'.level G.i) hv (G.far_eq q).symm hl hr other
  funext x
  change traceStack t x q.s.hidden (q.s.scene.observe p.P (q.R.vertex m.v) a.coeff) = _
  rw [funext h, trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [trace_mul, G.uniform d l hP hF j hj q w i]
  rfl

include hP hF hj in
theorem exit (w : Task m p) (rec : m.Subtasks p ν) (hn : m.n < p.U)
    (safe : Covers m.a.ports G.w (p.U - (m.n + 1))) :
    m.Solvable p ν (m.evalAt p G.z j) := by
  let I := G.indices p.P j
  let k := ν m.n
  let f (i : I) := (G.path d l hP hF j hj w).signed w.s.scene.level (G.near w) (G.far w) d l hP i
  obtain ⟨_, _, hnear, _, hlen⟩ := G.room w
  have decr : (p.U - (m.n + 1)) * (p.M + 1) + (m.a.rows G.w).length < m.fuel p := by
    unfold Job.fuel
    rw [show p.U - m.n = (p.U - (m.n + 1)) + 1 by omega, add_mul]
    omega
  have size : Fintype.card I ≤ p.fan F := by
    have card (s : Finset F) : s.card ≤ Nat.card F + 1 := by
      rw [Nat.card_eq_fintype_card]; exact (card_le_univ s).trans (by omega)
    apply hop_card _ _ _ _ _ _ _ (card _) (card _)
    · omega
    · omega
    · omega
  have cont (i : I) : ∃ S : Script F r t J L K N, S.Ordered ν (m.n + 1) p.U ∧
      Fintype.card S.I ≤ p.limit F ^ (m.fuel p - 1) ∧ S.Resumes p (G.result p.P k j i) G.w := by
    let x := m.x.taken k (G.root p.P i.2.2.2) i.2.2.1.val
    refine rec.resume _ _ x (m.a.rows G.w) _ ?_ ?_ (by omega) safe decr
    · simp [result, Record.cross, x]
    · exact .inl (by simp [x, Entry.taken, m.active, Role.clock])
  choose S hS hc hf using cont
  let prog i := (S i).prepend [(k, m.x.b)]
  have order (i) : (prog i).Ordered ν m.n p.U := (hS i).emit _
  refine ⟨Script.sum f prog, Script.ordered_sum f prog order,
    (Script.card_sum f prog hc).trans (Nat.mul_le_mul_right _ size), fun q => ?_⟩
  rw [G.value d l hP hF j hj q w]
  exact Script.executes_sum f prog _ (fun i => G.follows d l hP hF j hj q hn k i (S i) (hf i))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Gate
end

/-! # Selecting a dormant original mark by position -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset Function Stage
open scoped Classical
variable {F J L K N : Type} [Field F] {r t : ℕ} {p : Params} {ν : ℕ → K}

theorem Record.select (a : Record F r t J L K N) (v : J) (z : F) (safe : Covers a.ports v p.U)
    (complete : ∀ m : Job F r t J L K N, m.n = 0 → Covers m.a.ports m.v p.U → m.Solves p ν) :
    ∃ f : Script F r t J L K N, f.Ordered ν 0 p.U ∧ f.Runs a p.P p.g p.H p.U p.M p.D v z ∧
      Fintype.card f.I ≤ p.limit F ^ ((p.U + 1) * (p.M + 1)) := by
  by_cases h : (z, Role.active 0) ∈ (a.rows v).map (fun u => (u.pos, u.role))
  swap
  · refine ⟨Script.pure a, Script.ordered_pure _ (Nat.zero_le _), ?_,
      by rw [Script.card_pure]; exact pow_pos (p.limit_pos F) _⟩
    intro V E T X _ _ R β s src dst match' _ valid _ calm
    apply Script.executes_pure (.refl match' valid) calm
    intro j hj
    refine ⟨hj, ?_⟩
    rintro rfl
    obtain ⟨u, hu, he, n, hn⟩ := hj
    have hn' := calm _ u hu
    rw [hn] at hn'
    change n = 0 at hn'
    apply h
    rw [← match_role (match'.rows v)]
    exact List.mem_map.mpr ⟨u, hu, Prod.ext he (hn.trans (by rw [hn']))⟩
  obtain ⟨e, he, hz, hn⟩ : ∃ e ∈ a.rows v, e.pos = z ∧ e.role = .active 0 := by
    simpa only [List.mem_map, Prod.mk.injEq] using h
  obtain ⟨l, b, hs⟩ := List.append_of_mem he
  let m : Job F r t J L K N :=
    ⟨a.edit v (e::(l++b)), v, e, l++b, 0, by simp [edit], hn⟩
  have bounded : m.Bounded p ν (p.limit F ^ ((p.U + 1) * (p.M + 1))) (fun q => q.s.value p.P) := by
    by_cases h : Nonempty (Task m p)
    · obtain ⟨q⟩ := h
      have e := (q.match'.rows m.v).length_eq
      rw [m.row, List.length_cons] at e
      have len := ((q.room _ .refl) (q.R.vertex m.v)).1
      simp only [Cell.positions, List.length_append, List.length_map] at len
      have lim : m.fuel p ≤ (p.U + 1) * (p.M + 1) := by
        unfold Job.fuel
        rw [show m.n = 0 from rfl, Nat.sub_zero, add_mul]
        omega
      obtain ⟨f, hf, hc, ht⟩ := complete m rfl safe
      exact ⟨f, hf, hc.trans (Nat.pow_le_pow_right (p.limit_pos F) lim), ht⟩
    · exact Job.vacuous (pow_pos (p.limit_pos F) _) (Nat.zero_le _) h _
  obtain ⟨f, hf, hh, ht⟩ := bounded
  refine ⟨f.times (rotSign l e), hf, ?_, hh⟩
  intro V E T X _ _ R β s src dst hm hl hv hroom calm
  let A := pending s \ {(R.vertex v, z)}
  let world : World p a := ⟨T, X, V, E, R, β, s, src, dst, A, hm, hl, hv, hroom⟩
  obtain ⟨xs, ys, u, here, hxs, hu, hys⟩ := split_match (hs ▸ hm.rows v)
  obtain ⟨upd, eqn⟩ := hm.rotate (p := p) hv v xs ys u l b e here hxs hys hu
  let s' := s.reord (R.vertex v) xs [u] ys
  let c : s.Ct := ⟨(s.scene.cell (R.vertex v)).ports, xs++ys⟩
  have loc : s'.scene.cell (R.vertex v) = c.insert u := by simp [s', reord, put, Scene.put, c, Cell.insert]
  have old (j : V) (x : s.St) (hx : x ∈ (s.scene.cell j).stations) (h : (j, x.pos) ≠ (R.vertex v, z)) :
      idle A j x := ⟨calm _ _ hx, fun n hn => ⟨⟨x, hx, rfl, n, hn⟩, h⟩⟩
  have rest : ∀ x ∈ c.stations, idle A (R.vertex v) x := by
    intro x hx
    apply old
    · rw [here]; exact List.perm_middle.mem_iff.mpr (.tail _ hx)
    · have hh := upd.valid.distinct (R.vertex v)
      erw [loc, Cell.positions_insert, List.nodup_cons] at hh
      intro h
      have he := (congrArg Prod.snd h).trans (hu.pos.trans hz).symm
      exact hh.1 (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, he⟩))
  have away : ∀ j, j ≠ R.vertex v → ∀ x ∈ (s'.scene.cell j).stations, idle A j x := by
    intro j hj x hx
    simp only [s', reord, put, Scene.put, update_of_ne hj] at hx
    exact old j x hx (fun h => hj (congrArg Prod.fst h))
  let q : Task m p := ⟨world.next upd, c, u, loc, rest, away⟩
  have lower : f.Executes p.P p.g p.H p.U R β s' A (s'.value p.P) := ht q
  have he := eqn forms forms_signed
  rw [observe_forms, observe_forms] at he
  rw [he]
  exact (lower.prior upd).times _

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-!
# A bounded-radius motion script

Only a crossing changes the current cell. Every such change decreases
the remaining radius. A continued fusion consumes a stationary mark.
Together these give a bound on the number of steps independent of the
size of the ambient graph.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset Motion Stage
open scoped Classical
variable {F J L K N : Type} [Field F] {r t : ℕ} {p : Params}
  {m : Job F r t J L K N} {ν : ℕ → K}

abbrev Job.choices (m : Job F r t J L K N) (p : Params) (c : F) :=
  Σ z : m.A, Fin (orders m.seams c (m.order p.P) p.g (m.threshold p) z.val)

def Job.degree (m : Job F r t J L K N) (p : Params) (c : F) (i : m.choices p c) : ℤ :=
  (i.2.val : ℤ) - m.order p.P i.1.val

private theorem Task.collector (q : Task m p) :
    ∃ a ∈ m.tail, a.role = .collector := by
  obtain ⟨c, hc, h⟩ := q.move.collector q.valid
  have he : (c.pos, Role.collector) ∈ m.tail.map (fun a => (a.pos, a.role)) := by
    rw [← match_role q.rows.2]
    exact List.mem_map.mpr ⟨c, hc, by rw [h]⟩
  obtain ⟨a, ha, h⟩ := List.mem_map.mp he
  exact ⟨a, ha, congrArg Prod.snd h⟩

private theorem Task.choices_le (q : Task m p) (c : F) :
    Fintype.card (m.choices p c) ≤ p.M * window p.P p.g p.H p.D := by
  have room := q.room _ .refl
  have hd : ∀ i, m.order p.P i ≤ p.P * p.D + p.D := by
    intro i
    have e := q.move.order_le (P := p.P) room i
    change poleOrder _ ((q.s.scene.cell (q.R.vertex m.v)).orderA q.s.scene.level)
      (q.s.scene.cell (q.R.vertex m.v)).orderB q.rest.inserts i ≤ _ at e
    rw [q.orderA, q.orderB, q.inserts] at e
    exact e
  exact orders_card hd (q.move.threshold_le room) (q.sites ▸ (q.move.room room).1)

private theorem Job.interpolate (q₀ : Task m p) (d l : ℕ) [ExpChar F d] (hP : p.P = d ^ l)
    (c : Entry F r t K N) (hc : c ∈ m.tail) :
    ∃ f : m.choices p c.pos → F, ∀ q : Task m p, ∀ x : q.X,
      q.s.value p.P x = ∑ i, f i * m.evalAt p i.1.val (m.degree p c.pos i) q x := by
  rcases p with ⟨P, g, H, U, M, D⟩
  change P = d ^ l at hP
  subst P
  let p : Params := ⟨d ^ l, g, H, U, M, D⟩
  have hc' : c.pos ∈ m.B := List.mem_toFinset.mpr (List.mem_map_of_mem hc)
  have hd : c.pos ∉ m.seams := by
    rw [← q₀.seams]
    exact disjoint_left.mp (q₀.rest.disjoint (q₀.move.distinct q₀.valid).1) (q₀.inserts.symm ▸ hc')
  have hg : m.seams.card ≤ g := by
    have e := q₀.layout.degree (q₀.R.vertex m.v)
    rw [Stage.ports, q₀.here] at e
    rw [← q₀.seams]
    exact (List.toFinset_card_le _).trans ((List.length_map _).le.trans e)
  have hz : m.x.pos ∉ m.A := by rw [← q₀.sites]; exact (q₀.move.distinct q₀.valid).2
  obtain ⟨f, hf⟩ := reconstruct_cells (r := r) (t := t) d l m.d m.e m.A m.B m.seams
    subset_union_left subset_union_right c.pos (mem_union_left _ hc') hd g (m.threshold p) hg m.x.pos hz
  refine ⟨f, fun q x => ?_⟩
  let v := q.R.vertex m.v
  have st : ∀ a ∈ (q.s.scene.cell v).stations, a.pos = m.x.pos ∨ a.pos ∈ m.B := by
    rw [q.here, ← q.inserts]
    exact List.forall_mem_cons.mpr ⟨.inl rfl, fun _ h => .inr (q.rest.mem_inserts h)⟩
  have pt : ∀ i ∈ (q.s.scene.cell v).ports, i.2 ∈ m.A := by
    rw [q.here, ← q.sites]
    exact fun i h => q.rest.seams_sub (q.rest.mem_seams h)
  have e (x : Stack q.X t q.s.hidden) : q.s.scene.value p.P x = ∑ i : m.choices p c.pos,
      f i * q.s.scene.observe p.P v (m.test p.P i.1.val (m.degree p c.pos i)) x :=
    contractGraph_replace _ _ v f _ (fun h hh => hf _ _ q.orderA q.orderB st pt x h (fun i _ => hh _))
  change traceStack t x q.s.hidden (q.s.scene.value p.P) = _
  rw [funext e, trace_sum]
  exact sum_congr rfl fun i _ => trace_mul _ _ _ _ _

variable [Fintype F]

private theorem Job.next (d l : ℕ) [ExpChar F d] (hP : p.P = d ^ l)
    (hF : p.M * (2 * p.D + 1) < Fintype.card F) (hn : m.n < p.U)
    (safe : Covers m.a.ports m.v (p.U - m.n)) (rec : m.Subtasks p ν) : m.Solves p ν := by
  by_cases real : Nonempty (Task m p)
  swap
  · exact Job.vacuous (pow_pos (p.limit_pos F) _) hn.le real _
  obtain ⟨q⟩ := real
  obtain ⟨c, hc, hc'⟩ := q.collector
  obtain ⟨f, hf⟩ := Job.interpolate q d l hP c hc
  have solve (i : m.choices p c.pos) :
      m.Solvable p ν (m.evalAt p i.1.val (m.degree p c.pos i)) := by
    let z := i.1.val
    let j := m.degree p c.pos i
    have hi : i.2.val < orders m.seams c.pos (m.order p.P) p.g (m.threshold p) z := i.2.isLt
    change m.Solvable p ν (m.evalAt p z j)
    by_cases hs : z ∈ m.seams
    · have he : (m.threshold p : ℤ) ≤ -j := by
        conv at hi => rhs; rw [orders, if_pos hs]
        dsimp only [j, z, degree] at *
        omega
      obtain ⟨G, hg, h'⟩ := Gate.of_cover safe hn hs
      rw [← hg]
      exact G.exit d l hP hF _ he q rec hn h'
    conv at hi => rhs; rw [orders, if_neg hs]
    by_cases ht : z = c.pos
    · rw [if_pos ht] at hi
      have he : j ≤ (p.g * m.threshold p : ℕ) := by dsimp only [j, z, degree] at *; omega
      rw [ht]
      exact Job.absorb q rec hn.le safe c hc d l hP j (by rw [if_pos hc']; exact he)
    rw [if_neg ht] at hi
    have he : j ≤ 0 := by dsimp only [j, z, degree] at *; omega
    have hz : z ∈ m.B := (mem_union.mp i.1.property).resolve_right hs
    obtain ⟨u, hu, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    rw [← heq]
    exact Job.absorb q rec hn.le safe u hu d l hP j (by split_ifs <;> omega)
  have fuel : 0 < m.fuel p := by
    have : 0 < p.U - m.n := by omega
    unfold Job.fuel
    positivity
  obtain ⟨z, hz, hb, h⟩ := Job.combine f _ solve fuel (q.choices_le c.pos)
  exact ⟨z, hz, hb, fun q => by change q.executes z (q.s.value p.P); rw [funext (hf q)]; exact h q⟩

/-- Complete the designated move, or leave the region unchanged if its
original station was already absorbed. The script and weights do not
depend on the interpretation of local indices in the ambient graph. -/
theorem Record.run (a : Record F r t J L K N) (p l : ℕ) [ExpChar F p] (g H U M D : ℕ)
    (hF : M * (2 * D + 1) < Fintype.card F) (v : J) (z : F) (ν : ℕ → K) (safe : Covers a.ports v U) :
    ∃ q : Script F r t J L K N, q.Ordered ν 0 U ∧ q.Runs a (p ^ l) g H U M D v z ∧
      Fintype.card q.I ≤ breadth (p ^ l) g H M D (Nat.card F + 1) ^ ((U + 1) * (M + 1)) := by
  let P : Params := ⟨p ^ l, g, H, U, M, D⟩
  have go (m : Job F r t J L K N) (hn : m.n ≤ U) (hc : Covers m.a.ports m.v (U - m.n)) :
      m.Solves P ν := by
    induction h : m.fuel P using Nat.strong_induction_on generalizing m with
    | h n ih =>
      by_cases he : m.n = U
      · exact Job.expire he
      apply Job.next p l rfl hF (lt_of_le_of_ne hn he) hc
      intro q he hn' safe'
      exact ih _ (he.trans_eq h) q hn' safe' rfl
  exact a.select (p := P) v z safe (fun m he h => go m (by omega) (by simpa [he] using h))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-! # Restricting a named surface record to a local region -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open scoped Classical
variable {F T V E X J L K N J' L' : Type} {r t : ℕ}
  (R : Reference J L N V E T X)

def Reference.region (vertex : J' ↪ V) (edge : L' ↪ E) : Reference J' L' N V E T X :=
  ⟨vertex, edge, R.name, R.key, R.ext, R.empty⟩

def Reference.world := R.region (.refl V) (.refl E)

variable {R} {R' : Reference J' L' N V E T X} {β : V ⊕ ℕ → K}
  {s : Stage F r t T V E X}

theorem Represents.change {u : s.St} {a : Entry F r t K N}
    (h : Represents R β s.hidden u a)
    (hk : R.key = R'.key) (hn : R.name = R'.name) (he : R.ext = R'.ext) :
    Represents R' β s.hidden u a :=
  ⟨h.pos, h.left, h.right, h.role, hn ▸ h.name, h.named, h.known, he ▸ hk ▸ h.label⟩

structure View (G : Record F r t V E K N) (f : J ↪ V) (g : L ↪ E)
    (a : Record F r t J L K N) : Prop where
  rows : ∀ i, G.rows (f i) = a.rows i
  ports : ∀ i, G.ports (f i) = (a.ports i).map (Prod.map g id)
  level : ∀ j, G.level (g j) = a.level j
  footprint : ∀ i, G.footprint (f i) = a.footprint i

variable {G : Record F r t V E K N} {a : Record F r t J L K N}

theorem Matches.view (h : Matches R'.world β s G)
    (v : View G R.vertex R.edge a)
    (hk : R'.key = R.key) (hn : R'.name = R.name) (he : R'.ext = R.ext) :
    Matches R β s a := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => h.known (R.vertex i)⟩
  · rw [← v.rows]
    exact (h.rows (R.vertex i)).imp fun u _ h => h.change (s := s) hk hn he
  · rw [← v.ports]
    have hc := h.ports (R.vertex i)
    change _ = (G.ports (R.vertex i)).map id at hc
    rwa [List.map_id] at hc
  · exact (h.level _).trans (v.level _)
  · exact (h.footprint _).trans (v.footprint _)

theorem View.unique {f : J ↪ V} {g : L ↪ E} {b : Record F r t J L K N}
    (h : View G f g a) (i : View G f g b) : a = b := by
  obtain ⟨ar, ap, al, af⟩ := a
  obtain ⟨br, bp, bl, bf⟩ := b
  congr 1
  · exact funext fun j => (h.rows j).symm.trans (i.rows j)
  · funext j
    exact (g.injective.prodMap Function.injective_id).list_map ((h.ports j).symm.trans (i.ports j))
  · exact funext fun j => (h.level j).symm.trans (i.level j)
  · exact funext fun j => (h.footprint j).symm.trans (i.footprint j)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-!
# Independent scripts on disjoint regions

A wave of local scripts acts by a product of its kernels. Sequential
execution proves this identity, allocating fresh keys in command order.
Each command's output is unaffected by the other commands.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open Finset
open scoped Classical

structure Command (F : Type) [Field F] (r t : ℕ) (T V E X K N : Type)
    (P g H U M D : ℕ) (key : V → X → ℕ) where
  vertices : Type
  edges : Type
  ref : Reference vertices edges N V E T X
  shared : ref.key = key
  input : Record F r t vertices edges K N
  action : Script F r t vertices edges K N
  start : vertices
  pos : F
  runs : action.Runs input P g H U M D start pos

variable {F T V E X K N : Type} [Field F] {r t P g H U M D n : ℕ}
  {key : V → X → ℕ} {src dst : E → V}

local notation "Cmd" => Command F r t T V E X K N P g H U M D key
local notation "St" => Stage F r t T V E X

def Command.target (c : Cmd) := (c.ref.vertex c.start, c.pos)

omit [Field F] in
theorem Outside.rekey {B : Set V} {A : Set E} {a b : St} {β γ : V ⊕ ℕ → K}
    {add : List (K × ℕ)} {left right : V → X → ℕ}
    (h : Outside B A left a b β γ add) (he : left = right) : Outside B A right a b β γ add :=
  he ▸ h

namespace Wave

variable (C : Fin n → Command F r t T V E X K N P g H U M D key)

def vertices : Set V := {v | ∃ i, v ∈ Set.range (C i).ref.vertex}
def edges : Set E := {v | ∃ i, v ∈ Set.range (C i).ref.edge}

structure Separate : Prop where
  vertex : ∀ i j, i ≠ j → Disjoint (Set.range (C i).ref.vertex) (Set.range (C j).ref.vertex)
  edge : ∀ i j, i ≠ j → Disjoint (Set.range (C i).ref.edge) (Set.range (C j).ref.edge)

abbrev Index : Type := ∀ i, (C i).action.I

def fresh (a : Index C) := (List.ofFn fun i => (C i).action.fresh (a i)).flatten

/-- Witnesses where each fresh key was created, in command order. -/
def Execution : {n : ℕ} → (C : Fin n → Cmd) → Index C →
    St → St → (V ⊕ ℕ → K) → (V ⊕ ℕ → K) → Prop
  | 0, _, _, s, q, β, γ => s = q ∧ β = γ
  | _ + 1, C, a, s, q, β, γ =>
      ∃ p β', Update P g H U (C 0).ref β β' s p ((C 0).action.result (a 0))
          ((C 0).action.fresh (a 0)) ∧ Execution (Fin.tail C) (Fin.tail a) p q β' γ

structure Finish (s q : St) (β γ : V ⊕ ℕ → K) (a : Index C) : Prop where
  history : Execution C a s q β γ
  reach : s.Reach P g H U q
  valid : q.Valid U
  calm : Calm q
  pending : Local.pending q ⊆ Local.pending s \ Set.range (Command.target ∘ C)
  outside : Outside (vertices C) (edges C) key s q β γ (fresh C a)
  result : ∀ i, Matches (C i).ref γ q ((C i).action.result (a i))

private theorem layout_of_reach {s q : St} (h : s.Reach P g H U q) (hl : s.Layout src dst g) :
    q.Layout src dst g := by
  induction h with
  | refl => exact hl
  | tail _ step ih => exact step.layout ih

variable [Fintype V] [Fintype E]

/-- Local results, scalar weights and independently chosen indices work
simultaneously for all values of the ordinary parameters. -/
theorem execute (h : Separate C) (s : St) (β : V ⊕ ℕ → K)
    (hin : ∀ i, Matches (C i).ref β s (C i).input) (hl : s.Layout src dst g)
    (hv : s.Valid U) (hr : ∀ q, s.Reach P g H U q → q.Room M D) (hc : Calm s) :
    ∃ (q : Index C → St) (γ : Index C → V ⊕ ℕ → K),
      (∀ a, Finish C s (q a) β (γ a) a) ∧
      ∀ x, s.value P x = ∑ a, (∏ i, (C i).action.weight (a i)) * (q a).value P x := by
  induction n generalizing s β with
  | zero =>
    refine ⟨fun _ => s, fun _ => β, fun a => ?_, by simp⟩
    refine ⟨⟨rfl, rfl⟩, .refl, hv, hc, by simp, ?_, fun i => i.elim0⟩
    simp only [fresh, List.ofFn_zero, List.flatten_nil]
    exact ⟨rfl, fun _ _ => rfl, fun i => i.elim0, fun _ _ => rfl, fun _ _ => rfl,
      id, fun _ => rfl, fun _ _ _ => rfl, fun i _ => ((s.scene.cell i).pull_id).symm⟩
  | succ n ih =>
    let B := C 0
    let R := Fin.tail C
    obtain ⟨p, γ, hp, eq⟩ := B.runs B.ref β s src dst (hin 0) hl hv hr hc
    have hs : Separate R :=
      ⟨fun i j hn => h.vertex _ _ (Fin.succ_injective _ |>.ne hn),
        fun i j hn => h.edge _ _ (Fin.succ_injective _ |>.ne hn)⟩
    have he (j : B.action.I) (i : Fin n) : Matches (R i).ref (γ j) (p j) (R i).input := by
      have out := (hp j).1.outside.rekey (B.shared.trans (R i).shared.symm)
      apply (hin i.succ).outside out
      · exact fun v => Set.disjoint_left.mp (h.vertex i.succ 0 (Fin.succ_ne_zero _)) ⟨v, rfl⟩
      · exact fun e => Set.disjoint_left.mp (h.edge i.succ 0 (Fin.succ_ne_zero _)) ⟨e, rfl⟩
    have run (j : B.action.I) :=
      ih R hs (p j) (γ j) (he j) (layout_of_reach (hp j).1.reach hl) (hp j).1.valid
        (fun y hy => hr y ((hp j).1.reach.trans hy)) (hp j).2.1
    choose q δ hq hval using run
    refine ⟨fun a => q (a 0) (Fin.tail a), fun a => δ (a 0) (Fin.tail a), ?_, ?_⟩
    · intro a
      obtain ⟨h₁, _, pending₁⟩ := hp (a 0)
      have h₂ := hq (a 0) (Fin.tail a)
      refine ⟨⟨_, _, h₁, h₂.history⟩, h₁.reach.trans h₂.reach, h₂.valid, h₂.calm, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨hx, hrest⟩ := h₂.pending hx
        obtain ⟨hx, hhead⟩ := pending₁ hx
        refine ⟨hx, ?_⟩
        rintro ⟨i, rfl⟩
        induction i using Fin.cases with
        | zero => exact hhead rfl
        | succ i => exact hrest ⟨i, rfl⟩
      · have a₁ := h₁.outside.mono (B' := vertices C) (A' := edges C)
          (fun _ h => ⟨0, h⟩) (fun _ h => ⟨0, h⟩)
        rw [B.shared] at a₁
        have a₂ := h₂.outside.mono (B' := vertices C) (A' := edges C)
          (fun _ ⟨i, h⟩ => ⟨i.succ, h⟩) (fun _ ⟨i, h⟩ => ⟨i.succ, h⟩)
        rw [fresh, List.ofFn_succ, List.flatten_cons]
        exact a₁.trans a₂
      · intro i
        induction i using Fin.cases with
        | zero =>
          have out := h₂.outside.rekey B.shared.symm
          apply h₁.match'.outside out
          · rintro v ⟨i, hi⟩
            exact Set.disjoint_left.mp (h.vertex i.succ 0 (Fin.succ_ne_zero _)) hi ⟨v, rfl⟩
          · rintro e ⟨i, hi⟩
            exact Set.disjoint_left.mp (h.edge i.succ 0 (Fin.succ_ne_zero _)) hi ⟨e, rfl⟩
        | succ i => exact h₂.result i
    · intro x
      rw [eq x, ← (Fin.consEquiv (fun i => (C i).action.I)).sum_comp, Fintype.sum_prod_type]
      apply sum_congr rfl
      intro j _
      rw [hval, mul_sum]
      apply sum_congr rfl
      intro l _
      simp only [show Fin.consEquiv (fun i => (C i).action.I) (j, l) = Fin.cons j l from rfl,
        Fin.prod_univ_succ, mul_assoc]
      rfl

end Wave
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

section
/-!
# A key stays local in a wave

Every ordinary key seen after a wave was either already present
within the same region or created there. New addresses in each
script correspond to a consecutive interval in the global stack.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open scoped Classical
variable {F T V E X K N J L : Type} [Field F] {r t P g H U M D n : ℕ}
  {key : V → X → ℕ} {β γ : V ⊕ ℕ → K}
  {s q : Stage F r t T V E X} {R : Reference J L N V E T X} {a : Record F r t J L K N}
  {f : List (K × ℕ)} {B : Set V} {A : Set E}

def Known (s : Stage F r t T V E X) := ∀ v j, j ∈ s.footprint v → available s.hidden.length j

private theorem Update.known (h : Update P g H U R β γ s q a f) (hs : Known s) : Known q := by
  intro v j hj
  by_cases hv : v ∈ Set.range R.vertex
  · obtain ⟨i, rfl⟩ := hv
    exact h.match'.known i j hj
  · exact h.outside.known j (hs v j (by rwa [h.outside.footprint v hv] at hj))

/-- The energy stored at a natural-number key. -/
def degree (ns : List ℕ) : V ⊕ ℕ → ℕ
  | .inl _ => 0
  | .inr i => (ns.reverse[i]?).getD 0

omit [Field F] in
theorem Outside.degree_old (h : Outside B A key s q β γ f) {j : V ⊕ ℕ}
    (hj : available s.hidden.length j) : degree q.hidden j = degree s.hidden j := by
  cases j with
  | inl => rfl
  | inr i =>
    change i < s.hidden.length at hj
    simp only [degree, h.history, List.reverse_append, List.reverse_reverse]
    rw [List.getElem?_append_left (by simpa using hj)]

omit [Field F] in
private theorem Outside.degree_new (h : Outside B A key s q β γ f) (i : Fin f.length) :
    degree q.hidden (.inr (s.hidden.length + i.val) : V ⊕ ℕ) = (f.get i).2 := by
  simp only [degree, h.history, List.reverse_append, List.reverse_reverse]
  rw [List.getElem?_append_right (by simp)]
  simp

private theorem Update.fresh {j : V ⊕ ℕ} (h : Update P g H U R β γ s q a f)
    (hold : ¬ available s.hidden.length j) (hnew : available q.hidden.length j) :
    ∃ i : Fin f.length, j = .inr (s.hidden.length + i.val) ∧
      (γ j, degree q.hidden j) = f.get i := by
  cases j with
  | inl => exact (hold trivial).elim
  | inr j =>
    simp only [available, h.outside.length] at hold hnew
    let i : Fin f.length := ⟨j - s.hidden.length, by omega⟩
    have hi : j = s.hidden.length + i.val := by dsimp [i]; omega
    refine ⟨i, congrArg _ hi, ?_⟩
    rw [hi, h.outside.new, h.outside.degree_new]

namespace Wave

variable {C : Fin n → Command F r t T V E X K N P g H U M D key} {a : Index C}

def Together (C : Fin n → Command F r t T V E X K N P g H U M D key) (v w : V) :=
  v = w ∨ ∃ i, v ∈ Set.range (C i).ref.vertex ∧ w ∈ Set.range (C i).ref.vertex

/-- Each key present in a region has an old origin in that same region
or a fresh origin in the script for it. The offset is common to all
keys introduced by any one script. -/
def Origins (C : Fin n → Command F r t T V E X K N P g H U M D key) (a : Index C)
    (s q : Stage F r t T V E X) (β γ : V ⊕ ℕ → K) : Prop :=
  ∃ offset : Fin n → ℕ, ∀ v j, j ∈ q.footprint v →
    (∃ w, Together C v w ∧ j ∈ s.footprint w ∧ γ j = β j ∧ degree q.hidden j = degree s.hidden j) ∨
    ∃ i, v ∈ Set.range (C i).ref.vertex ∧ ∃ k : Fin ((C i).action.fresh (a i)).length,
      j = .inr (offset i + k.val) ∧ (γ j, degree q.hidden j) = ((C i).action.fresh (a i)).get k

theorem Execution.origins {keys : V → X → X → Prop} {ext : T → X → X → Prop}
    (h : Execution C a s q β γ) (sep : Separate C) (ctrl : s.Controls keys ext)
    (known : Known s) : Origins C a s q β γ := by
  induction n generalizing s β with
  | zero =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Fin.elim0, fun v j hj => .inl ⟨v, .inl rfl, hj, rfl, rfl⟩⟩
  | succ n ih =>
    obtain ⟨p, δ, head, tail⟩ := h
    have sep' : Separate (Fin.tail C) :=
      ⟨fun i j hn => sep.vertex _ _ ((Fin.succ_injective _).ne hn),
        fun i j hn => sep.edge _ _ ((Fin.succ_injective _).ne hn)⟩
    obtain ⟨offset, h₁⟩ := ih tail sep' (head.reach.controls ctrl) (head.known known)
    refine ⟨Fin.cons s.hidden.length offset, fun v j hj => ?_⟩
    rcases h₁ v j hj with ⟨w, hvw, hw, hγ, he⟩|⟨i, hv, k, hj, hγ⟩
    · rcases hvw with rfl|⟨i, hv, hw'⟩
      · rcases head.outside.origin head.reach ctrl known hw with ⟨w, hv, hj⟩|⟨hv, hj⟩
        · have ho := known w _ hj
          refine .inl ⟨w, ?_, hj, hγ.trans (head.outside.old _ ho), he.trans (head.outside.degree_old ho)⟩
          exact hv.imp_right (fun h => ⟨0, h⟩)
        · obtain ⟨k, hk, heq⟩ := head.fresh hj (head.known known _ _ hw)
          refine .inr ⟨0, hv, k, ?_, ?_⟩
          · simpa only [Fin.cons_zero] using hk
          · rw [hγ, he]; exact heq
      · have out := Set.disjoint_left.mp (sep.vertex i.succ 0 (Fin.succ_ne_zero i)) hw'
        rw [head.outside.footprint w out] at hw
        have ho := known w _ hw
        exact .inl ⟨w, .inr ⟨i.succ, hv, hw'⟩, hw, hγ.trans (head.outside.old _ ho),
          he.trans (head.outside.degree_old ho)⟩
    · exact .inr ⟨i.succ, hv, k, by simpa only [Fin.cons_succ] using hj, hγ⟩

end Wave
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Sphere.Control.Update -/

/-!
# Reusing short key names

Each private selector starts with the color of its home cell. Fresh
residue names include a wave number and a crossing ordinal. An
available separation radius shrinks by twice the region diameter per
wave. Global uniqueness of the short names is unnecessary.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open scoped Classical
variable {F T V E X K N : Type} {r t P g H U M D n Q W : ℕ}

abbrev Stamp (Q W U : ℕ) := Fin Q × Option (Fin W × Fin (U + 1))

def created (color : V → Fin Q) (i : Fin W) (v : V) (k : ℕ) : Stamp Q W U :=
  (color v, some (i, ⟨min k U, by omega⟩))

def earlier (n : ℕ) (a : Stamp Q W U) : Prop :=
  ∀ i, a.2 = some i → i.1.val < n

theorem earlier.created (color : V → Fin Q) (i : Fin W) (v : V) (k : ℕ) :
    earlier (i.val + 1) (Local.created (U := U) color i v k) := by
  rintro _ h
  cases Option.some.inj h
  exact Nat.lt_succ_self _

theorem earlier.ne_created (color : V → Fin Q) (i : Fin W) {s : Stamp Q W U}
    (h : earlier i.val s) (v : V) (k : ℕ) : s ≠ Local.created color i v k := by
  rintro rfl
  exact Nat.lt_irrefl _ (h _ rfl)

def Distinct (near : V → V → Prop) (s : Stage F r t T V E X) (β : V ⊕ ℕ → K) : Prop :=
  ∀ v w, near v w → ∀ j ∈ s.footprint v, ∀ k ∈ s.footprint w, β j = β k → j = k

structure Clean (near : V → V → Prop) (s : Stage F r t T V E X)
    (β : V ⊕ ℕ → Stamp Q W U) (i : ℕ) : Prop where
  distinct : Distinct near s β
  old : ∀ v j, j ∈ s.footprint v → earlier i (β j)

namespace Wave
variable [Field F] {key : V → X → ℕ} {s q : Stage F r t T V E X}
  {β γ : V ⊕ ℕ → Stamp Q W U}
  {C : Fin n → Command F r t T V E X (Stamp Q W U) N P g H U M D key} {a : Index C}

theorem Origins.clean (h : Origins C a s q β γ)
    {outer inner : V → V → Prop} (color : V → Fin Q) (wave : Fin W)
    (old : Clean outer s β wave.val)
    (unique : ∀ v w, outer v w → color v = color w → v = w)
    (room : ∀ v w v' w', inner v w → Together C v v' → Together C w w' → outer v' w')
    (root : Fin n ↪ V) (home : ∀ i, root i ∈ Set.range (C i).ref.vertex)
    (fresh : ∀ i, (C i).action.Ordered (created color wave (root i)) 0 U) :
    Clean inner q γ (wave.val + 1) := by
  obtain ⟨o, ho⟩ := h
  have from_key (v j) (hj : j ∈ q.footprint v) :
      (∃ w, Together C v w ∧ j ∈ s.footprint w ∧ γ j = β j) ∨
      ∃ i k, Together C v (root i) ∧ k < U ∧ j = .inr (o i + k) ∧
        γ j = created color wave (root i) k := by
    rcases ho v j hj with ⟨w, hw, hm, hg, _⟩ | ⟨i, hi, k, hk, hg⟩
    · exact .inl ⟨w, hw, hm, hg⟩
    · obtain ⟨hb, he⟩ := fresh i (a i)
      simp only [zero_add] at hb he
      exact .inr ⟨i, k.val, .inr ⟨i, hi, home i⟩, k.isLt.trans_le hb, hk,
        (congrArg Prod.fst hg).trans (he k)⟩
  constructor
  · intro v w hw j hj k hk he
    rcases from_key v j hj with ⟨a, ha, hb, hc⟩ | ⟨i, l, ha, hb, hi, hc⟩ <;>
      rcases from_key w k hk with ⟨b, ha', hb', hc'⟩ | ⟨i', l', ha', hb', hi', hc'⟩
    · exact old.distinct _ _ (room _ _ _ _ hw ha ha') _ hb _ hb' (hc.symm.trans (he.trans hc'))
    · exact (earlier.ne_created color wave (old.old _ _ hb) _ _ (hc.symm.trans (he.trans hc'))).elim
    · exact (earlier.ne_created color wave (old.old _ _ hb') _ _ (hc'.symm.trans (he.symm.trans hc))).elim
    · have e := hc.symm.trans (he.trans hc')
      have root_eq := unique _ _ (room _ _ _ _ hw ha ha') (congrArg Prod.fst e)
      have eq := root.injective root_eq
      have hval := congrArg (fun x => x.2.val) (Option.some.inj (congrArg Prod.snd e))
      change min l U = min l' U at hval
      rw [min_eq_left hb.le, min_eq_left hb'.le] at hval
      rw [hi, hi', eq, hval]
  · intro v j hj
    rcases from_key v j hj with ⟨w, _, hm, hg⟩ | ⟨i, k, _, _, _, hg⟩
    · rw [hg]
      exact fun _ he => Nat.lt_succ_of_lt (old.old _ _ hm _ he)
    · rw [hg]
      exact earlier.created _ _ _ _

end Wave
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-!
# Updating a global record by disjoint regional scripts

A touched vertex or seam takes the data returned by its unique
region. The port list never changes. All other records pass through.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Wave

open scoped Classical
variable {I V A : Type} {J : I → Type}

def write (addr : ∀ i, J i ↪ V) (old : V → A) (data : ∀ i, J i → A) : V → A :=
  Function.extend (fun t : Σ i, J i => addr t.1 t.2) (fun t => data t.1 t.2) old

theorem write_at (addr : ∀ i, J i ↪ V) (old : V → A) (data : ∀ i, J i → A)
    (h : ∀ i j, i ≠ j → Disjoint (Set.range (addr i)) (Set.range (addr j)))
    (i : I) (v : J i) : write addr old data (addr i v) = data i v := by
  have hinj : Function.Injective (fun t : Σ i, J i => addr t.1 t.2) := by
    rintro ⟨i, v⟩ ⟨j, w⟩ eq
    have he : i = j := by
      by_contra hn
      exact Set.disjoint_left.mp (h i j hn) ⟨v, rfl⟩ ⟨w, eq.symm⟩
    subst j
    rw [show v = w from (addr i).injective eq]
  exact hinj.extend_apply _ _ ⟨i, v⟩

theorem write_away (addr : ∀ i, J i ↪ V) (old : V → A) (data : ∀ i, J i → A)
    (v : V) (h : ¬ ∃ i, v ∈ Set.range (addr i)) : write addr old data v = old v := by
  apply Function.extend_apply'
  rintro ⟨⟨i, j⟩, e⟩
  exact h ⟨i, j, e⟩

variable {F T E X K N : Type} [Field F] {r t P g H U M D n : ℕ} {key : V → X → ℕ}
  (C : Fin n → Command F r t T V E X K N P g H U M D key)
  (G : Record F r t V E K N)

def update (i : Index C) : Record F r t V E K N where
  rows := write (fun j => (C j).ref.vertex) G.rows (fun j => ((C j).action.result (i j)).rows)
  ports := G.ports
  level := write (fun j => (C j).ref.edge) G.level (fun j => ((C j).action.result (i j)).level)
  footprint := write (fun j => (C j).ref.vertex) G.footprint
    (fun j => ((C j).action.result (i j)).footprint)

variable {J' L' : Type} (R : Reference J' L' N V E T X)

structure Prepared : Prop where
  separate : Separate C
  key_eq : R.key = key
  name_eq : ∀ i, (C i).ref.name = R.name
  ext_eq : ∀ i, (C i).ref.ext = R.ext
  views : ∀ i, View G (C i).ref.vertex (C i).ref.edge (C i).input

variable {C G R} {s q : Stage F r t T V E X} {β γ : V ⊕ ℕ → K} {a : Index C}

theorem Prepared.inputs (h : Prepared C G R) (e : Matches R.world β s G) :
    ∀ i, Matches (C i).ref β s (C i).input :=
  fun i => e.view (h.views i) (h.key_eq.trans (C i).shared.symm) (h.name_eq i).symm (h.ext_eq i).symm

theorem Prepared.outputs (h : Prepared C G R) (e : Matches R.world β s G)
    (done : Finish C s q β γ a) : Matches R.world γ q (update C G a) := by
  have out := done.outside.rekey h.key_eq.symm
  obtain ⟨π, hb, hk, hw⟩ := out.project
  have vertex (v : V) :
      List.Forall₂ (Represents R.world γ q.hidden) (q.scene.cell v).stations ((update C G a).rows v) ∧
      (q.footprint v).image γ = (update C G a).footprint v ∧
      ∀ j ∈ q.footprint v, available q.hidden.length j := by
    by_cases hv : v ∈ vertices C
    · obtain ⟨i, j, rfl⟩ := hv
      unfold update
      simp only [write_at _ _ _ h.separate.vertex i j]
      refine ⟨?_, (done.result i).footprint j, (done.result i).known j⟩
      exact ((done.result i).rows j).imp fun _ _ hx =>
        hx.change (s := q) ((C i).shared.trans h.key_eq.symm) (h.name_eq i) (h.ext_eq i)
    · unfold update
      simp only [write_away _ _ _ v hv]
      rw [hw v hv, out.footprint v hv]
      refine ⟨?_, ?_, fun j hj => out.known j (e.known v j hj)⟩
      · change List.Forall₂ _ (List.map _ _) _
        rw [List.forall₂_map_left_iff]
        exact (e.rows v).imp (fun _ _ h' => Represents.project (R := R.world) out π hb hk h')
      · rw [← e.footprint]
        exact Finset.image_congr fun j hj => out.old j (e.known v j hj)
  refine ⟨fun v => (vertex v).1, ?_, ?_, fun v => (vertex v).2.1, fun v => (vertex v).2.2⟩
  · intro v
    exact (congrFun done.reach.ports_eq v).trans (e.ports v)
  · intro j
    change q.scene.level j = (update C G a).level j
    simp only [update]
    by_cases hj : j ∈ edges C
    · obtain ⟨i, k, rfl⟩ := hj
      rw [write_at _ _ _ h.separate.edge i k]
      exact (done.result i).level k
    · rw [write_away _ _ _ j hj, out.level j hj]
      exact e.level j

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Wave
end

/-!
# Wiring programs independent of station tables

A program is selected using the sizes of the marks and the local
one-species wiring rule. These are bounded independently of the
number of species and of the working field.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale

open Sphere Routing.Private Finset
open scoped Classical
variable {F K T E X : Type} [Field F] [Field K] [Algebra K F] {ℓ D g b d m : ℕ}

/-- Information on which the two-sphere program is allowed to depend. -/
abbrev Pattern (K : Type) (D g n : ℕ) :=
  Σ s : Fin (100 * D + 1), Σ p : Fin (2 * g + 1),
    Σ w : {u : Fin (s.val + p.val) → Fin (n + 1) // (∑ i, 4 * (u i).val) ≤ n},
      Plant.Bits (fun i => (w.val i).val) → K

def Pattern.template (p : Pattern K D g (probes ℓ D)) (F : Type) [Field F] (r : ℕ) :
    Template K F Unit Unit Unit r where
  stations := p.1.val
  ports := p.2.1.val
  label _ := ()
  seam _ := ()
  width i := (p.2.2.1.val i).val
  weight _ _ _ := 0
  rule := p.2.2.2

def Pattern.patch (p : Pattern K D g (probes ℓ D)) (h : Ready K ℓ D g m b d) :
    (p.template F (d * b)).Patch m (probes ℓ D) (rate ℓ D) :=
  (h F _ _ _ inferInstance inferInstance _ p.2.2.1.2
    (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.1.isLt)).some

def pattern (u : Template K F T E X (d * b)) (hw : (∑ i, 4 * u.width i) ≤ probes ℓ D)
    (hs : u.stations ≤ 100 * D) (hp : u.ports ≤ 2 * g) : Pattern K D g (probes ℓ D) :=
  ⟨⟨_, Nat.lt_succ_of_le hs⟩, ⟨_, Nat.lt_succ_of_le hp⟩, ⟨fun i => ⟨u.width i, by
    have := (single_le_sum (fun j _ => Nat.zero_le (4 * u.width j)) (mem_univ i)).trans hw
    omega⟩, hw⟩, u.rule⟩

def canonical (h : Ready K ℓ D g m b d) (u : Template K F T E X (d * b))
    (hw : (∑ i, 4 * u.width i) ≤ probes ℓ D) (hs : u.stations ≤ 100 * D) (hp : u.ports ≤ 2 * g) :
    u.Patch m (probes ℓ D) (rate ℓ D) :=
  let v := (pattern u hw hs hp).patch (F := F) h
  ⟨v.pos, v.program, v.small, v.sound⟩

variable [Fintype K] (F)

/-- The pool has bounded cardinality even when the working extension
changes. Its entries can be arbitrary field tables. -/
def pool (h : Ready K ℓ D g m b d) : Finset (Program F (probes ℓ D) b d) :=
  univ.image (fun i : Pattern K D g (probes ℓ D) => (i.patch (F := F) h).program)

theorem pool_bound (h : Ready K ℓ D g m b d) :
    (pool F h).card ≤ Fintype.card (Pattern K D g (probes ℓ D)) := card_image_le

end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Sphere.Install.Ledger -/

/-! # Turning a diagram of packet wires into local sphere templates -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere Packing
open scoped Classical

variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}
  (P : Input F x y h D T r g W)

abbrev Occupied := ↥(univ.image P.place)

def packets := (ordered_packets P.diagram r P.width).choose

theorem packets_succ : P.packets.Ordered := (ordered_packets P.diagram r P.width).choose_spec.1

theorem packets_numbered : P.packets.Numbered := (ordered_packets P.diagram r P.width).choose_spec.2

abbrev Edges := P.packets.E

def stationRank : P.diagram.V → ℕ := P.ranks.elim (fun _ => 0) Prod.fst
def hostRank : P.V → ℕ := P.ranks.elim (fun _ => 0) Prod.snd
def nodeRank (v : P.diagram.V) := Nat.pair (P.hostRank (P.place v).1) (P.stationRank v)

def packetRank (e : P.Edges) : ℕ :=
  if h : P.ranks.isSome ∧ 0 < r then
    let u := P.packets.bits.symm (e, ⟨0, h.2⟩)
    Nat.pair (P.nodeRank (P.packets.src e))
      (Nat.pair (P.nodeRank (P.packets.dst e)) (ordinal P.diagram u / r))
  else 0

def grid : Grid P.diagram.V P.Edges P.Occupied where
  stationRank := P.stationRank
  cellRank c := P.hostRank c.val.1
  packetRank := P.packetRank
  src := P.packets.src
  dst := P.packets.dst
  cell v := ⟨P.place v, mem_image_of_mem _ (mem_univ _)⟩

theorem station_place (v : P.diagram.V) : (P.grid.cell v).val = P.place v := rfl

theorem contact (hr : 0 < r) (e : P.Edges) :
    let q := P.place (P.grid.src e)
    let p := P.place (P.grid.dst e)
    p.2 = q.2 ∧ (p.1 = q.1 ∨ p.1 ∈ P.adj q.1) := by
  obtain ⟨i, hi⟩ := P.packets.bits.surjective (e, ⟨0, hr⟩)
  have hs := P.packets.left i
  have ht := P.packets.right i
  rw [hi] at hs ht
  simpa only [grid, hs, ht] using P.edge i

theorem uses_card (v : P.diagram.V) : r * (P.grid.uses v).card ≤ P.diagram.arity v := by
  let A := ↥(P.grid.uses v) × Fin r
  let bit (p : A) := P.packets.bits.symm (p.1.val, p.2)
  let endpoint (p : A) : P.diagram.End :=
    if P.grid.src p.1.val = v then .inl (.inr (bit p)) else .inr (.inr (bit p))
  have hv (p : A) : P.diagram.station (endpoint p) = v := by
    have hs := P.packets.left (bit p)
    have ht := P.packets.right (bit p)
    simp only [bit, Equiv.apply_symm_apply] at hs ht
    unfold endpoint
    split_ifs with he
    · exact hs.symm.trans he
    · exact ht.symm.trans ((mem_filter.mp p.1.property).2.resolve_left he)
  let f (p : A) : {e // P.diagram.station e = v} := ⟨endpoint p, hv p⟩
  have hi : Function.Injective f := by
    intro p q he
    have eq : endpoint p = endpoint q := congrArg Subtype.val he
    have hb : bit p = bit q := by unfold endpoint at eq; split_ifs at eq <;> simpa using eq
    obtain ⟨hp, hq⟩ := Prod.mk.inj (P.packets.bits.symm.injective hb)
    exact Prod.ext (Subtype.ext hp) hq
  simpa only [A, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, P.diagram.degree,
    mul_comm] using Fintype.card_le_of_injective f hi

def unpack : (P.Edges → Fin r → Bool) ≃ (P.diagram.E → Bool) :=
  (Equiv.curry _ _ _).symm.trans (P.packets.bits.symm.arrowCongr (Equiv.refl _))

def weight (v : P.diagram.V) (p : Val x × Val y) (z : P.Edges → Fin r → Bool) :=
  P.diagram.vertex p.1 p.2 (P.unpack z) v

theorem local_weight : P.grid.LocalWeight P.weight := by
  intro v p s t he
  have hb (e : P.diagram.E) (h : P.diagram.source e = v ∨ P.diagram.target e = v) :
      P.unpack s e = P.unpack t e := by
    have hh : (P.packets.bits e).1 ∈ P.grid.uses v := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simpa only [grid, P.packets.left, P.packets.right] using h
    exact congrFun (he _ hh) (P.packets.bits e).2
  unfold weight Diagram.vertex
  apply congrArg₂ (P.diagram.table v).2.2
  · apply congrArg (bits (P.diagram.table v).1).symm
    funext i
    cases eq : P.diagram.src ⟨v, i⟩ with
    | inl _ => rfl
    | inr e => exact hb e (.inl (congrArg Sigma.fst (P.diagram.src.symm_apply_eq.mpr eq.symm)))
  · apply congrArg (bits (P.diagram.table v).2.1).symm
    funext i
    cases eq : P.diagram.dst ⟨v, i⟩ with
    | inl _ => rfl
    | inr e => exact hb e (.inr (congrArg Sigma.fst (P.diagram.dst.symm_apply_eq.mpr eq.symm)))

variable [Field F] (K : Type) [Field K] [Algebra K F]

theorem sew (s : Val x) (t : Val y) :
    (∑ z : P.grid.State r, ∏ c, (P.grid.template K P.weight c).eval (s, t) (fun e => (z e).val)) =
      P.diagram.eval s t := by
  refine (P.grid.sew K P.weight P.local_weight (s, t)).trans ?_
  exact Equiv.sum_comp P.unpack (fun z => ∏ v, P.diagram.vertex s t z v)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-!
# Size and energy of the installed templates

A cell's seam widths charge incident station widths. For a global bound
on station energy, each original vertex contributes its squared arity once.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere Packing
open scoped Classical

variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}
  (P : Input F x y h D T r g W)

private theorem stations_eq (c : P.Occupied) :
    P.grid.stations c = univ.filter fun v => P.place v = c.val := by
  ext v
  simp only [Grid.stations, mem_filter_univ, Subtype.ext_iff, station_place]

theorem stations_bound (c : P.Occupied) : (P.grid.stations c).card ≤ 100 * D := by
  simpa only [P.stations_eq, Fintype.card_subtype] using P.count c.val

theorem ports_bound (hr : 0 < r) (c : P.Occupied) : (P.grid.ports c).card ≤ 2 * g := by
  let N (p : P.Occupied) := univ.filter fun q : P.Occupied =>
    q.val.2 = p.val.2 ∧ q.val.1 ∈ P.adj p.val.1
  have sym p q (hq : q ∈ N p) : p ∈ N q := by
    obtain ⟨_, hx, ha⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_univ _, hx.symm, P.sym _ _ ha⟩
  have adj e (hne : P.grid.cell (P.grid.src e) ≠ P.grid.cell (P.grid.dst e)) :
      P.grid.cell (P.grid.dst e) ∈ N (P.grid.cell (P.grid.src e)) := by
    obtain ⟨hx, he | he⟩ := P.contact hr e
    · exact (hne (Subtype.ext (Prod.ext he.symm hx.symm))).elim
    · exact mem_filter.mpr ⟨mem_univ _, hx, he⟩
  have le : (N c).card ≤ (P.adj c.val.1).card := by
    apply card_le_card_of_injOn (fun p : P.Occupied => p.val.1)
    · exact fun p hp => (mem_filter.mp hp).2.2
    · intro p hp q hq he
      exact Subtype.ext (Prod.ext he ((mem_filter.mp hp).2.1.trans (mem_filter.mp hq).2.1.symm))
  exact (P.grid.ports_bound N sym adj c).trans (Nat.mul_le_mul_left 2 (le.trans (P.degree _)))

private theorem sum_number {I : Type} {rank : I → ℕ} (s : Finset I) (f : I → ℕ) :
    (∑ i, f (Grid.number rank s i).val) = ∑ i ∈ s, f i := by
  rw [Equiv.sum_comp (Grid.number rank s) (fun a => f a.val), sum_coe_sort]

theorem grid_width (c : P.Occupied) :
    (∑ i, P.grid.width c i) * r ≤ 200 * D * T := by
  let a := ∑ v ∈ P.grid.stations c, (P.grid.uses v).card
  have H : ∑ i, P.grid.width c i ≤ 2 * a := by
    rw [Fin.sum_univ_add]
    simp only [Grid.width, Grid.mark_label, Grid.mark_seam, Grid.label, Grid.seam]
    rw [sum_number _ (fun v => (P.grid.uses v).card),
      sum_number _ (fun s => (P.grid.carries s).card)]
    exact (Nat.add_le_add_left (P.grid.carries_le_uses c) _).trans_eq (two_mul a).symm
  have ha : r * a ≤ ∑ v ∈ P.grid.stations c, P.diagram.arity v := by
    dsimp only [a]
    rw [mul_sum]
    exact sum_le_sum fun v _ => P.uses_card v
  have hm : (∑ v ∈ P.grid.stations c, P.diagram.arity v) ≤ 100 * D * T := by
    have hm : (∑ v ∈ P.grid.stations c, (P.diagram.arity v : ℝ)) ≤ 100 * (D : ℝ) * T := by
      refine le_trans ?_ (P.mass c.val)
      rw [stations_eq, sum_filter, push]
      apply sum_le_sum
      intro v _
      by_cases hv : P.place v = c.val <;> simp [hv]
    exact_mod_cast hm
  calc
    _ ≤ (2 * a) * r := Nat.mul_le_mul_right _ H
    _ = 2 * (r * a) := by ac_rfl
    _ ≤ 2 * (100 * D * T) := Nat.mul_le_mul_left _ (ha.trans hm)
    _ = _ := by ring

private theorem scale_energy {I : Type} [Fintype I] (m : I → ℕ) (r : ℕ) :
    (∑ i, (↑(r * (8 * (m i) ^ 2) : ℕ) : ℝ)) * r = 8 * ∑ i, ((m i : ℝ) * r) ^ 2 := by
  rw [sum_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

theorem grid_energy (hr : 0 < r) (c : P.Occupied) :
    (∑ i, (↑(r * (8 * (P.grid.width c i) ^ 2) : ℕ) : ℝ)) ≤ 8 * (200 * (D : ℝ) * T) ^ 2 / r := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr hr)).mpr
  rw [scale_energy]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans (sum_sq_le_sq_sum_of_nonneg (fun i _ => by positivity))
  rw [← sum_mul]
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast P.grid_width c

theorem station_energy (hr : 0 < r) :
    (∑ c, ∑ i : Fin (P.grid.stations c).card,
      (↑(r * (8 * (P.grid.width c (Fin.castAdd _ i)) ^ 2) : ℕ) : ℝ)) ≤ 8 * W * T / r := by
  let m (v : P.diagram.V) := (P.grid.uses v).card
  let cost (v : P.diagram.V) : ℝ := ↑(r * (8 * (m v) ^ 2) : ℕ)
  have he : (∑ c, ∑ i : Fin (P.grid.stations c).card, cost (P.grid.label c i)) =
      ∑ v, cost v := by
    rw [← Equiv.sum_comp P.grid.labelEquiv cost, Fintype.sum_sigma]
    rfl
  simp only [Grid.width, Grid.mark_label]
  change (∑ c, ∑ i, cost (P.grid.label c i)) ≤ _
  rw [he]
  apply (le_div_iff₀ (Nat.cast_pos.mpr hr)).mpr
  unfold cost
  rw [scale_energy, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ P.squares
  apply sum_le_sum
  intro v _
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_comm]
  exact_mod_cast P.uses_card v

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Planting the wiring rule of each occupied input cell -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Finset Routing.Private
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g n m : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)

def externalBit (p : Val x × Val y) : slots x ⊕ slots y → Bool :=
  Sum.elim (bits x p.1) (bits y p.2)

theorem weight_external (v : P.diagram.V) (p q : Val x × Val y) (s : P.Edges → Fin (d * b) → Bool)
    (H : ∀ i, Packing.portEnd P.diagram i = v → externalBit p i = externalBit q i) :
    P.weight v p s = P.weight v q s := by
  unfold weight Diagram.vertex
  apply congrArg₂ (P.diagram.table v).2.2
  · apply congrArg (bits (P.diagram.table v).1).symm
    funext i
    cases eq : P.diagram.src ⟨v, i⟩ with
    | inr _ => rfl
    | inl j => exact H (.inl j) (congrArg Sigma.fst (P.diagram.src.symm_apply_eq.mpr eq.symm))
  · apply congrArg (bits (P.diagram.table v).2.1).symm
    funext i
    cases eq : P.diagram.dst ⟨v, i⟩ with
    | inr _ => rfl
    | inl j => exact H (.inr j) (congrArg Sigma.fst (P.diagram.dst.symm_apply_eq.mpr eq.symm))

variable [Field F] [Field K] [Algebra K F]

abbrev Kits (K : Type) [Field K] [Algebra K F] (m n : ℕ) (ε : ℝ) :=
  Template.Kits (P.grid.template K P.weight) m n ε

variable {L : Type} (p : P.Kits K m n ε) (tag : P.Occupied → Template.Name P.diagram.V n → L)

def initial (s : P.Occupied → Shape n b d) :
    Surface.Scene F (d * b) d L P.Occupied P.grid.Seam ((Val x × Val y) × Template.Keys p) :=
  ⟨Template.cells p tag s, P.grid.energy (d * b)⟩

private theorem sum_instances {I J S : Type} [i : Fintype I] [j : Fintype J] [s : Fintype S]
    {i' : Fintype I} {j' : Fintype J} {s' : Fintype S} {f : I → J → F} {r : S → F}
    (h : (∑ x ∈ @univ I i', ∑ y ∈ @univ J j', f x y) = ∑ z ∈ @univ S s', r z) :
    (∑ x ∈ @univ I i, ∑ y ∈ @univ J j, f x y) = ∑ z ∈ @univ S s, r z := by
  rwa [Subsingleton.elim i' i, Subsingleton.elim j' j, Subsingleton.elim s' s] at h

theorem eval_initial (x' : Val x) (y' : Val y) :
    ∑ s, ∑ z, (P.initial p tag s).value m ((x', y'), z) = P.diagram.eval x' y' := by
  have he (i : P.Occupied) (j : Fin (P.grid.ports i).card) :
      P.grid.energy (d * b) (P.grid.seam i j) =
        (P.grid.template K P.weight i).level (Fin.natAdd _ j) := by
    exact congrArg (fun v : Finset P.Edges => (d * b) * (8 * v.card ^ 2)) (P.grid.mark_seam i j).symm
  have H := Template.eval_cells p tag (P.grid.energy (d * b)) he (x', y')
  refine Eq.trans ?_ (P.sew K x' y')
  exact sum_instances (I := P.Occupied → Shape n b d) (J := Template.Keys p) (S := P.grid.State (d * b)) H

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-!
# Initial motion stage

Every occupied cell has a vacuum collector. Original immobile stations
are named collectors. The only initial selector reads occur at the
auxiliary marks and the vacuum collector of the same cell.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Finset Routing.Private
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g n m : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)

def tag (c : P.Occupied) : Template.Name P.diagram.V n → Tag P.Occupied P.diagram.V
  | .inl v => if P.mobile v then ⟨.active 0, none, ∅⟩ else ⟨.collector, some v, ∅⟩
  | .inr none => ⟨.collector, none, {Sum.inl c}⟩
  | .inr (some _) => ⟨.residue, none, {Sum.inl c}⟩

variable [Field F] [Field K] [Algebra K F] (p : P.Kits K m n ε) (s : P.Occupied → Shape n b d)

def plant : Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam ((Val x × Val y) × Template.Keys p) where
  hidden := []
  scene := P.initial p P.tag s
  hits _ := 0
  expired := 0
  footprint c := {Sum.inl c}

theorem eval_plant (v : Val x) (w : Val y) :
    ∑ s, ∑ z, (P.plant p s).value m ((v, w), z) = P.diagram.eval v w :=
  P.eval_initial p P.tag v w

variable (c : P.Occupied)

theorem plant_stations : ((P.plant p s).scene.cell c).stations =
    Template.collectorAt p P.tag s c ::
      (List.ofFn (Template.auxAt p P.tag s c) ++ List.ofFn (Template.originalAt p P.tag c)) :=
  Template.cells_stations p P.tag s c

theorem plant_ports : ((P.plant p s).ports c).map Prod.fst = List.ofFn (P.grid.seam c) := by
  change ((Template.cells p P.tag s c).ports.map Prod.fst) = _
  rw [Template.cells_ports, List.map_ofFn]
  rfl

theorem plant_edges : (P.plant p s).edges c = P.grid.ports c := by
  change (((P.plant p s).ports c).map Prod.fst).toFinset = _
  rw [plant_ports]
  ext e
  rw [List.mem_toFinset, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact (Grid.number P.grid.seamRank (P.grid.ports c) i).property
  · intro he
    exact P.grid.seam_installed c e (by simpa only [Grid.ports, mem_filter, mem_univ, true_and] using he)

theorem plant_layout (hr : 0 < d * b) :
    (P.plant p s).Layout (fun e => e.val.1) (fun e => e.val.2) (2 * g) where
  loopless e := e.property.1
  incident c e := by
    have he := P.plant_edges p s c
    rw [← List.mem_toFinset]
    change e ∈ (P.plant p s).edges c ↔ _
    rw [he]
    simp only [Grid.ports, mem_filter, mem_univ, true_and]
  unique c := by
    rw [plant_ports, List.nodup_ofFn]
    exact Subtype.val_injective.comp (Grid.number P.grid.seamRank (P.grid.ports c)).injective
  degree c := by
    rw [← List.length_map (f := Prod.fst), plant_ports, List.length_ofFn]
    exact P.ports_bound hr c

theorem plant_cases (u : (P.plant p s).St) (hu : u ∈ ((P.plant p s).scene.cell c).stations) :
    u = Template.collectorAt p P.tag s c ∨
      (∃ i, Template.auxAt p P.tag s c i = u) ∨ ∃ i, Template.originalAt p P.tag c i = u := by
  unfold Stage.St plant at u hu
  change u ∈ (Template.cells p P.tag s c).stations at hu
  rwa [Template.cells_stations, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_ofFn] at hu

theorem plant_clock (u : (P.plant p s).St) (hu : u ∈ ((P.plant p s).scene.cell c).stations) :
    u.label.role.clock = 0 := by
  rcases P.plant_cases p s c u hu with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rfl
  · rfl
  · change (P.tag (n := n) c (.inl (P.grid.label c i))).role.clock = 0
    by_cases h : P.mobile (P.grid.label c i) <;> simp [tag, h, Role.clock]

theorem plant_valid (U : ℕ) : (P.plant p s).Valid U where
  distinct c := Template.cells_positions p P.tag s c
  collector c := ⟨Template.collectorAt p P.tag s c, by rw [P.plant_stations]; exact List.mem_cons_self .., rfl⟩
  bound c u h := by rw [P.plant_clock p s c u h]; exact Nat.zero_le _
  focus c u h hn := (hn (P.plant_clock p s c u h)).elim

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Initial motion budgets, including the reserve of every active station -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Finset Routing.Private
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g n m : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)
  [Field F] [Field K] [Algebra K F] (p : P.Kits K m n ε) (s : P.Occupied → Shape n b d)

def reserve (D b d n m H : ℕ) := (2 * m * H) * (100 * D) + n * (m * (d * b) + d * (energyConstant * b ^ 2))

theorem plant_length (c : P.Occupied) :
    ((P.plant p s).scene.cell c).stations.length ≤ 100 * D + n + 1 := by
  change (Template.cells p P.tag s c).stations.length ≤ _
  rw [Template.cells_stations, List.length_cons, List.length_append, List.length_ofFn, List.length_ofFn]
  have h := P.stations_bound c
  change n + (P.grid.stations c).card + 1 ≤ _
  omega

theorem plant_zero (H : ℕ) : ((P.plant p s).ledger m H).clock = 0 := by
  apply sum_eq_zero
  intro c _
  unfold Stage.tally
  apply List.sum_eq_zero
  rintro i hi
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
  exact P.plant_clock p s c u hu

private theorem tally (f : Role → ℕ → ℕ) (c : P.Occupied) :
    (P.plant p s).tally m f c = f .collector 0 +
      ((∑ i, f .residue (m * ((s c).1 i).val + ((s c).2 i).val)) +
       ∑ i : Fin (P.grid.stations c).card,
         f (P.tag (n := n) c (.inl (P.grid.label c i))).role
           (m * ((d * b) * (8 * P.grid.width c (Fin.castAdd _ i) ^ 2)))) := by
  unfold Stage.tally
  change ((Template.cells p P.tag s c).stations.map (fun v => f v.label.role (energyOf m v))).sum = _
  rw [Template.cells_stations]
  simp only [List.map_cons, List.map_append, List.map_ofFn, List.sum_cons, List.sum_append, List.sum_ofFn]
  rfl

theorem initial_sum (H : ℕ) (c : P.Occupied) :
    let a := (P.plant p s).ledger m H
    a.mobile c + a.collected c ≤ reserve D b d n m H + m *
      ∑ i : Fin (P.grid.stations c).card, (d * b) * (8 * P.grid.width c (Fin.castAdd _ i) ^ 2) := by
  let role i := (P.tag (n := n) c (.inl (P.grid.label c i))).role
  let E (i : Fin (P.grid.stations c).card) := m * ((d * b) * (8 * P.grid.width c (Fin.castAdd _ i) ^ 2))
  let B i := m * ((s c).1 i).val + ((s c).2 i).val
  have aux : (∑ i, B i) ≤ n * (m * (d * b) + d * (energyConstant * b ^ 2)) := calc
    _ ≤ ∑ _ : Fin n, (m * (d * b) + d * (energyConstant * b ^ 2)) :=
      sum_le_sum fun i _ => Nat.add_le_add
        (Nat.mul_le_mul_left m (Nat.le_of_lt_succ ((s c).1 i).isLt))
        (Nat.le_of_lt_succ ((s c).2 i).isLt)
    _ = _ := by simp
  have old : (∑ i, Role.mobile (2 * m * H) (role i) (E i)) + (∑ i, Role.collected (role i) (E i)) ≤
      (2 * m * H) * (100 * D) + ∑ i, E i := calc
    _ ≤ ∑ i, (2 * m * H + E i) := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i _
      cases role i <;> simp [Role.mobile, Role.collected, add_comm]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_comm _ (2 * m * H)]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (P.stations_bound c)) _
  dsimp only [Stage.ledger]
  rw [tally, tally, mul_sum]
  change (0 + ((∑ i, B i) + ∑ i, Role.mobile (2 * m * H) (role i) (E i))) +
    (0 + ((∑ _i : Fin n, 0) + ∑ i, Role.collected (role i) (E i))) ≤
      reserve D b d n m H + ∑ i, E i
  simp only [sum_const_zero, zero_add, reserve]
  omega

private theorem initial_seams (H : ℕ) (c : P.Occupied) :
    (∑ e ∈ (P.plant p s).edges c, ((P.plant p s).ledger m H).seam e) =
      m * ∑ i : Fin (P.grid.ports c).card, (d * b) * (8 * P.grid.width c (Fin.natAdd _ i) ^ 2) := by
  rw [P.plant_edges]
  change (∑ e ∈ P.grid.ports c, m * P.grid.energy (d * b) e) = _
  rw [← mul_sum, ← sum_coe_sort, ← Equiv.sum_comp (Grid.number P.grid.seamRank (P.grid.ports c))]
  congr 1
  apply sum_congr rfl
  intro i _
  exact congrArg (fun a : Finset P.Edges => (d * b) * (8 * a.card ^ 2)) (P.grid.mark_seam c i).symm

theorem plant_local_energy (hr : 0 < d * b) (H : ℕ) (c : P.Occupied) :
    let A := (P.plant p s).ledger m H
    ((A.mobile c + A.collected c + ∑ e ∈ (P.plant p s).edges c, A.seam e : ℕ) : ℝ) ≤
      reserve D b d n m H + m * (8 * (200 * (D : ℝ) * T) ^ 2 / (d * b : ℕ)) := by
  let A := (P.plant p s).ledger m H
  have he : A.mobile c + A.collected c + (∑ e ∈ (P.plant p s).edges c, A.seam e) ≤
      reserve D b d n m H + m * ∑ i, (d * b) * (8 * P.grid.width c i ^ 2) := by
    rw [Fin.sum_univ_add, mul_add, ← add_assoc, ← P.initial_seams p s H c]
    exact Nat.add_le_add_right (P.initial_sum p s H c) _
  refine ((Nat.cast_le (α := ℝ)).mpr he).trans ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (P.grid_energy hr c) (Nat.cast_nonneg _)) _

theorem plant_global_energy (hr : 0 < d * b) (H : ℕ) :
    let A := (P.plant p s).ledger m H
    ((∑ c, (A.mobile c + A.collected c) : ℕ) : ℝ) ≤
      Fintype.card P.Occupied * (reserve D b d n m H : ℝ) + m * (8 * W * T / (d * b : ℕ)) := by
  have he := sum_le_sum (s := univ) fun c _ => P.initial_sum p s H c
  simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, card_univ] at he
  rw [← mul_sum] at he
  dsimp only
  rw [sum_add_distrib]
  refine ((Nat.cast_le (α := ℝ)).mpr he).trans ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  simp only [Nat.cast_sum]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (P.station_energy hr) (Nat.cast_nonneg _)) _

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Read sets of the initial station tables -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Finset Routing.Private
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g n m : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)
  [Field F] [Field K] [Algebra K F] (p : P.Kits K m n ε) (s : P.Occupied → Shape n b d)

variable (c : P.Occupied) (u : (P.plant p s).St) (hu : u ∈ ((P.plant p s).scene.cell c).stations)

include hu

theorem plant_reads : u.label.reads ⊆ {Sum.inl c} := by
  rcases P.plant_cases p s c u hu with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Subset.rfl
  · exact Subset.rfl
  · change (P.tag (n := n) c (.inl (P.grid.label c i))).reads ⊆ _
    by_cases h : P.mobile (P.grid.label c i) <;> simp [tag, h]

theorem plant_collector (hn : u.label.name ≠ none) : u.label.role = .collector := by
  rcases P.plant_cases p s c u hu with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rfl
  · exact (hn rfl).elim
  · change (P.tag (n := n) c (.inl (P.grid.label c i))).role = _
    change (P.tag (n := n) c (.inl (P.grid.label c i))).name ≠ none at hn
    by_cases h : P.mobile (P.grid.label c i)
    · simp [tag, h] at hn
    · simp [tag, h]

theorem plant_local (v w : (Val x × Val y) × Template.Keys p)
    (he : ∀ i, u.label.name = some (Packing.portEnd P.diagram i) → externalBit v.1 i = externalBit w.1 i)
    (hk : ∀ t, Sum.inl t ∈ u.label.reads → v.2 t = w.2 t) : u.table v = u.table w := by
  rcases P.plant_cases p s c u hu with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have eq := hk c (mem_singleton_self _)
    funext a b
    exact congrArg ((p c).program.scalar (s c)) eq
  · have eq := hk c (mem_singleton_self _)
    exact congrArg (fun j => (p c).program.table (s c) j i) eq
  · let t := P.grid.label c i
    have ext (j) (hj : Packing.portEnd P.diagram j = t) :
        externalBit v.1 j = externalBit w.1 j := by
      apply he j
      change (P.tag (n := n) c (.inl t)).name = _
      have ht : ¬P.mobile t := hj ▸ P.ext j
      simp [tag, ht, hj]
    let u := P.grid.template K P.weight c
    have H (z : Level (d * b) (u.level (u.old i))) : u.stationWeight v.1 i z = u.stationWeight w.1 i z := by
      unfold Template.stationWeight
      apply sum_congr rfl
      intro t' _
      split_ifs
      · exact P.weight_external t _ _ _ ext
      · rfl
    exact funext fun z => funext fun _ => H z

theorem plant_name (v : P.diagram.V) (hv : u.label.name = some v) :
    ¬P.mobile v ∧ ∃ i, P.grid.label c i = v ∧ u = Template.originalAt p P.tag c i := by
  rcases P.plant_cases p s c u hu with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · cases hv
  · cases hv
  · change (P.tag (n := n) c (.inl (P.grid.label c i))).name = some v at hv
    by_cases h : P.mobile (P.grid.label c i)
    · simp [tag, h] at hv
    · simp only [tag, if_neg h, Option.some.injEq] at hv
      exact ⟨hv ▸ h, i, hv, rfl⟩

omit hu in
theorem plant_unique (v : P.diagram.V) (hv : ¬P.mobile v) :
    ∃! q : P.Occupied × (P.plant p s).St,
      q.2 ∈ ((P.plant p s).scene.cell q.1).stations ∧ q.2.label.name = some v := by
  obtain ⟨⟨c, i⟩, hi⟩ := P.grid.labelEquiv.surjective v
  change P.grid.label c i = v at hi
  let u := Template.originalAt p P.tag c i
  refine ⟨(c, u), ⟨?_, ?_⟩, ?_⟩
  · rw [P.plant_stations]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  · change (P.tag (n := n) c (.inl (P.grid.label c i))).name = some v
    simp [tag, hi, hv]
  · rintro ⟨z, t⟩ ⟨ht, hn⟩
    obtain ⟨_, j, hj, rfl⟩ := P.plant_name p s z t ht v hn
    have eq : (⟨z, j⟩ : Σ z, Fin (P.grid.stations z).card) = ⟨c, i⟩ :=
      P.grid.labelEquiv.injective (hj.trans hi.symm)
    cases eq
    rfl

omit hu

abbrev Parameters := (Val x × Val y) × Template.Keys p

def keyEq (i : P.Occupied) (a b : P.Parameters p) := a.2 i = b.2 i

def extEq (v : P.diagram.V) (a b : P.Parameters p) :=
  ∀ i, Packing.portEnd P.diagram i = v → externalBit a.1 i = externalBit b.1 i

theorem plant_controls : (P.plant p s).Controls (P.keyEq p) (P.extEq p) := by
  intro c u hu
  refine ⟨P.plant_collector p s c u hu, P.plant_reads p s c u hu, ?_⟩
  intro a b keys ext
  apply P.plant_local p s c u hu
  · exact fun i hi => ext _ hi i rfl
  · exact fun t ht => keys (.inl t) ht

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Original immobile labels after any motion sequence -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Finset Routing.Private
open scoped Classical

private theorem nodup_names {A B : Type} (f : A → Option B) (l : List A) (hl : l.Nodup)
    (hi : ∀ x ∈ l, ∀ y ∈ l, ∀ b, f x = some b → f y = some b → x = y) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    have ht := ih hl (fun x hx y hy => hi x (by simp [hx]) y (by simp [hy]))
    cases h : f a with
    | none => simpa [h] using ht
    | some b =>
      simp only [List.filterMap_cons, h, List.nodup_cons]
      refine ⟨?_, ht⟩
      intro hb
      obtain ⟨x, hx, hf⟩ := List.mem_filterMap.mp hb
      exact ha ((hi x (by simp [hx]) a (by simp) b hf h) ▸ hx)

private theorem unique_name {A B : Type} (f : A → Option B) {l : List A} (h : (l.filterMap f).Nodup)
    {x y : A} (hx : x ∈ l) (hy : y ∈ l) {b : B} (h₁ : f x = some b) (h₂ : f y = some b) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    have hn (ha : f a = some b) : b ∉ l.filterMap f := by
      rw [List.filterMap_cons, ha, List.nodup_cons] at h
      exact h.1
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact (hn h₁ (List.mem_filterMap.mpr ⟨y, hy', h₂⟩)).elim
    · exact (hn h₂ (List.mem_filterMap.mpr ⟨x, hx', h₁⟩)).elim
    · apply ih _ hx' hy'
      cases he : f a with
      | none => simpa [he] using h
      | some b => rw [List.filterMap_cons, he, List.nodup_cons] at h; exact h.2

variable {F K : Type} {x y : Wire} {h D T b d g n m H U : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W) [Field F] [Field K] [Algebra K F]
  (p : P.Kits K m n ε) (s : P.Occupied → Shape n b d)
  {z : Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam (P.Parameters p)}

theorem plant_nodup (c : P.Occupied) : ((P.plant p s).names c).Nodup := by
  apply nodup_names
  · exact List.Nodup.of_map Station.pos (List.nodup_append.mp ((P.plant_valid p s 0).distinct c)).1
  · intro a ha b hb v hv hw
    obtain ⟨hn, _⟩ := P.plant_name p s c a ha v hv
    obtain ⟨_, _, hu⟩ := P.plant_unique p s v hn
    exact congrArg Prod.snd ((hu (c, a) ⟨ha, hv⟩).trans (hu (c, b) ⟨hb, hw⟩).symm)

variable (hz : (P.plant p s).Reach m (2 * g) H U z)
include hz

theorem reached_name {c : P.Occupied} {a : z.St} (ha : a ∈ (z.scene.cell c).stations)
    {v : P.diagram.V} (hv : a.label.name = some v) : ¬P.mobile v ∧ P.grid.cell v = c := by
  have h := (hz.names (P.plant_controls p s) c).mem_iff.mp ((z.mem_names c v).mpr ⟨a, ha, hv⟩)
  obtain ⟨u, hu, he⟩ := ((P.plant p s).mem_names c v).mp h
  obtain ⟨hn, i, hi, _⟩ := P.plant_name p s c u hu v he
  exact ⟨hn, hi ▸ P.grid.label_cell c i⟩

theorem reached_unique (v : P.diagram.V) (hv : ¬P.mobile v) :
    ∃! q : P.Occupied × z.St, q.2 ∈ (z.scene.cell q.1).stations ∧ q.2.label.name = some v := by
  obtain ⟨⟨c, i⟩, ⟨hi, he⟩, _⟩ := P.plant_unique p s v hv
  have perm := hz.names (P.plant_controls p s) c
  have hm := perm.mem_iff.mpr (((P.plant p s).mem_names c v).mpr ⟨i, hi, he⟩)
  obtain ⟨u, hu, he⟩ := (z.mem_names c v).mp hm
  refine ⟨(c, u), ⟨hu, he⟩, ?_⟩
  rintro ⟨c', u'⟩ ⟨hu', he'⟩
  have eq : c' = c := (P.reached_name p s hz hu' he').2.symm.trans (P.reached_name p s hz hu he).2
  subst c'
  refine Prod.ext rfl ?_
  exact unique_name _ (perm.nodup_iff.mpr (P.plant_nodup p s c)) hu' hu he' he

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Counts and energies of the final residues of a planted surface -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Finset Routing.Private
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g n m : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)
  [Field F] [Field K] [Algebra K F] (p : P.Kits K m n ε) (s : P.Occupied → Shape n b d)

private theorem aux_thin (c : P.Occupied) (i : Fin n) : thinStation (Template.auxAt p P.tag s c i) := by
  refine ⟨rfl, ?_⟩
  change ∀ k ∈ ({.inl c} : Finset (P.Occupied ⊕ ℕ)), k.isLeft
  simp

private theorem original_role (c : P.Occupied) (i : Fin (P.grid.stations c).card) :
    (Template.originalAt p P.tag c i).label.role ≠ .residue := by
  change (P.tag (n := n) c (.inl (P.grid.label c i))).role ≠ _
  by_cases h : P.mobile (P.grid.label c i) <;> simp [tag, h]

theorem plant_residues : (P.plant p s).Residues (d * b) (d * (energyConstant * b ^ 2)) := by
  intro c u hu hr
  rcases P.plant_cases p s c u hu with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · cases hr
  · change if thinStation (Template.auxAt p P.tag s c i) then _ else _
    rw [if_pos (P.aux_thin p s c i)]
    exact ⟨Nat.le_of_lt_succ ((s c).1 i).isLt, Nat.le_of_lt_succ ((s c).2 i).isLt⟩
  · exact (P.original_role p c i hr).elim

theorem plant_counts (c : P.Occupied) :
    thinCount ((P.plant p s).scene.cell c).stations = n ∧
      heavyCount ((P.plant p s).scene.cell c).stations ≤ 100 * D + 1 := by
  have ha := P.aux_thin p s c
  have hc : ¬thinStation (Template.collectorAt p P.tag s c) := by intro h; cases h.1
  have ho (i) : ¬thinStation (Template.originalAt p P.tag c i) :=
    fun h => P.original_role p c i h.1
  change thinCount (Template.cells p P.tag s c).stations = n ∧
    heavyCount (Template.cells p P.tag s c).stations ≤ 100 * D + 1
  rw [Template.cells_stations]
  simp only [thinCount, heavyCount, List.map_cons, List.map_append, List.map_ofFn, List.sum_cons,
    List.sum_append, List.sum_ofFn, Function.comp_apply, ha, hc, ho, ite_true, ite_false, sum_const,
    Nat.nsmul_eq_mul, card_univ, Fintype.card_fin, mul_zero, mul_one, zero_add, add_zero]
  have := P.stations_bound c
  change True ∧ 1 + (P.grid.stations c).card ≤ 100 * D + 1
  exact ⟨True.intro, by omega⟩

private theorem count_get {A : Type} (l : List A) (f : A → Prop) [DecidablePred f] :
    Fintype.card {i : Fin l.length // f (l.get i)} = (l.map (fun a => if f a then 1 else 0)).sum := by
  rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter, ←List.sum_ofFn]
  change (List.ofFn ((fun a => if f a then 1 else 0) ∘ l.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

theorem plant_final {ℓ g' H U : ℕ} (sc : SphereScale.Scales g ℓ D T m b d)
    {t : Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam ((Val x × Val y) × Template.Keys p)}
    (reach : (P.plant p s).Reach m g' H U t) (stop : t.Stopped)
    (visits : ∀ v, t.visits v ≤ SphereScale.budget g * D ^ 2) :
    let C := t.scene.cell
    let thin := fun i => thinStation (Sphere.Layout.item C i)
    (∀ v, Fintype.card {i : Fin (C v).stations.length // thin ⟨v, i⟩} ≤ n) ∧
    (∀ v, Fintype.card {i : Fin (C v).stations.length // ¬thin ⟨v, i⟩} ≤ D ^ 5) ∧
    (∀ i, thin i → (Sphere.Layout.item C i).a ≤ d * b ∧
      (Sphere.Layout.item C i).b ≤ d * (energyConstant * b ^ 2)) ∧
    (∀ i, ¬thin i → (Sphere.Layout.item C i).label.role ≠ .collector →
      (Sphere.Layout.item C i).a = 0) := by
  intro C thin
  have hres := reach.residues (P.plant_residues p s)
  refine ⟨?_, ?_, fun i => (hres.classify stop _ _ (List.get_mem ..)).1,
    fun i => (hres.classify stop _ _ (List.get_mem ..)).2⟩
  · intro v
    exact (count_get (C v).stations thinStation).le.trans
      ((reach.counts v).1.trans_eq (P.plant_counts p s v).1)
  · intro v
    have hcount := (reach.counts v).2
    have hv := visits v
    rw [Stage.visits, reach.edges_eq] at hv
    have hb := (P.plant_counts p s v).2
    have he : heavyCount (C v).stations ≤ 100 * D + 1 + SphereScale.budget g * D ^ 2 := by
      unfold C; omega
    have hl := sc.large
    have hD := sc.bound
    have hd := Nat.le_self_pow (by decide : 2 ≠ 0) D
    calc
      _ = heavyCount (C v).stations := by
        have hc := count_get (C v).stations (fun a => ¬ thinStation a)
        simp only [ite_not] at hc
        exact hc
      _ ≤ 100 * D + 1 + SphereScale.budget g * D ^ 2 := he
      _ ≤ (101 + SphereScale.budget g) * D ^ 2 := by rw [add_mul]; omega
      _ ≤ D * D ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right sc.Dpos (by decide)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Squares -/

/-! # Width and incident bundle counts for ordinary keys -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
open Finset
open scoped Classical

variable {K : Type} [Fintype K]

private theorem by_key {A : Type} [Fintype A] (p : K → A → Prop) [∀ k, DecidablePred (p k)]
    (keys : A → Finset K) (he : ∀ k i, p k i ↔ k ∈ keys i) (f : K → ℕ) (g : A → ℕ) :
    (∑ k, ∑ i : {a // p k a}, g i.val * f k) = ∑ i, g i * (∑ k ∈ keys i, f k) := by
  have row k : (∑ i : {a // p k a}, g i.val * f k) =
      ∑ i, if k ∈ keys i then g i * f k else 0 := by
    rw [← sum_subtype (univ.filter (p k)) (fun _ => mem_filter_univ _) (fun i => g i * f k),
      sum_filter]
    simp only [he]
  simp_rw [row]
  rw [sum_comm]
  simp [mul_sum]

variable {F T X E V : Type} [Field F] [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) T E X} {a b : Wire} {Y : Alphabet K}
  (S : Sharing C a b Y)

private def traffic (f : K → ℕ) (v : S.Vertex) :=
  ∑ e : S.Edge, Packing.arityCost v (S.source e, S.target e) * f e.1

omit [Field F] in
private theorem expanded (f : K → ℕ) (v : S.Vertex) :
    S.traffic f v =
      (∑ a, Packing.arityCost v (.inr (.inl a), .inr (.inr a)) * (∑ k ∈ S.seen a, f k)) +
      (∑ e, Packing.arityCost v (.inr (.inl (S.src e)), .inr (.inl (S.dst e))) *
        (∑ k ∈ S.seen (S.src e) ∩ S.seen (S.dst e), f k)) +
      (∑ i : Place C, Packing.arityCost v (.inr (.inl i.1), .inl i) * (∑ k ∈ S.reads i, f k)) := by
  rw [traffic, Fintype.sum_sigma]
  simp only [Fintype.sum_sum_type, source, start, target, sum_add_distrib,
    ← add_assoc]
  refine congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) ?_
  · exact by_key (fun k a => k ∈ S.seen a) S.seen (fun _ _ => Iff.rfl) f
      (fun a => Packing.arityCost v (.inr (.inl a), .inr (.inr a)))
  · exact by_key (fun k e => k ∈ S.seen (S.src e) ∧ k ∈ S.seen (S.dst e))
      (fun e => S.seen (S.src e) ∩ S.seen (S.dst e)) (fun _ _ => mem_inter.symm) f
      (fun e => Packing.arityCost v (.inr (.inl (S.src e)), .inr (.inl (S.dst e))))
  · exact by_key (fun k i => k ∈ S.reads i) S.reads (fun _ _ => Iff.rfl) f
      (fun i => Packing.arityCost v (.inr (.inl i.1), .inl i))

omit [Field F] in
private theorem traffic_item (f : K → ℕ) (i : Place C) :
    S.traffic f (.inl i) = ∑ k ∈ S.reads i, f k := by
  rw [expanded]
  simp [Packing.arityCost, ite_mul]

omit [Field F] in
private theorem traffic_storage (f : K → ℕ) (v : V) :
    S.traffic f (.inr (.inr v)) = ∑ k ∈ S.seen v, f k := by
  rw [expanded]
  simp [Packing.arityCost, ite_mul]

omit [Field F] in
private theorem traffic_hub (f : K → ℕ) (v : V) :
    S.traffic f (.inr (.inl v)) ≤
      (1 + Packing.degree (fun e => (S.src e, S.dst e)) v) * (∑ k ∈ S.seen v, f k) +
        ∑ i : Place C, if i.1 = v then ∑ k ∈ S.reads i, f k else 0 := by
  rw [expanded, Packing.degree_sum, add_mul, one_mul, sum_mul]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · simp [Packing.arityCost, ite_mul]
  · apply sum_le_sum
    intro e _
    simp only [Packing.arityCost, Sum.inr.injEq, Sum.inl.injEq]
    by_cases hi : S.src e = v
    · rw [hi]; exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset inter_subset_left)
    by_cases hj : S.dst e = v
    · rw [hj]; exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset inter_subset_right)
    simp [hi, hj]
  · simp [Packing.arityCost, ite_mul]

private theorem arity_eq (v : S.Vertex) :
    S.backdrop.base.arity v =
      Fintype.card {i // Sum.inl (S.left i) = v} + Fintype.card {i // Sum.inl (S.right i) = v} +
        S.traffic Y.width v := by
  simp only [Bundled.arity, traffic, Packing.arityCost, add_mul, sum_add_distrib, ite_mul,
    one_mul, zero_mul, add_assoc]
  congr! 4

private theorem degree_eq (v : S.Vertex) :
    S.backdrop.base.degree v = S.traffic (fun _ => 1) v := by
  simp only [Bundled.degree, traffic, Packing.arityCost, mul_one, sum_add_distrib]

theorem arity_item (i : Place C) :
    S.backdrop.base.arity (.inl i) = Fintype.card {j // S.left j = i} +
      Fintype.card {j // S.right j = i} + ∑ k ∈ S.reads i, Y.width k := by
  rw [arity_eq, traffic_item]
  simp [Fintype.card_subtype]

theorem arity_storage (v : V) : S.backdrop.base.arity (.inr (.inr v)) = ∑ k ∈ S.seen v, Y.width k := by
  rw [arity_eq, traffic_storage]
  simp

theorem arity_hub (v : V) : S.backdrop.base.arity (.inr (.inl v)) ≤
    (1 + Packing.degree (fun e => (S.src e, S.dst e)) v) * (∑ k ∈ S.seen v, Y.width k) +
      ∑ i : Place C, if i.1 = v then ∑ k ∈ S.reads i, Y.width k else 0 := by
  rw [arity_eq]
  simpa [Fintype.card_subtype] using S.traffic_hub Y.width v

theorem degree_item (i : Place C) : S.backdrop.base.degree (.inl i) = (S.reads i).card := by
  rw [degree_eq, traffic_item]
  simp

theorem degree_storage (v : V) : S.backdrop.base.degree (.inr (.inr v)) = (S.seen v).card := by
  rw [degree_eq, traffic_storage]
  simp

theorem degree_hub (v : V) : S.backdrop.base.degree (.inr (.inl v)) ≤
    (1 + Packing.degree (fun e => (S.src e, S.dst e)) v) * (S.seen v).card +
      ∑ i : Place C, if i.1 = v then (S.reads i).card else 0 := by
  rw [degree_eq]
  simpa using S.traffic_hub (fun _ => 1) v

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
end

/-! Raw numerical inputs to the layout estimates. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
open Classical Finset Packing Rounds

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  (S : Sharing C a b Y) {h D T R g k : ℕ} {W : ℝ} {P : Input F a b h D T R g W}

def seamDegree (v : V) := Packing.degree (fun e => (S.src e, S.dst e)) v

def ordinaryLoad (v : V) :=
  (1 + S.seamDegree v) * (∑ k ∈ S.seen v, Y.width k) +
    ∑ i : Place C, if i.1 = v then ∑ k ∈ S.reads i, Y.width k else 0

def exteriorLoad (i : Place C) := Fintype.card {j // S.left j = i} + Fintype.card {j // S.right j = i}

def stationLoad (i : Place C) := S.exteriorLoad i + legWidth C i

variable {S} (G : S.Geo P k)

structure Geo.Budgets (d ℓ : ℕ) (e : E → ℕ) : Prop where
  occupied : (Fintype.card V : ℝ) * T ≤ W
  keys : ∀ v, (S.seen v).card ≤ D ^ k
  seams : ∀ v, S.seamDegree v ≤ D ^ k
  ordinary : ∀ v, (S.ordinaryLoad v : ℝ) ≤ T / (D : ℝ) ^ (ℓ + 3)
  collectors : (Fintype.card {i // G.frozen i} : ℝ) * D * T ≤ k * W
  max : ∀ i, G.frozen i → S.stationLoad i ≤ k * (D : ℝ) * T
  square : (∑ i : {i // G.frozen i}, (S.stationLoad i.val) ^ 2) ≤ k * W * T
  residue : ∀ i, ¬ G.frozen i → legWidth C i ≤ T / (D : ℝ) ^ (ℓ + 3)
  chambers : ∀ v, S.backdrop.chamberLoad e v ≤ (T / (D : ℝ) ^ (ℓ + 2)) * Real.sqrt M
  total : (∑ i, legWidth C i) + (∑ j, seamWidth C e j) ≤ k * W * (1 + (d : ℝ))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
end

/-! # Contact counts in a profile -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Finset Classical Packing Rounds

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K} {e : E → ℕ}

omit [Field F] [Fintype E] in
theorem sum_place {R : Type*} [AddCommMonoid R] (f : Place C → R) (v : V) :
    (∑ i, if i.1 = v then f i else 0) = ∑ j, f ⟨v, j⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single v (fun x hx => by simp [hx])]
  simp

namespace Backdrop
variable (B : Backdrop C a b) (p : Profile C e) (L : ℕ)

theorem base_degree (v : B.base.V) :
    (B.emitted p L).degree (.inl v) =
      B.base.degree v + ∑ i, if B.owner i = v then 2 * M else 0 := by
  simp only [Bundled.degree, emitted, Attach.net, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    Sum.inl.injEq, reduceCtorEq, ite_false, sum_const_zero, add_zero, zero_add,
    arm, Grid.point]
  rw [← sum_add_distrib]
  simp [-sum_boole, two_mul, add_assoc]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : B.owner i = v <;> simp [h]

theorem degree_a (v : V) (j : Fin M) :
    (B.emitted p L).degree (.inr (.inl (v, j))) =
      Packing.degree (fun e => (B.src e, B.dst e)) v + (C v).stations.length := by
  rw [degree_sum]
  simp [-sum_boole, Bundled.degree, emitted, Attach.net, chambers, seamEnd, socket, Grid.map,
    Fintype.sum_sum_type, Fintype.sum_prod_type, ite_and, arityCost, sum_add_distrib,
    sum_place, add_assoc]

theorem degree_b (v : V) (j : Fin M) :
    (B.emitted p L).degree (.inr (.inr (v, j))) = (C v).stations.length := by
  simp [-sum_boole, Bundled.degree, emitted, Attach.net, chambers, seamEnd, socket, Grid.map,
    Fintype.sum_sum_type, Fintype.sum_prod_type, ite_and, sum_place]

end Backdrop
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

/-! Numerical data of one terminal configuration, before chunk encoding. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
open Classical Finset Rounds
open SphereScale (q size budget probes)

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k : ℕ} {W : ℝ} {P : Input F a b h D T R g W}

def allocation (g ℓ : ℕ) := 64 * (budget g + 1) ^ 2 + 8 * (ℓ + 32) + 10

def energyAt (C : V → Surface.Cell F (M * r) (M * t) U E X) (L : ℕ) (i : Place C) :=
  L * (item C i).a + (item C i).b

/-- Here `L` is the Frobenius power, `B` the block size and `m`
the number of private species. -/
structure Geo.Raw (G : S.Geo P k) (ℓ L B m : ℕ) (e : E → ℕ)
    (thin : Place C → Prop) (selector : K → Prop) : Prop where
  occupied : (Fintype.card V : ℝ) * D * T ≤ W
  seams : ∀ v, S.seamDegree v ≤ budget g
  seamEnergy : ∀ i, e i ≤ budget g * D ^ 2 * SphereScale.energy ℓ D (m * B)
  energy : ∀ i, energyAt C L i ≤ budget g * D ^ 2 * L * SphereScale.energy ℓ D (m * B)
  collected : (∑ i : {i // G.frozen i}, (energyAt C L i.val : ℝ)) ≤
    budget g * (L : ℝ) * size ℓ D * W
  collectors : (Fintype.card {i // G.frozen i} : ℝ) * D * T ≤ budget g * W
  exterior : ∀ i, G.frozen i → S.exteriorLoad i ≤ budget g * D * T
  square : (∑ i : {i // G.frozen i}, (S.exteriorLoad i.val : ℝ) ^ 2) ≤ budget g * W * T
  light : ∀ v, Fintype.card {i : Fin (C v).stations.length // thin ⟨v, i⟩} ≤ probes ℓ D
  heavy : ∀ v, Fintype.card {i : Fin (C v).stations.length // ¬thin ⟨v, i⟩} ≤ D ^ 5
  auxiliary : ∀ i, thin i → (item C i).a ≤ m * B ∧ (item C i).b ≤ m * (Routing.Private.energyConstant * B ^ 2)
  residue : ∀ i, ¬thin i → ¬G.frozen i → (item C i).a = 0
  keys : ∀ v, (S.seen v).card ≤ D ^ 14
  keyWidth : ∀ j, (Y.width j : ℝ) ≤ T / (q ℓ D : ℝ)
  selectorWidth : ∀ j, selector j → (Y.width j : ℝ) ≤ m * B / (q ℓ D : ℝ)
  reads : ∀ i, thin i → ∀ j ∈ S.reads i, selector j

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
end

/-! # Converting the two sphere energies to bit widths -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale.Scales
open Real Sphere.Layout

variable {g ℓ D T L B m M r t : ℕ} (s : Scales g ℓ D T L B m)
include s

private theorem root_bound {x : ℕ} (h : x ≤ budget g * D ^ 2 * (m * B * size ℓ D) ^ 2) :
    sqrt (x : ℝ) ≤ budget g * (D : ℝ) * T := by
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hx : x ≤ (budget g * D * T) ^ 2 := calc
    _ ≤ budget g * D ^ 2 * (m * B * size ℓ D) ^ 2 := h
    _ ≤ (budget g) ^ 2 * D ^ 2 * T ^ 2 := by gcongr; exact Nat.le_self_pow (by decide) _; exact s.lower
    _ = _ := by ring
  exact_mod_cast hx

theorem public_root (a : ℕ) (h : a ≤ budget g * D ^ 2 * energy ℓ D (m * B)) :
    sqrt ((m : ℝ) * B * a) ≤ budget g * (D : ℝ) * T := by
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  apply s.root_bound
  exact (Nat.mul_le_mul_left (m * B) h).trans_eq (by unfold energy; ring)

theorem private_root (a : ℕ) (h : a ≤ budget g * D ^ 2 * L * energy ℓ D (m * B)) :
    sqrt ((m : ℝ) * a) * (q ℓ D : ℝ) ^ 2 ≤ budget g * (D : ℝ) * T := by
  have hh : (m * a) * (q ℓ D) ^ 4 ≤ budget g * D ^ 2 * (m * B * size ℓ D) ^ 2 := calc
    _ ≤ m * (budget g * D ^ 2 * L * energy ℓ D (m * B)) * (q ℓ D) ^ 4 := by gcongr
    _ = _ := by unfold energy; rw [s.block]; ring
  have hk := s.root_bound hh
  push_cast at hk
  rw [show (q ℓ D : ℝ) ^ 4 = ((q ℓ D : ℝ) ^ 2) ^ 2 by ring,
    sqrt_mul (by positivity), sqrt_sq (by positivity)] at hk
  exact hk

omit s in
theorem auxiliary_root (a : ℕ) (h : a ≤ m * (Routing.Private.energyConstant * B ^ 2)) :
    sqrt ((m : ℝ) * a) ≤ budget g * ((m : ℝ) * B) := by
  have hg : Routing.Private.energyConstant ≤ (budget g) ^ 2 :=
    (show Routing.Private.energyConstant ≤ budget g by have := overhead (g := g); omega).trans
      (Nat.le_self_pow (by decide) _)
  have hh : m * a ≤ (budget g * (m * B)) ^ 2 := calc
    _ ≤ m * (m * (Routing.Private.energyConstant * B ^ 2)) := Nat.mul_le_mul_left _ h
    _ ≤ m * (m * ((budget g) ^ 2 * B ^ 2)) := by gcongr
    _ = _ := by ring
  exact sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hh⟩

theorem small_species : (m : ℝ) * B ≤ T / (q ℓ D : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast s.qpos)]
  exact_mod_cast (Nat.mul_le_mul_left (m * B) (Nat.le_self_pow (by decide : 8 ≠ 0) _)).trans s.lower

theorem small_chunks : (chunks ℓ D : ℝ) ≤ T / (q ℓ D : ℝ) :=
  (show (chunks ℓ D : ℝ) ≤ m * B by exact_mod_cast s.smallM).trans s.small_species

/-- A record of the private state left by a crossing is a thin wire. -/
theorem hidden_width (j : ℕ) (hj : j ≤ budget g * D ^ 2 * L * energy ℓ D (m * B)) :
    (Sphere.Chunk.width m j : ℝ) ≤ T / (q ℓ D : ℝ) := by
  have hq : (0 : ℝ) < q ℓ D := by exact_mod_cast s.qpos
  have he : 8 * (budget g : ℝ) * D ≤ q ℓ D := by
    have hz : 8 * budget g * D ≤ q ℓ D := calc
      _ ≤ D * D * D := by gcongr <;> have := s.bound <;> have := s.large <;> omega
      _ = D ^ 3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right s.Dpos (by omega)
    exact_mod_cast hz
  have hT : 2 * (q ℓ D : ℝ) ≤ T := by
    have hz : 2 * q ℓ D ≤ T := calc
      _ ≤ q ℓ D * q ℓ D := Nat.mul_le_mul_right _ (by have := s.bound; have := s.Dle; omega)
      _ = chunks ℓ D := (pow_two _).symm
      _ ≤ T := s.smallM.trans ((Nat.le_mul_of_pos_right _ s.apos).trans s.lower)
    exact_mod_cast hz
  have hs : 8 * sqrt ((m : ℝ) * j) * q ℓ D ≤ T := by
    apply (mul_le_mul_iff_left₀ hq).mp
    linarith only [s.private_root j hj, mul_le_mul_of_nonneg_right he (Nat.cast_nonneg T)]
  refine (Sphere.Chunk.width_le m j).trans ((le_div_iff₀ hq).mpr ?_)
  linarith only [hs, hT]

end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale.Scales
end

/-! # Polynomial bounds on the physical vertex and bundle counts -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo
open Classical Finset Packing Rounds

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k d ℓ : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} (hb : G.Budgets d ℓ e) (p : Profile C e) (L : ℕ)

include hb

private theorem hub_degree (v : V) (hD : 4 ≤ D) :
    S.backdrop.base.degree (.inr (.inl v)) ≤ 3 * (D ^ k) ^ 2 := by
  have hr (i : Place C) := (card_le_card (S.within i)).trans (hb.keys i.1)
  have h := S.degree_hub v
  rw [sum_place] at h
  have hsum : (∑ j, (S.reads ⟨v, j⟩).card) ≤ D ^ k * D ^ k := calc
    _ ≤ (C v).stations.length * D ^ k := by
      simpa using sum_le_card_nsmul univ (fun j => (S.reads ⟨v, j⟩).card) (D ^ k) (fun i _ => hr _)
    _ ≤ _ := Nat.mul_le_mul_right _ (G.count v)
  calc
    _ ≤ (1 + D ^ k) * D ^ k + D ^ k * D ^ k := h.trans
      (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_left (hb.seams v) 1) (hb.keys v)) hsum)
    _ ≤ _ := by
      have hp : 1 ≤ D ^ k := Nat.one_le_pow _ _ (by omega)
      nlinarith

theorem contacts_bound (hD : 4 ≤ D) (v : S.Position) :
    (S.backdrop.emitted p L).degree v ≤ 8 * (D ^ k) ^ 2 := by
  have h : 1 ≤ D ^ k := Nat.one_le_pow _ _ (by omega)
  rcases v with v | ⟨v, j⟩ | ⟨v, j⟩
  · rw [Backdrop.base_degree]
    rcases v with i | v | v
    · rw [degree_item]
      simp
      have hr := (card_le_card (S.within i)).trans (hb.keys i.1)
      nlinarith only [hr, h, G.chunks]
    · simp
      exact (hub_degree hb v hD).trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 8))
    · rw [degree_storage]
      simp
      nlinarith only [hb.keys v, h]
  · rw [Backdrop.degree_a]
    change S.seamDegree v + (C v).stations.length ≤ _
    nlinarith only [hb.seams v, G.count v, h]
  · rw [Backdrop.degree_b]
    nlinarith only [G.count v, h]

theorem size_bound (hD : 4 ≤ D) :
    ((Fintype.card (S.backdrop.emitted p L).V : ℝ) + Fintype.card (S.backdrop.emitted p L).E) * T ≤
      (D : ℝ) ^ radius k * W := by
  let Z := S.backdrop.emitted p L
  have hp : 1 ≤ D ^ k := Nat.one_le_pow _ _ (by omega)
  have hc : Fintype.card (Place C) ≤ Fintype.card V * D ^ k := by
    rw [Fintype.card_sigma]
    simpa using sum_le_card_nsmul univ (fun v => (C v).stations.length) (D ^ k)
      (fun v _ => G.count v)
  have hv : Fintype.card Z.V ≤ Fintype.card V * (5 * D ^ k) := by
    change Fintype.card S.Position ≤ _
    simp only [Position, Vertex, Grid, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith only [hc, Nat.mul_le_mul_left (Fintype.card V) hp, Nat.mul_le_mul_left (Fintype.card V) G.chunks]
  have he : Fintype.card Z.E ≤ Fintype.card Z.V * (8 * (D ^ k) ^ 2) := by
    have hsum := sum_le_card_nsmul univ Z.degree (8 * (D ^ k) ^ 2) (fun v _ => contacts_bound hb p L hD v)
    rw [Bundled.degree_total, card_univ, smul_eq_mul] at hsum
    omega
  have h : Fintype.card Z.V + Fintype.card Z.E ≤ Fintype.card V * D ^ radius k := calc
    _ ≤ Fintype.card Z.V * (1 + 8 * (D ^ k) ^ 2) := by rw [mul_add, mul_one]; omega
    _ ≤ Fintype.card V * (5 * D ^ k) * (1 + 8 * (D ^ k) ^ 2) := Nat.mul_le_mul_right _ hv
    _ ≤ Fintype.card V * (64 * (D ^ k) ^ 3) := by
      rw [mul_assoc]
      apply Nat.mul_le_mul_left
      nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) (D ^ k)]
    _ ≤ _ := Nat.mul_le_mul_left _ (polynomial hD k)
  calc
    _ ≤ ((Fintype.card V : ℝ) * (D : ℝ) ^ radius k) * T := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast h
    _ = (D : ℝ) ^ radius k * (Fintype.card V * T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb.occupied (by positivity)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo
end

/-! # The ordinary selector and residue wires fit the small budget -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
open Classical Finset Rounds
open SphereScale (Scales q size budget probes)

private theorem part_bound {I : Type} [Fintype I] (p : I → Prop) (a b : ℝ) (f : I → ℝ)
    (ha : ∀ i, p i → f i ≤ a) (hb : ∀ i, ¬ p i → f i ≤ b) :
    ∑ i, f i ≤ Fintype.card {i // p i} * a + Fintype.card {i // ¬p i} * b := by
  calc
    _ ≤ ∑ i, if p i then a else b := sum_le_sum (fun i _ => by
      split_ifs with h
      · exact ha i h
      · exact hb i h)
    _ = _ := by simp [sum_ite, Fintype.card_subtype]

variable {F U X E V K : Type} [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k ℓ L B m : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} {thin : Place C → Prop} {selector : K → Prop}

namespace Geo.Raw

variable (hr : G.Raw ℓ L B m e thin selector) (s : Scales g ℓ D T L B m)

include hr in
theorem station_sum (v : V) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (f : Place C → ℝ)
    (hf : ∀ i, thin i → f i ≤ a) (hg : ∀ i, ¬ thin i → f i ≤ b) :
    ∑ j, f ⟨v, j⟩ ≤ (probes ℓ D : ℝ) * a + (D : ℝ) ^ 5 * b := by
  refine (part_bound (fun j => thin ⟨v, j⟩) a b (fun j => f ⟨v, j⟩)
    (fun j => hf ⟨v, j⟩) (fun j => hg ⟨v, j⟩)).trans ?_
  gcongr
  · exact_mod_cast hr.light v
  · exact_mod_cast hr.heavy v

theorem room (hD : 1 ≤ D) {z : ℕ} (hz : z ≤ 29) :
    (D : ℝ) ^ z * (T / (q ℓ D : ℝ)) ≤ T / (D : ℝ) ^ (ℓ + 3) := by
  have h : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  unfold q
  rw [Nat.cast_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm ((D : ℝ) ^ z), mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by omega)) (by positivity)

include hr s in
theorem ordinary_small (v : V) : (S.ordinaryLoad v : ℝ) ≤ T / (D : ℝ) ^ (ℓ + 3) := by
  have hD : 1600 ≤ (D : ℝ) := by exact_mod_cast (show 1600 ≤ D by have := s.bound; omega)
  have hD' : 1 ≤ (D : ℝ) := by linarith
  let x := T / (q ℓ D : ℝ)
  let y := (m : ℝ) * B / (q ℓ D : ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hxy : size ℓ D * y ≤ x := by
    unfold x y
    rw [← mul_div_assoc, mul_comm (size ℓ D : ℝ)]
    gcongr
    exact_mod_cast s.lower
  have per (u : V) (l : Finset K) (hl : l ⊆ S.seen u) (z : ℝ) (hz : 0 ≤ z)
      (hw : ∀ i ∈ l, (Y.width i : ℝ) ≤ z) : ∑ i ∈ l, (Y.width i : ℝ) ≤ (D : ℝ) ^ 14 * z := by
    calc
      _ ≤ l.card * z := by simpa using sum_le_card_nsmul l _ z hw
      _ ≤ _ := by gcongr; exact_mod_cast (card_le_card hl).trans (hr.keys u)
  have hv := per v (S.seen v) Subset.rfl x hx (fun k _ => hr.keyWidth k)
  let f (i : Place C) := ∑ j ∈ S.reads i, (Y.width j : ℝ)
  have hh := hr.station_sum v ((D : ℝ) ^ 14 * y) ((D : ℝ) ^ 14 * x) (by positivity) (by positivity) f
    (fun i hi => per i.1 _ (S.within i) y hy (fun j hj => hr.selectorWidth j (hr.reads i hi j hj)))
    (fun i _ => per i.1 _ (S.within i) x hx (fun j _ => hr.keyWidth j))
  have hd : (1 : ℝ) + S.seamDegree v ≤ (D : ℝ) ^ 2 := by
    have : (S.seamDegree v : ℝ) ≤ D := by exact_mod_cast (hr.seams v).trans (by have := s.large; omega)
    nlinarith
  have hl : (probes ℓ D : ℝ) * ((D : ℝ) ^ 14 * y) ≤ (D : ℝ) ^ 16 * x := by
    calc
      _ = 1600 * (D : ℝ) ^ 15 * (size ℓ D * y) := by unfold probes; push_cast; ring
      _ ≤ D * (D : ℝ) ^ 15 * x := by gcongr
      _ = _ := by ring
  have hsum : (S.ordinaryLoad v : ℝ) ≤ 2 * (D : ℝ) ^ 16 * x + (D : ℝ) ^ 19 * x := by
    unfold ordinaryLoad
    rw [sum_place]
    push_cast
    have := mul_le_mul hd hv (by positivity) (by positivity)
    unfold f at hh
    linarith only [this, hh, hl]
  refine hsum.trans (le_trans ?_ (room s.Dpos (show 20 ≤ 29 by decide)))
  change _ ≤ (D : ℝ) ^ 20 * x
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD' (by decide : 16 ≤ 19)) hx
  have h₂ := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ D by linarith) (show 0 ≤ (D : ℝ) ^ 19 * x by positivity)
  linarith only [h₁, h₂]

end Geo.Raw
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
end

/-!
# Three kinds of legs

A public seam and a collector can use the full local energy budget.
A private residue gains the square root of the species ratio. An
untouched auxiliary has the smaller, per-block energy bounds.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo.Raw
open Classical Finset Rounds Real
open SphereScale (Scales q size budget chunks)

variable {F U X E V K : Type} [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k ℓ L B m : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} {thin : Place C → Prop} {selector : K → Prop}
  (hr : G.Raw ℓ L B m e thin selector) (s : Scales g ℓ D T L B m)
  (ha : M * r = m * B) (hb : M * t = m) (hM : M = SphereScale.chunks ℓ D)

include hr s

private theorem first_bound (i : Place C) :
    (item C i).a ≤ budget g * D ^ 2 * SphereScale.energy ℓ D (m * B) := by
  apply Nat.le_of_mul_le_mul_left _ s.pos
  calc
    _ ≤ energyAt C L i := Nat.le_add_right _ _
    _ ≤ _ := (hr.energy i).trans_eq (by ring)

omit s in
private theorem second_bound (i : Place C) :
    (item C i).b ≤ budget g * D ^ 2 * L * SphereScale.energy ℓ D (m * B) :=
  (Nat.le_add_left _ _).trans (hr.energy i)

omit hr in
private theorem rounds_le : (SphereScale.chunks ℓ D : ℝ) ≤ budget g * (D : ℝ) * T := by
  have hk : 1 ≤ budget g * D := Nat.mul_pos (by have := SphereScale.budget_large g; omega) s.Dpos
  have h := (s.smallM.trans ((Nat.le_mul_of_pos_right _ s.apos).trans s.lower)).trans
    (Nat.le_mul_of_pos_left T hk)
  exact_mod_cast h

include ha hM in
theorem seam_le (i : E) : seamWidth C e i ≤ 5 * (budget g : ℝ) * D * T := by
  unfold seamWidth proxy
  have he : (M : ℝ) * r = m * B := by exact_mod_cast ha
  rw [he, hM]
  linarith only [s.public_root _ (hr.seamEnergy i), rounds_le s]

include ha hb hM

omit hr s hM [Fintype E] [Fintype V] in
theorem leg_eq (i : Place C) :
    legWidth C i = 4 * sqrt ((m : ℝ) * B * (item C i).a) +
      4 * sqrt ((m : ℝ) * (item C i).b) + 2 * M := by
  have he : (M : ℝ) * r = m * B := by exact_mod_cast ha
  have hf : (M : ℝ) * t = m := by exact_mod_cast hb
  unfold legWidth proxy
  rw [he, hf]
  ring

theorem leg_le (i : Place C) : legWidth C i ≤ 10 * (budget g : ℝ) * D * T := by
  have h₁ := s.public_root _ (first_bound hr s i)
  have h₂ := s.private_root _ (second_bound hr i)
  have hq : 1 ≤ (q ℓ D : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast s.qpos)
  have hh := (le_mul_of_one_le_right (sqrt_nonneg _) hq).trans h₂
  rw [leg_eq ha hb, show (M : ℝ) = SphereScale.chunks ℓ D by rw [hM]]
  linarith only [h₁, hh, rounds_le s]

theorem thin_le (i : Place C) (hi : thin i) : legWidth C i ≤ 10 * (budget g : ℝ) * ((m : ℝ) * B) := by
  obtain ⟨h₁, h₂⟩ := hr.auxiliary i hi
  have hm : (M : ℝ) ≤ m * B := by rw [hM]; exact_mod_cast s.smallM
  have h₃ : sqrt ((m : ℝ) * B * (item C i).a) ≤ m * B := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [pow_two]
    gcongr
    exact_mod_cast h₁
  have h₄ : (m : ℝ) * B ≤ budget g * ((m : ℝ) * B) :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ budget g by
      have := SphereScale.budget_large g; omega))
  rw [leg_eq ha hb]
  linarith only [h₃, h₄, hm, SphereScale.Scales.auxiliary_root (g := g) _ h₂]

theorem residue_le (i : Place C) (hi : ¬G.frozen i) :
    legWidth C i ≤ (D : ℝ) ^ 3 * (T / (q ℓ D : ℝ)) := by
  have hD : 16 ≤ (D : ℝ) := by exact_mod_cast (show 16 ≤ D by have := s.bound; omega)
  have hg : (budget g : ℝ) ≤ D := by exact_mod_cast (show budget g ≤ D by have := s.large; omega)
  have hq : 1 ≤ (q ℓ D : ℝ) := by exact_mod_cast s.qpos
  have hv : 10 * (budget g : ℝ) ≤ (D : ℝ) ^ 3 := by nlinarith [sq_nonneg ((D : ℝ) - 4)]
  by_cases hthin : thin i
  · exact (hr.thin_le s ha hb hM i hthin).trans (mul_le_mul hv s.small_species (by positivity) (by positivity))
  · have hk := s.private_root _ (second_bound hr i)
    have hh : sqrt ((m : ℝ) * (item C i).b) * (q ℓ D : ℝ) ≤ (budget g : ℝ) * D * T :=
      (mul_le_mul_of_nonneg_left (by nlinarith : (q ℓ D : ℝ) ≤ (q ℓ D : ℝ) ^ 2) (sqrt_nonneg _)).trans hk
    have hm : (M : ℝ) * (q ℓ D : ℝ) ≤ T := (le_div_iff₀ (by positivity)).mp (hM ▸ s.small_chunks)
    have hd : 4 * (budget g : ℝ) * D + 2 ≤ (D : ℝ) ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg D),
        mul_le_mul_of_nonneg_right hD (sq_nonneg (D : ℝ))]
    rw [leg_eq ha hb, hr.residue i hthin hi, Nat.cast_zero, mul_zero, sqrt_zero, mul_zero,
      zero_add, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [hh, hm, mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg T)]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo.Raw
end

/-! # The frozen square budget after chunk encoding -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo.Raw
open Classical Finset Rounds Real
open SphereScale (Scales size budget)

variable {F U X E V K : Type} [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k ℓ L B m : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} {thin : Place C → Prop} {selector : K → Prop}
  (hr : G.Raw ℓ L B m e thin selector) (s : Scales g ℓ D T L B m)
  (ha : M * r = m * B) (hb : M * t = m) (hM : M = SphereScale.chunks ℓ D)

private theorem three_sq (x y z : ℝ) :
    (4 * x + 4 * y + 2 * z) ^ 2 ≤ 48 * (x ^ 2 + y ^ 2) + 12 * z ^ 2 := by
  nlinarith only [sq_nonneg (2 * x - 2 * y), sq_nonneg (2 * x - z), sq_nonneg (2 * y - z)]

include s ha hb
omit [Fintype E] [Fintype V] in
private theorem leg_square (i : Place C) :
    legWidth C i ^ 2 ≤ 48 * ((m : ℝ) * B / L) * energyAt C L i + 12 * (M : ℝ) ^ 2 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast s.pos
  have hB : (L : ℝ) ≤ B := by
    exact_mod_cast (s.block ▸ Nat.le_mul_of_pos_right L (pow_pos s.qpos 4))
  have h : (m : ℝ) * B * (item C i).a + m * (item C i).b ≤ (m : ℝ) * B / L * energyAt C L i := by
    unfold energyAt
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_left hB (show 0 ≤ (m : ℝ) * (item C i).b by positivity)]
  rw [leg_eq ha hb]
  refine (three_sq _ _ _).trans ?_
  rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]
  linarith only [h]

include hr hM

theorem frozen_square :
    (∑ i : {i // G.frozen i}, (S.stationLoad i.val) ^ 2) ≤ 122 * (budget g : ℝ) * W * T := by
  have hW : 0 ≤ W := le_trans (by positivity) hr.occupied
  have hL : (0 : ℝ) < L := by exact_mod_cast s.pos
  have hm : M ≤ T := hM ▸ s.smallM.trans ((Nat.le_mul_of_pos_right _ s.apos).trans s.lower)
  let N := Fintype.card {i // G.frozen i}
  have hm' : (N : ℝ) * M ^ 2 ≤ (budget g : ℝ) * W * T := calc
    _ ≤ (N : ℝ) * T ^ 2 := by gcongr
    _ ≤ N * (D : ℝ) * T * T := by
      rw [pow_two, ← mul_assoc]
      gcongr
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast s.Dpos)
    _ ≤ _ := mul_le_mul_of_nonneg_right hr.collectors (by positivity)
  let c := (m : ℝ) * B / L
  have hc : c * (∑ i : {i // G.frozen i}, (energyAt C L i.val : ℝ)) ≤
      (budget g : ℝ) * W * T := calc
    _ ≤ c * ((budget g : ℝ) * L * size ℓ D * W) :=
      mul_le_mul_of_nonneg_left hr.collected (by unfold c; positivity)
    _ = (budget g : ℝ) * W * ((m : ℝ) * B * size ℓ D) := by unfold c; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast s.lower) (by positivity)
  have hp (i : {i // G.frozen i}) : S.stationLoad i.val ^ 2 ≤
      2 * (S.exteriorLoad i.val : ℝ) ^ 2 + 96 * c * energyAt C L i.val + 24 * (M : ℝ) ^ 2 := by
    unfold stationLoad c
    nlinarith only [leg_square s ha hb i.val, sq_nonneg ((S.exteriorLoad i.val : ℝ) - legWidth C i.val)]
  have := sum_le_sum (fun i (_ : i ∈ univ) => hp i)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at this
  unfold N at hm'
  linarith only [this, hc, hm', hr.square]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo.Raw
end

/-! # Charges of insertion tables, hubs, and storage positions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
open Classical Finset Packing Rounds

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  (S : Sharing C a b Y) {e : E → ℕ} (p : Profile C e) (L : ℕ)

omit [Field F] [Fintype K] in
theorem seen_load (v : V) : ∑ i ∈ S.seen v, Y.width i ≤ S.ordinaryLoad v := by
  unfold ordinaryLoad
  exact (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_right _ _)

theorem item_load (i : Place C) :
    ((S.backdrop.emitted p L).arity (.inl (.inl i)) : ℝ) ≤ S.stationLoad i + S.ordinaryLoad i.1 := by
  have hs := S.backdrop.station_le p L (.inl i)
  have hu := (sum_le_sum_of_subset (f := Y.width) (S.within i)).trans (S.seen_load i.1)
  have hp : push S.backdrop.owner (legWidth C) (.inl i) = legWidth C i := by
    simp [push]
  rw [hp, arity_item] at hs
  unfold stationLoad exteriorLoad
  have hv : ((∑ k ∈ S.reads i, Y.width k : ℕ) : ℝ) ≤ S.ordinaryLoad i.1 := Nat.cast_le.mpr hu
  push_cast at hs hv ⊢
  linarith only [hs, hv]

theorem hubs_load (v : V ⊕ V) :
    ((S.backdrop.emitted p L).arity (.inl (.inr v)) : ℝ) ≤ S.ordinaryLoad (Sum.elim id id v) := by
  have hs := S.backdrop.station_le p L (.inr v)
  have hp : push S.backdrop.owner (legWidth C) (.inr v) = 0 := by simp [push]
  rw [hp, add_zero] at hs
  refine hs.trans (Nat.cast_le.mpr ?_)
  cases v with
  | inl v => exact S.arity_hub v
  | inr v => rw [arity_storage]; exact S.seen_load v

theorem total_base : ∑ i, S.backdrop.base.width i ≤ ∑ v, S.ordinaryLoad v := by
  have h := S.backdrop.base.width_le_source (fun v : V => .inr (.inl v))
    (fun e => ⟨(S.start e.2).val, rfl⟩)
  exact h.trans (sum_le_sum (fun v _ => S.arity_hub v))

theorem ties_zero (i j : Place C) :
    (S.backdrop.emitted p L).ties (.inl (.inl i)) (.inl (.inl j)) = 0 := by
  have he (e : (S.backdrop.emitted p L).E) :
      (∀ w, (S.backdrop.emitted p L).src e ≠ .inl (.inl w)) ∨
        (∀ w, (S.backdrop.emitted p L).dst e ≠ .inl (.inl w)) := by
    rcases e with e | e | e
    · left; intro w h; cases h
    · left; intro w h; cases h
    · right; intro w h; cases h
  unfold Bundled.ties
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro e _
  rcases he e with hs | ht
  · rw [if_neg (fun h => hs i h.1), if_neg (fun h => hs j h.2), zero_add]
  · rw [if_neg (fun h => ht j h.2), if_neg (fun h => ht i h.1), zero_add]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
end

/-! # Concentration estimates for an emitted profile -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo
open Classical Finset Packing Rounds

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k d ℓ : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  (G : S.Geo P k) (hD : D = 2 ^ d) (hd : 4 ≤ D)
  {e : E → ℕ} (hb : G.Budgets d ℓ e) (p : Profile C e) (L : ℕ)

include hd hb

private theorem ordinary_le (v : V) : (S.ordinaryLoad v : ℝ) ≤ T :=
  (hb.ordinary v).trans (div_le_self (by positivity)
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ D by omega))))

private theorem sum_width : (∑ i, ((S.backdrop.emitted p L).width i : ℝ)) ≤
    (k + 1) * W * (1 + (d : ℝ)) := by
  have hp : (∑ i, (S.backdrop.base.width i : ℝ)) ≤ W := calc
    _ ≤ ∑ v, (S.ordinaryLoad v : ℝ) := by exact_mod_cast S.total_base
    _ ≤ (Fintype.card V : ℝ) * T := by
      simpa using sum_le_card_nsmul univ _ _ (fun v _ => G.ordinary_le hd hb v)
    _ ≤ _ := hb.occupied
  have hw : 0 ≤ W := (by positivity : 0 ≤ (Fintype.card V : ℝ) * T) |>.trans hb.occupied
  linarith only [S.backdrop.emitted_width p L, hp, hb.total, mul_nonneg hw (Nat.cast_nonneg d)]

private theorem max_core (v : (G.layout hD hd p L).Mobile) :
    ((S.backdrop.emitted p L).arity v.val : ℝ) ≤ T / (D : ℝ) ^ (ℓ + 2) := by
  let B := (T : ℝ) / (D : ℝ) ^ (ℓ + 3)
  have h₀ : 0 ≤ B := by unfold B; positivity
  have hcap : 2 * B ≤ T / (D : ℝ) ^ (ℓ + 2) := by
    unfold B
    rw [show ℓ + 3 = (ℓ + 2) + 1 by omega, pow_succ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (2 : ℝ) ≤ D := by exact_mod_cast (show 2 ≤ D by omega)
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (T : ℝ) * (D : ℝ) ^ (ℓ + 2) by positivity)]
  obtain ⟨(i | v) | s, hv⟩ := v
  · have hi : ¬ G.frozen i := fun h => hv ((G.fixed_item hD hd p L _).mpr h)
    have hl (j) : S.left j ≠ i := fun h => hi (h ▸ G.left j)
    have hr (j) : S.right j ≠ i := fun h => hi (h ▸ G.right j)
    have hload := S.item_load p L i
    simp [stationLoad, exteriorLoad, hl, hr] at hload
    have hi' := (add_le_add (hb.residue i hi) (hb.ordinary i.1))
    exact (hload.trans hi').trans (by rw [← two_mul]; exact hcap)
  · exact ((S.hubs_load p L v).trans (hb.ordinary _)).trans ((le_mul_of_one_le_left h₀ (by norm_num)).trans hcap)
  · have hm : 0 < M := by
      rcases s with ⟨_, j⟩ | ⟨_, j⟩ <;> exact Nat.zero_lt_of_lt j.isLt
    exact (mul_le_mul_iff_left₀ (by positivity : 0 < Real.sqrt M)).mp
      ((S.backdrop.chamber_le p L s).trans (hb.chambers _))

private theorem square_frozen :
    (∑ v : (G.layout hD hd p L).Frozen, ((S.backdrop.emitted p L).arity v.val : ℝ) ^ 2) ≤
      radius k * W * T := by
  have hW : 0 ≤ W := le_trans (by positivity) hb.occupied
  have hcount : (Fintype.card {i // G.frozen i} : ℝ) * T ≤ k * W := calc
    _ ≤ Fintype.card {i // G.frozen i} * (D : ℝ) * T := by
      gcongr
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ D by omega))
    _ ≤ _ := hb.collectors
  rw [← (G.frozenEquiv hD hd p L).sum_comp]
  calc
    _ ≤ ∑ i : {i // G.frozen i}, (2 * (S.stationLoad i.val) ^ 2 + 2 * (T : ℝ) ^ 2) := by
      apply sum_le_sum
      intro i _
      have ht := (S.item_load p L i.val).trans (add_le_add_right (G.ordinary_le hd hb i.val.1) _)
      have h₁ := pow_le_pow_left₀ (by positivity) ht 2
      change ((S.backdrop.emitted p L).arity (.inl (.inl i.val)) : ℝ) ^ 2 ≤ _
      nlinarith only [h₁, sq_nonneg (S.stationLoad i.val - T)]
    _ = 2 * (∑ i : {i // G.frozen i}, (S.stationLoad i.val) ^ 2) +
        2 * (Fintype.card {i // G.frozen i} * T) * T := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      ring
    _ ≤ 4 * (k : ℝ) * W * T := by
      linarith only [hb.square, mul_le_mul_of_nonneg_right hcount (Nat.cast_nonneg T)]
    _ ≤ _ := by gcongr; exact_mod_cast (show 4 * k ≤ radius k by unfold radius; omega)

theorem caps : (G.layout hD hd p L).Caps P ℓ := by
  have hW : 0 ≤ W := le_trans (by positivity) hb.occupied
  have hrad : 2 * (k + 1) ≤ radius k := by unfold radius; omega
  refine ⟨G.host_count hd, size_bound hb p L hd, ?_, ?_, ?_, G.square_frozen hD hd hb p L,
    G.max_core hD hd hb p L, ?_, ?_, ?_⟩
  · intro v
    refine ((contacts_bound hb p L hd v).trans ?_).trans (polynomial hd k)
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by positivity) (by decide))
  · rw [← Fintype.card_congr (G.frozenEquiv hD hd p L)]
    exact hb.collectors.trans (by gcongr; omega)
  · intro v
    obtain ⟨i, rfl⟩ := (G.frozenEquiv hD hd p L).surjective v
    calc
      _ ≤ S.stationLoad i.val + S.ordinaryLoad i.val.1 := S.item_load p L i.val
      _ ≤ (k : ℝ) * D * T + T := add_le_add (hb.max _ i.property) (G.ordinary_le hd hb _)
      _ ≤ ((k : ℝ) + 1) * D * T := by
        have hh : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
        linarith only [le_mul_of_one_le_left (Nat.cast_nonneg T) hh]
      _ ≤ _ := by gcongr; exact_mod_cast (show k + 1 ≤ radius k by omega)
  · intro v w
    obtain ⟨i, rfl⟩ := (G.frozenEquiv hD hd p L).surjective v
    obtain ⟨j, rfl⟩ := (G.frozenEquiv hD hd p L).surjective w
    change ((S.backdrop.emitted p L).ties (.inl (.inl i.val)) (.inl (.inl j.val)) : ℝ) ≤ _
    rw [ties_zero, Nat.cast_zero]
    positivity
  · have hx := G.external hD hd p L
    have hh := (S.backdrop.emitted p L).sum_mobile (fun v => ¬ (G.layout hD hd p L).fixed v)
      (fun i he => he (hx.1 i)) (fun i he => he (hx.2 i))
    calc
      _ ≤ 2 * (∑ i, ((S.backdrop.emitted p L).width i : ℝ)) := by exact_mod_cast hh
      _ ≤ 2 * ((k + 1) * W * (1 + (d : ℝ))) := mul_le_mul_of_nonneg_left (G.sum_width hd hb p L) (by positivity)
      _ = (2 * ((k : ℝ) + 1)) * W * (1 + d) := by ring
      _ ≤ _ := by gcongr; exact_mod_cast hrad
  · exact (G.sum_width hd hb p L).trans (by gcongr; exact_mod_cast (show k + 1 ≤ radius k by omega))

variable {u : ℕ} (hu : 0 < u)

abbrev output := (G.layout hD hd p L).finish (G.external hD hd p L) hu

omit hb in
theorem sum_output (x : Val a) (y : Val b) :
    ∑ p : Profile C e, p.sign * (G.output hD hd p L hu).diagram.eval x y =
      ∑ s, Surface.eval L C e (S.param x y s) := by
  rw [← S.eval x y (Surface.eval L C e)]
  have ht := S.backdrop.expansion (d := e) L Profile.widths x y
  refine Eq.trans ?_ (ht.trans ?_)
  · apply sum_congr rfl
    intro p _
    rw [output, Fanout.eval_finish, Bundled.eval_diagram]
  · congr!

theorem concentrated {N : ℕ} (hN : Fanout.exponent (radius k) ℓ ≤ N) (hs : u * D ^ N ≤ T) :
    Concentrated P (G.output hD hd p L hu) N d ℓ :=
  (G.layout hD hd p L).concentrated P hD hd (by unfold radius; omega) hN hu hs _
    (G.caps hD hd hb p L)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Angular -/

/-!
# Summing widths at cells and throughout the surface

The many untouched auxiliaries use their individual level bounds.
Charge all other residues by the private-species estimate, and use
the global number of collectors for the remaining legs.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo.Raw
open Classical Finset Rounds Real Packing
open SphereScale (Scales size budget probes q)

variable {F U X E V K : Type} [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k ℓ L B m : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} {thin : Place C → Prop} {selector : K → Prop}
  (hr : G.Raw ℓ L B m e thin selector) (s : Scales g ℓ D T L B m)
  (ha : M * r = m * B) (hb : M * t = m) (hM : M = SphereScale.chunks ℓ D)

include hr s ha hM in
private theorem seam_load (v : V) :
    push S.src (seamWidth C e) v + push S.dst (seamWidth C e) v ≤ 5 * (budget g : ℝ) ^ 2 * D * T := by
  let c := 5 * (budget g : ℝ) * D * T
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ (S.seamDegree v : ℝ) * c := by
      simp only [push, seamDegree, Packing.degree_sum, Packing.arityCost,
        ← sum_add_distrib, Nat.cast_sum, sum_mul, Nat.cast_add, add_mul, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
      apply sum_le_sum
      intro i _
      have hh : seamWidth C e i ≤ c := hr.seam_le s ha hM i
      split_ifs <;> linarith only [hh]
    _ ≤ budget g * c := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr.seams v)) hc
    _ = _ := by unfold c; ring

include hr s ha hb hM

private theorem site_load (v : V) (f : Place C → ℝ) (hf : ∀ i, f i ≤ legWidth C i)
    (A : ℝ) (hA : 0 ≤ A) (h : ∀ i, ¬thin i → f i ≤ A) :
    ∑ j, f ⟨v, j⟩ ≤ (budget g : ℝ) ^ 2 * D * T + (D : ℝ) ^ 5 * A := by
  have h₁ := hr.station_sum v (10 * (budget g : ℝ) * ((m : ℝ) * B)) A (by positivity) hA f
    (fun i hi => (hf i).trans (hr.thin_le s ha hb hM i hi)) h
  refine h₁.trans (add_le_add_left ?_ _)
  have hlarge : 16000 ≤ (budget g : ℝ) := by
    exact_mod_cast (show 16000 ≤ budget g by have := SphereScale.budget_large g; omega)
  calc
    _ = 16000 * (budget g : ℝ) * D * ((m : ℝ) * B * size ℓ D) := by unfold probes; push_cast; ring
    _ ≤ (budget g : ℝ) * budget g * D * T := by gcongr; exact_mod_cast s.lower
    _ = _ := by ring

theorem total_load : (∑ i, legWidth C i) + (∑ j, seamWidth C e j) ≤ 17 * (budget g : ℝ) ^ 2 * W := by
  have hW : 0 ≤ W := le_trans (by positivity) hr.occupied
  have sum_cell (f : V → ℝ) (A : ℝ) (hA : 0 ≤ A) (hf : ∀ v, f v ≤ A * D * T) :
      ∑ v, f v ≤ A * W := by
    have he := sum_le_card_nsmul univ f _ (fun i _ => hf i)
    simp only [card_univ, nsmul_eq_mul] at he
    linarith only [he, mul_le_mul_of_nonneg_left hr.occupied hA]
  have hseam : ∑ j, seamWidth C e j ≤ 5 * (budget g : ℝ) ^ 2 * W := by
    rw [← sum_push S.src]
    apply sum_cell _ _ (by positivity)
    intro v
    exact (le_add_of_nonneg_right (push_nonneg S.dst _ (fun _ => proxy_nonneg ..) _)).trans
      (hr.seam_load s ha hM v)
  let f (i : Place C) := if G.frozen i then 0 else legWidth C i
  have hmob : ∑ i, f i ≤ 2 * (budget g : ℝ) ^ 2 * W := by
    rw [Fintype.sum_sigma]
    apply sum_cell _ _ (by positivity)
    intro v
    have hf (i : Place C) : f i ≤ legWidth C i := by
      unfold f
      split_ifs <;> first | exact legWidth_nonneg .. | rfl
    have hh := hr.site_load s ha hb hM v f hf ((D : ℝ) ^ 3 * (T / (q ℓ D : ℝ))) (by positivity)
      (fun i _ => by unfold f; split_ifs with hi; positivity; exact hr.residue_le s ha hb hM i hi)
    have he : (D : ℝ) ^ 5 * ((D : ℝ) ^ 3 * (T / (q ℓ D : ℝ))) ≤ T := by
      rw [← mul_assoc, ← pow_add]
      exact (room s.Dpos (by decide)).trans
        (div_le_self (by positivity) (one_le_pow₀ (by exact_mod_cast s.Dpos)))
    have hp : 1 ≤ (budget g : ℝ) ^ 2 * D := by
      have : 1 ≤ budget g ^ 2 * D :=
        Nat.mul_pos (pow_pos (by have := SphereScale.budget_large g; omega) _) s.Dpos
      exact_mod_cast this
    linarith only [hh, he, mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg T)]
  have hfix : ∑ i : {i // G.frozen i}, legWidth C i.val ≤ 10 * (budget g : ℝ) ^ 2 * W := by
    have hh := sum_le_card_nsmul univ _ _ (fun (i : {i // G.frozen i}) _ => hr.leg_le s ha hb hM i.val)
    simp only [card_univ, nsmul_eq_mul] at hh
    linarith only [hh, mul_le_mul_of_nonneg_left hr.collectors (Nat.cast_nonneg (budget g))]
  have hsplit : (∑ i, legWidth C i) = ∑ i : {i // G.frozen i}, legWidth C i.val + ∑ i, f i := by
    rw [← sum_subtype (univ.filter G.frozen) (by simp) (legWidth C), sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold f
    split_ifs <;> simp
  linarith only [hsplit, hmob, hfix, hseam]

variable [Field F] [Fintype K]

theorem chamber_load (v : V) : S.backdrop.chamberLoad e v ≤ T / (D : ℝ) ^ (ℓ + 2) * sqrt M := by
  have hs := hr.seam_load s ha hM v
  have hl := hr.site_load s ha hb hM v (legWidth C) (fun _ => le_rfl)
    (10 * (budget g : ℝ) * D * T) (by positivity) (fun i _ => hr.leg_le s ha hb hM i)
  have hD : 16 ≤ (D : ℝ) := by exact_mod_cast (show 16 ≤ D by have := s.bound; omega)
  have hD' : 1 ≤ (D : ℝ) := by linarith
  have hg : (budget g : ℝ) ≤ D := by exact_mod_cast (show budget g ≤ D by have := s.large; omega)
  have hs' : S.backdrop.chamberLoad e v ≤ 6 * (budget g : ℝ) ^ 2 * D * T + (D : ℝ) ^ 5 * (10 * budget g * D * T) := by
    change push S.src _ v + push S.dst _ v + push Sigma.fst (legWidth C) v ≤ _
    rw [show push Sigma.fst (legWidth C) v = ∑ j, legWidth C ⟨v, j⟩ from sum_place _ _]
    linarith only [hs, hl]
  have hm : sqrt (M : ℝ) = q ℓ D := by
    rw [hM, SphereScale.chunks, Nat.cast_pow, sqrt_sq (by positivity)]
  calc
    _ ≤ _ := hs'
    _ ≤ 6 * (D : ℝ) ^ 2 * D * T + (D : ℝ) ^ 5 * (10 * D * D * T) := by gcongr
    _ ≤ 16 * (D : ℝ) ^ 7 * T := by
      linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD' (by decide : 3 ≤ 7))
        (Nat.cast_nonneg T)]
    _ ≤ (D : ℝ) ^ 8 * T := by rw [pow_succ' (D : ℝ) 7]; gcongr
    _ ≤ _ := by
      rw [hm, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm ((D : ℝ) ^ 8),
        mul_assoc, ← pow_add, q, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD' (by omega)) (by positivity)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo.Raw


