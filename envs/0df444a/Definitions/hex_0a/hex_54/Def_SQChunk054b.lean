-- Prove2me | Definitions.hex_0a.hex_54.Def_SQChunk054b
-- name    : SQChunk054b
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T01:27:22.328636+00:00
-- url     : https://prove2.me/theorems/0a54649a-3286-5bb6-89e1-4162ffde7f03
-- title:
--   SQChunk054b
-- statement:
--   SQChunk054b is a narrowed restage of the square-exponentiation chunk 054, replacing a prior version that timed out under server module compilation. It continues the published chain after chunk 053 and presents the same assembly data: template presentations, attachment frames, mixer choices, dictionary headers, hop trails, and attachment factors. The content is formulated with the standard finite-set and ordered interval machinery used throughout the square-exponentiation development.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/054b/chunk_54b.lean (SQ-fix lane, gate run165).

import Definitions.hex_37.hex_ff.Def_SQChunk053
import Mathlib.Order.Interval.Finset.Fin

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents -/

/-!
# A uniform representation of intermediate core networks

The scheme contains the table and port data. At each host a common
header records occupancy, frozen status and graph masks. A short
second field in each block encodes its load and history counters.
The decoder and the ordering for measuring tag lengths are shared
by all branches at this stage.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing
open scoped Classical

structure Template (F : Type) where
  scheme : Scheme F
  count : ℕ
  load : B count → ℝ
  park : B count → ℝ
  past : B count → ℕ
  order : B scheme.ℓ ≃ B scheme.ℓ
  full : Bool := true

namespace Template
variable {F T : Type} (D : Template F)

abbrev header := Format.pair (.pair .bit .bit)
  (.pair (Group.Flags D.scheme.d) (.vec D.scheme.h (.addr D.count)))

abbrev format := D.scheme.format.pair (.vec D.scheme.m D.header)

theorem width : D.format.width = 2 ^ D.scheme.m *
    (2 ^ D.scheme.d * (D.scheme.m + 2) + 2 + 2 ^ D.scheme.h * (D.scheme.ℓ + D.count)) := by
  simp only [format, header, Scheme.format, Fmt.rows, Group.Flags, Format.width_pair, Format.width_vec,
    Format.width_addr]
  rw [Format.width_bit]
  ring

variable (r : D.format.obj)

abbrev nav (i : B D.scheme.m) := (r.1 i).1
abbrev live (i : B D.scheme.m) := (r.2 i).1.1
abbrev frozen (i : B D.scheme.m) := (r.2 i).1.2
abbrev flags (i : B D.scheme.m) := (r.2 i).2.1
abbrev counter (i : B D.scheme.m) := (r.2 i).2.2

variable [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ}
  (G : HostNet F L D.scheme.h u)

/-- If noncore propagation is too slow to cross an edge in one
phase, the controller need only store the core graph. -/
abbrev adj := if D.full then G.N else G.C

structure Encodes where
  post : D.scheme.Posting r.1 G
  block : ∀ i, post.block i = cellIndex _ i
  live : ∀ i, D.live r i = true ↔ i ∈ Set.range post.host
  frozen : ∀ v, D.frozen r (post.host v) = true ↔ G.frozen v
  closed : ∀ v j, D.nav r (post.host v) j ∈ Set.range post.host
  reciprocal : Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) r.1
  edge : ∀ v w, w ∈ D.adj G v ↔ ∃ j, D.nav r (post.host v) j = post.host w ∧
    (D.flags r (post.host v) j).1 = true
  core : ∀ v w, w ∈ G.C v ↔ ∃ j, D.nav r (post.host v) j = post.host w ∧
    (D.flags r (post.host v) j).2 = true
  load : ∀ v i, D.load (D.counter r (post.host v) (post.block i)) = G.load v i
  park : ∀ v i, D.park (D.counter r (post.host v) (post.block i)) = push G.park L.charge (v, i)
  past : ∀ v i, D.past (D.counter r (post.host v) (post.block i)) = G.past (v, i)

def tagLength (i : B D.scheme.m) (t : B D.scheme.h) :=
  History.Dense.used (D.order ((r.1 i).2 t)).val

end Template
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # A board with one station per occurrence -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing Rounds

variable {F : Type} [Field F] {x y : Wire} (D : Template F)
  (r : D.format.obj) (P : Rounds.Board F x y D.scheme.h)

structure Presents where
  pres : D.scheme.Presentation r.1 P.diagram
  host : P.V ↪ B D.scheme.m
  vertex : ∀ v, pres.vertex v = (host (P.place v).1, cellIndex _ (P.place v).2, 0)
  directed : pres.Directed
  live : ∀ i, D.live r i = true ↔ i ∈ Set.range host
  closed : ∀ v j, D.nav r (host v) j ∈ Set.range host
  reciprocal : Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) r.1
  edge : ∀ v w, w ∈ P.adj v ↔ ∃ j, D.nav r (host v) j = host w ∧
    (D.flags r (host v) j).1 = true
  core : ∀ v w, w ∈ P.adj v ↔ ∃ j, D.nav r (host v) j = host w ∧
    (D.flags r (host v) j).2 = true
  load : ∀ v i, D.load (D.counter r (host v) (cellIndex _ i)) = push P.place P.charge (v, i)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! # A presentation of one concentrated term before cutting off its border -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing Rounds
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {u : ℕ}

structure Shows (D : Template F) (r : D.format.obj) (Q : LocalTerm F x y D.scheme.h u) where
  pres : D.scheme.Presentation r.1 Q.diagram
  host : Q.V ↪ B D.scheme.m
  vertex : ∀ v, pres.vertex v = (host (Q.frame.place v).1, cellIndex _ (Q.frame.place v).2, 0)
  directed : pres.Directed
  uniform : pres.Uniform u
  index : Q.V → Q.V → B D.scheme.d
  neighbor : ∀ v w i j, D.scheme.peer r.1 (pres.vertex v, i) = some (pres.vertex w, j) →
    (D.scheme.pattern r.1 (pres.vertex v)).peer 0 i =
      some (index (Q.frame.place v).1 (Q.frame.place w).1, 0, j)
  live : ∀ i, D.live r i = true ↔ i ∈ Set.range host
  frozen : ∀ v, D.frozen r (host v) = true ↔ Q.frame.frozen v
  closed : ∀ v j, D.nav r (host v) j ∈ Set.range host
  reciprocal : Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) r.1
  edge : ∀ v w, w ∈ Q.frame.N v ↔ ∃ j, D.nav r (host v) j = host w ∧ (D.flags r (host v) j).1 = true
  core : ∀ v w, w ∈ Q.frame.C v ↔ ∃ j, D.nav r (host v) j = host w ∧ (D.flags r (host v) j).2 = true
  charge : ∀ v, Q.charge v = Q.diagram.arity v + (u : ℝ)
  amount : ∀ i j, D.load (D.counter r i j) =
    ∑ v, if (pres.vertex v).1 = i ∧ (pres.vertex v).2.1 = j then Q.charge v else 0

variable (D : Template F)

abbrev cutCounter := Format.pair .bit (.addr D.count)

abbrev cut (u : ℕ) (scale : ℝ) : Template F where
  scheme := D.scheme.cut
  count := D.cutCounter.width
  load j :=
    let x := D.cutCounter.serial.symm j
    if x.1 then scale * D.load x.2 else max 0 (D.load x.2 - u)
  park j :=
    let x := D.cutCounter.serial.symm j
    if x.1 then D.load x.2 else 0
  past _ := 0
  order := Equiv.refl _
  full := true

def mobile (r : D.format.obj) (i : B D.scheme.m) := !(D.frozen r i)

def remove (u : ℕ) (scale : ℝ) (r : D.format.obj) : (D.cut u scale).format.obj :=
  (D.scheme.remove r.1 (D.mobile r), fun i =>
    ((r.2 i).1, (D.flags r i, fun j => D.cutCounter.serial (D.frozen r i, D.counter r i j))))

namespace Shows
variable {D} {r : D.format.obj} {Q : LocalTerm F x y D.scheme.h u} (s : D.Shows r Q)

theorem kept (v : Q.diagram.V) : D.mobile r (s.pres.vertex v).1 = true ↔ ¬ Q.freeze.frozen v := by
  rw [s.vertex]
  have h := (s.frozen (Q.frame.place v).1).trans (Q.frame.keep v)
  simp only [mobile, Bool.not_eq_true', ← h, Bool.eq_false_iff]

abbrev presentation := s.pres.freeze Q.freeze (D.mobile r) s.kept
abbrev oriented := s.pres.freeze_directed Q.freeze (D.mobile r) s.kept s.directed
abbrev sizes := s.pres.freeze_uniform Q.freeze (D.mobile r) s.kept (fun e => s.uniform e.val)
abbrev packets := s.presentation.packets s.oriented s.sizes

abbrev posting (hu : 0 < u) (L : Fringe Q.freeze.x Q.freeze.y Q.freeze.Fixed)
    (hL : L.tensor = Q.freeze.border.tensor) :
    D.scheme.cut.Posting (D.scheme.remove r.1 (D.mobile r)) (Q.frame.hostOf hu L hL s.packets) :=
  s.pres.freezePosting Q.freeze (D.mobile r) s.kept s.directed (fun e => s.uniform e.val)
    Q.frame hu L hL s.host (cellIndex _).toEmbedding s.index s.vertex s.neighbor

end Shows
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-!
# Reading loads and electing a grouping from the encoded host
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F T : Type} (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h)
local notation "M" => D.scheme.m
local notation "d" => D.scheme.d
local notation "n" => (D.scheme.h - a)

def position (u : B a) (v : B n) : B D.scheme.h :=
  cellIndex _ ((splitCell a ha).symm ((cellIndex a).symm u, (cellIndex _).symm v))

abbrev groupInput := Group.Input M d a n D.count

def groups (r : D.format.obj) : (D.groupInput a).obj :=
  fun i => (D.nav r i, D.live r i, D.flags r i, fun x y => D.counter r i (D.position a ha x y))

def relative (k : ℕ) (b : ℝ) (v : B D.count) := D.load v / ((2 : ℝ) ^ k * b)

variable [Field F]

theorem groups_circuit : Circuit F D.format (D.groupInput a) (D.groups a ha)
    (D.format.width + 2 * (D.groupInput a).width) := by
  let f : (D.groupInput a).pins → D.format.pins
    | (i, .inl j) => .inl (i, .inl j)
    | (i, .inr (.inl j)) => .inr (i, .inl (.inl j))
    | (i, .inr (.inr (.inl j))) => .inr (i, .inr (.inl j))
    | (i, .inr (.inr (.inr (x, y, j)))) => .inr (i, .inr (.inr (D.position a ha x y, j)))
  exact Circuit.project f (by rintro _ ⟨_, _ | (_ | (_ | ⟨_, _, _⟩))⟩ <;> rfl)

variable [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ} {r : D.format.obj}
  {G : HostNet F L D.scheme.h u} (p : D.Encodes r G) (k : ℕ) (b : ℝ)

theorem presents :
    Group.Presents (D.groups a ha r) p.post.host (D.adj G) G.C
      (Packing.relative k b (G.regroup a ha).load) (D.relative k b) := by
  refine ⟨p.live, p.closed, p.edge, p.core, ?_⟩
  intro v i j
  let q := (splitCell a ha).symm (i, j)
  have he : splitAddr G.V a ha (v, q) = ((v, i), j) := by
    unfold splitAddr
    simp [q]
  have hl := G.regroup_load a ha (v, q)
  rw [he] at hl
  have ht := p.load v q
  rw [p.block] at ht
  have hh : D.position a ha (cellIndex a i) (cellIndex n j) = cellIndex _ q := by
    simp [position, q]
  change D.load (D.counter r (p.post.host v) (D.position a ha _ _)) / _ = _
  rw [hh, ht]
  exact congrArg (fun a => a / ((2 : ℝ) ^ k * b)) hl.symm

variable (Δ C : ℕ)
def intervals (r : D.format.obj) := Group.labels Δ C (D.relative k b) (D.groups a ha r)

theorem grouping (hΔ : 0 < Δ) (hC : 0 < C) (hk : 1 ≤ k) (hn : k ≤ n) (hb : 0 < b)
    (hG : G.Bounded Δ C b) (delayed : D.full = false → n ≤ 32 * Nat.clog 2 (2 * C)) :
    ∃ g : Grouping (inGroup a G.N) (inGroup a G.C) Δ C k b (G.regroup a ha).load,
      ∀ v i, D.intervals a ha k b Δ C r (Group.embed p.post.host a v) (cellIndex n i) =
        intervalCode n (g.here v i).2 := by
  have hg := G.regroup_bounded a ha hG
  have hs : ∀ v w, w ∈ D.adj G v → v ∈ D.adj G w := by
    unfold adj
    split
    · exact G.ns
    · exact G.cs
  have hc : ∀ v, G.C v ⊆ D.adj G v := by
    unfold adj
    split
    · exact G.sub
    · exact fun _ => Finset.Subset.rfl
  have hsize : ∀ v, (D.adj G v).card ≤ C := by
    unfold adj
    split
    · exact hG.2.1
    · exact fun v => (Finset.card_le_card (G.sub v)).trans (hG.2.1 v)
  obtain ⟨q, hq⟩ := (D.presents a ha p k b).grouping hΔ hC hk hn hb hs G.cs hc hsize hG.1
    (fun v i => ⟨(G.regroup a ha).load_nonneg _ _, hg.2.2 _ _⟩)
  refine ⟨{ q with edge := ?_ }, hq⟩
  intro v w hw i
  by_cases e : w ∈ inGroup a (D.adj G) v
  · exact q.edge v w e i
  have hf : D.full = false := Bool.eq_false_iff.mpr (by
    intro h
    exact e (by simpa only [adj, if_pos h] using hw))
  have e' : w ∉ inGroup a G.C v := by simpa [adj, hf] using e
  rw [if_neg e']
  have h := (q.part w _ (q.mem w i)).1
  have hd := delayed hf
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-!
# Common addresses of child hosts

In core-only mode the stored neighbor width depends on the core
degree. Delayed noncore contacts are tracked separately.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F T : Type} (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (Δ C : ℕ)
local notation "n" => (D.scheme.h - a)
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d

abbrev bound := if D.full then C else Δ
abbrev size := m + (n + 1)
abbrev degree := Child.nextWidth n (D.bound Δ C) d
abbrev Graph := Neighborhood.Rows (D.size a) (D.degree a Δ C)
abbrev Status := Format.vec (D.size a) .bit

def childNav (r : D.format.obj) : (D.Graph a Δ C).obj :=
  Child.neighbors n (D.bound Δ C) (Child.fromGroup (D.groups a ha r) false)

def childCore (r : D.format.obj) :=
  Child.neighbors n Δ (Child.fromGroup (D.groups a ha r) true)

def childLive (r : D.format.obj) (j : B (D.size a)) :=
  let t := Match.rowIndex m (n + 1) j
  D.live r t.1 && decide (t.2 ∈ Set.range (intervalCode n))

def childFrozen (r : D.format.obj) (j : B (D.size a)) :=
  D.frozen r (Match.rowIndex m (n + 1) j).1

theorem childSelf (r : D.format.obj) (j : B (D.size a)) : D.childNav a ha Δ C r j 0 = j :=
  Neighborhood.origin

variable [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ} {r : D.format.obj}
  {G : HostNet F L D.scheme.h u} (p : D.Encodes r G)

theorem child_live (j : B (D.size a)) :
    D.childLive a r j = true ↔ j ∈ Set.range (Child.host p.post.host n) := by
  simp only [childLive, Bool.and_eq_true, decide_eq_true_eq, p.live]
  constructor
  · rintro ⟨⟨v, hv⟩, ⟨t, ht⟩⟩
    refine ⟨(v, t), (Match.rowIndex m (n + 1)).injective ?_⟩
    rw [Child.host_parts]
    exact Prod.ext hv ht
  · rintro ⟨v, rfl⟩
    rw [Child.host_parts]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem child_presents :
    Child.Presents (D.adj G) p.post.host (Child.fromGroup (D.groups a ha r) false) :=
  Child.presents (D.presents a ha p 0 1) false

theorem core_presents :
    Child.Presents G.C p.post.host (Child.fromGroup (D.groups a ha r) true) :=
  Child.presents (D.presents a ha p 0 1) true

omit [Field F] in
theorem bound_pos (hd : 0 < Δ) (hc : Δ ≤ C) : 0 < D.bound Δ C := by
  unfold bound
  split <;> omega

include p in
theorem child_reciprocal (hd : 0 < Δ) (hc : Δ ≤ C) (A : Format) (f : B (D.size a) → A.obj) :
    Fmt.Reciprocal A (fun i => (D.childNav a ha Δ C r i, f i)) := by
  refine (D.child_presents a ha p).reciprocal (D.bound_pos Δ C hd hc) ?_ A f
  unfold adj
  split
  · exact G.ns
  · exact G.cs

theorem child_hop (hd : 0 < Δ) (hc : Δ ≤ C) (v w : Site G.V n)
    (hw : w ∈ (G.project a ha Δ C hc).C v) :
    let nav := D.childNav a ha Δ C r
    let H := Child.host p.post.host n
    nav (H v) (Child.index nav (H v) (H w)) = H w := by
  apply (D.child_presents a ha p).nav (D.bound_pos Δ C hd hc)
  by_cases h : D.full = true
  · rw [adj, bound, if_pos h, if_pos h]
    exact (G.project a ha Δ C hc).sub v hw
  · rw [adj, bound, if_neg h, if_neg h]
    exact hw

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! # Cost of the common child address and mask computations -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h)
  (Δ C : ℕ)
local notation "n" => (D.scheme.h - a)
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "j" => D.size a
local notation "v" => D.degree a Δ C

def navCost (degree : ℕ) :=
  D.format.width + 3 * (D.groupInput a).width + 68 * (Child.Input m d).width +
    2 ^ j * (100 + (j + 2 ^ degree)) ^ 201

theorem nav_net (core : Bool) (deg : ℕ) :
    Circuit F D.format (Neighborhood.Rows j (Child.nextWidth n deg d))
      (fun r => Child.neighbors n deg (Child.fromGroup (D.groups a ha r) core))
      (D.navCost a (Child.nextWidth n deg d)) := by
  let prep := (D.groups_circuit a ha).comp (Child.fromGroup_circuit F core)
  obtain ⟨k, hk, h⟩ := Child.cheap F m d n deg
  refine (prep.comp hk).mono ?_
  change _ + _ + k ≤ 2 ^ j * (100 + (j + 2 ^ Child.nextWidth n deg d)) ^ 201 at h
  unfold navCost
  change D.format.width + 2 * (D.groupInput a).width +
    ((D.groupInput a).width + 68 * (Child.Input m d).width) + k ≤ _
  omega

def statusCost := D.format.width + 34 * (D.Status a).width

theorem status_net :
    Circuit F D.format (D.Status a) (D.childLive a) (D.statusCost a) := by
  have h : Install.Depends ((D.Status a).code ∘ D.childLive a ∘ D.format.code.symm) 1 := by
    rintro ⟨i, ⟨⟩⟩
    let p := (Match.rowIndex m (n + 1) i).1
    let pin : D.format.pins := .inr (p, .inl (.inl ()))
    refine ⟨{pin}, by simp, fun x y he => ?_⟩
    change (x pin && _) = (y pin && _)
    rw [he pin (by simp)]
  exact h.bnet F

def childCost := 4 * (5 * D.format.width + D.statusCost a + D.navCost a v)

theorem child_map {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) :
    Map F u L D.format ((D.Status a).pair (D.Graph a Δ C))
      (fun r => (D.childLive a r, D.childNav a ha Δ C r)) (D.childCost a Δ C) :=
  Map.circuit hu ((D.status_net a).pair (D.nav_net a ha false (D.bound Δ C)))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Frame -/

/-!
# Keeping frozen tables while the core moves

A second local record contains the full border and the tether endpoints.
Host addresses and the block number are shared with the core record. The
first station slot is reserved for the core, even if it is empty.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing

structure Attachment {F : Type} (D : Template F) where
  k : ℕ
  e : ℕ
  ℓ : ℕ
  decode : B ℓ → Pattern F D.scheme.d k e
  live : B ℓ → B k → Bool
  charge : B ℓ → B k → ℝ
  coreSpan : B D.scheme.e ↪ B e

namespace Attachment

variable {F T : Type} {D : Template F} (A : Attachment D)

abbrev scheme : Scheme F :=
  ⟨D.scheme.m, D.scheme.d, D.scheme.h, A.k, A.e, A.ℓ, A.decode⟩

abbrev label := Format.vec D.scheme.m (.vec D.scheme.h (.addr A.ℓ))

abbrev format := D.format.pair A.label

def rows (r : A.format.obj) : A.scheme.format.obj :=
  fun v => (D.nav r.1 v, r.2 v)

theorem width : A.format.width = D.format.width + 2 ^ D.scheme.m * (2 ^ D.scheme.h * A.ℓ) := by
  simp only [format, label, Format.width_pair, Format.width_vec, Format.width_addr]

variable [Field F] [Fintype T] {x y a b : Wire} {u : ℕ} {L : Fringe x y T}
variable (r : A.format.obj) (G : HostNet F L D.scheme.h u) (Z : Border F T a b x y)

/-- The core and the border records must describe the same individual
core bits, in order. A frozen table is kept on its own assigned slot. -/
structure Encloses where
  full : D.full = true
  tether : L.tensor = Z.tensor
  core : D.Encodes r.1 G
  pres : A.scheme.Presentation (A.rows r) (Z.attach G.diagram)
  directed : pres.Directed
  occupied : ∀ v : A.scheme.Vtx, A.live (r.2 v.1 v.2.1) v.2.2 = true ↔ v ∈ Set.range pres.vertex
  slot : T → B A.k
  positive : ∀ t, slot t ≠ 0
  internal : ∀ v, pres.vertex (.inl v) =
    (core.post.host (G.units.place v).1, core.post.block (G.units.place v).2, 0)
  frozen : ∀ t, pres.vertex (.inr t) =
    (core.post.host (G.park t).1, core.post.block (G.park t).2, slot t)
  charge : ∀ t, A.charge (r.2 (core.post.host (G.park t).1) (core.post.block (G.park t).2))
    (slot t) = L.charge t
  ordered : ∀ v (j : G.diagram.Port v),
    (pres.pin (.inl v) j).1 = A.coreSpan (core.post.pin v j).1 ∧
      (pres.pin (.inl v) j).2.val = (core.post.pin v j).2.val

variable {r G Z A}

theorem Encloses.distinct (q : A.Encloses r G Z) {v w : T}
    (h : G.park v = G.park w) (hs : q.slot v = q.slot w) : v = w := by
  apply Sum.inr.inj
  apply q.pres.vertex.injective
  rw [q.frozen, q.frozen, h, hs]

end Attachment
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Common stage boundary while the border is retained -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Packing Coloring

variable {F : Type} [Field F] {D : Template F} (A : Attachment D)
    (x y : Wire) (u height : ℕ)

structure Data where
  T : Type
  [finite : Fintype T]
  a : Wire
  b : Wire
  L : Fringe a b T
  G : HostNet F L D.scheme.h u
  Z : Border F T x y a b
  raw : A.format.obj
  q : A.Encloses raw G Z

attribute [instance] Data.finite

abbrev volume (m : ℕ) := 2 ^ m + wd x + wd y
abbrev payload (m : ℕ) := Fmt.payload m (volume x y m) height
abbrev port := A.format.pair (payload x y height D.scheme.m)

namespace Data
variable {A x y u height} (X : Data A x y u)

abbrev diagram := X.Z.attach X.G.diagram
abbrev Fits (height : ℕ) := A.scheme.Fits (A.rows X.raw) (volume x y D.scheme.m) height

def data (fit : X.Fits height) (i : Val x) (j : Val y) : (payload x y height D.scheme.m).obj :=
  A.scheme.store _ fit (X.q.pres.exterior i j)

def Neutral := ∀ v, X.G.diagram.arity v = 0 → ∀ t, Transcript.sample (X.G.diagram.table v) t = 1

end Data

def frame (P : Data A x y u → Prop) : Assembly.Snapshot.{1} F x y where
  state := {X : Data A x y u // P X ∧ X.Fits height}
  eval i := i.val.diagram.eval
  port := A.port x y height
  encode i a b := (i.val.raw, i.val.data i.property.2 a b)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Assembly.Mixer.Choice -/

/-!
# Reading contact loads from local patterns

The neighbor list may repeat the host itself. Choose one column per
oriented core contact, using the occupied column whenever there are
demands. All other columns contribute zero to the mixer score.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Finset Coloring Packing
open scoped Classical

def Pattern.uses {F : Type} {d k e : ℕ} (P : Pattern F d k e) (j : B d) :
    Finset (B e) := univ.filter fun s => (P.outgoing s).1 = true ∧ (P.outgoing s).2.1 = j

namespace Template.Encodes

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ}
  {D : Template F} {G : HostNet F L D.scheme.h u} {r : D.format.obj} (p : D.Encodes r G)
  (hu : 0 < u)

def contactCol (c : CoreContact G.C) : B D.scheme.d :=
  let j := p.post.index c.val.1 c.val.2
  if D.nav r (p.post.host c.val.1) j = p.post.host c.val.2 then j
  else ((p.core _ _).mp c.property).choose

theorem nav_contact (c : CoreContact G.C) :
    D.nav r (p.post.host c.val.1) (p.contactCol c) = p.post.host c.val.2 := by
  unfold contactCol
  dsimp only
  split_ifs with he
  · exact he
  · exact ((p.core _ _).mp c.property).choose_spec.1

def contactLoc (c : CoreContact G.C) := (p.post.host c.val.1, p.contactCol c)

theorem contact_inj : Function.Injective p.contactLoc := by
  intro c z he
  obtain ⟨hs, ht⟩ := Prod.mk.inj he
  have hp := p.nav_contact c
  rw [hs, ht, p.nav_contact] at hp
  exact Subtype.ext (Prod.ext (p.post.host.injective hs) (p.post.host.injective hp.symm))

include hu in
theorem col_unit (i : G.E) : p.contactCol ((coreDemands G.ix G.edge).contact i) =
    p.post.index (G.src i) (G.dst i) := if_pos (p.post.target hu i)

def usedCol (v : G.V) (b : Cell D.scheme.h) (j : B D.scheme.d) :=
  (D.scheme.decode ((r.1 (p.post.host v)).2 (cellIndex _ b))).uses j

include hu in
theorem used_iff (v : G.V) (b : Cell D.scheme.h) (j : B D.scheme.d) (s : B D.scheme.e) :
    s ∈ p.usedCol v b j ↔ ∃ i, G.src i = v ∧ G.ix i = b ∧ p.post.stub i false = s ∧
      p.contactCol ((coreDemands G.ix G.edge).contact i) = j := by
  unfold usedCol Pattern.uses
  rw [mem_filter, ← p.block]
  simp only [mem_univ, true_and]
  change (p.post.localStub v b s).1 = true ∧ (p.post.localStub v b s).2.1 = j ↔ _
  rw [p.post.active hu]
  constructor
  · rintro ⟨⟨i, rfl, rfl, rfl⟩, hh⟩
    rw [p.post.local_slot] at hh
    exact ⟨i, rfl, rfl, rfl, (p.col_unit hu i).trans hh⟩
  · rintro ⟨i, rfl, rfl, rfl, hc⟩
    exact ⟨⟨i, rfl, rfl, rfl⟩, (congrArg Prod.fst (p.post.local_slot i)).trans
      ((p.col_unit hu i).symm.trans hc)⟩

include hu in
theorem unused (v : G.V) (b : Cell D.scheme.h) (j : B D.scheme.d)
    (idle : (p.post.host v, j) ∉ Set.range p.contactLoc) : p.usedCol v b j = ∅ := by
  apply eq_empty_of_forall_notMem
  intro s hs
  obtain ⟨i, hv, _, _, hj⟩ := (p.used_iff hu _ _ _ _).mp hs
  exact idle ⟨(coreDemands G.ix G.edge).contact i, Prod.ext (congrArg p.post.host hv) hj⟩

include hu in
theorem contact_load (c : CoreContact G.C) (b : Cell D.scheme.h) (w : ℝ) :
    (coreDemands G.ix G.edge).amounts w c b = (p.usedCol c.val.1 b (p.contactCol c)).card * w := by
  let J := coreDemands G.ix G.edge
  let A := univ.filter fun i => J.edge i = (c, b)
  have hi (i : G.E) (he : i ∈ A) : G.src i = c.val.1 ∧ G.ix i = b := by
    obtain ⟨hc, hb⟩ := Prod.mk.inj (mem_filter.mp he).2
    exact ⟨congrArg (fun t => t.val.1) hc, hb⟩
  have hs : A.card = (p.usedCol c.val.1 b (p.contactCol c)).card := by
    apply card_bij (fun i _ => p.post.stub i false)
    · intro i he
      apply (p.used_iff hu _ _ _ _).mpr
      exact ⟨i, (hi i he).1, (hi i he).2, rfl, congrArg p.contactCol (Prod.mk.inj (mem_filter.mp he).2).1⟩
    · intro i h₁ j h₂ he
      apply p.post.distinct hu
      simp only [Scheme.Posting.span, Scheme.spanAt, Scheme.side, Bool.cond_false,
        (hi i h₁).1, (hi i h₁).2, (hi j h₂).1, (hi j h₂).2, he]
    · intro s hs
      obtain ⟨i, hv, hb, he, hc⟩ := (p.used_iff hu _ _ _ _).mp hs
      refine ⟨i, mem_filter.mpr ⟨mem_univ _, Prod.ext ?_ hb⟩, he⟩
      exact p.contact_inj (Prod.ext (congrArg p.post.host hv) hc)
  unfold Demands.amounts push
  rw [← hs, ← nsmul_eq_mul, ← sum_const]
  unfold A J
  rw [sum_filter]
  exact sum_congr rfl (fun i _ => by split_ifs <;> rfl)

end Template.Encodes
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Position and contact rows for the reset

Flatten a host and a short column index. Reserve one column for
the load of the position and one per neighboring host for outgoing
demands. All duplicate and unused contact columns have zero load.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing Finset
open scoped Classical

variable {F : Type} (D : Template F)

abbrev widthCols := D.scheme.d + 1
abbrev profileBits := D.scheme.ℓ + D.count
abbrev profileShape (k : ℕ) := Mixing.Records D.scheme.m D.widthCols D.scheme.h k D.profileBits

def heads {k : ℕ} (on : Bool) (a : B k) (near : B D.scheme.d → B k)
    (i : B D.widthCols) : (Mixing.Header k).obj :=
  ((halves D.scheme.d).symm i).elim (fun j => (on && decide (j = 0), false, a))
    (fun j => (on, true, max a (near j)))

def profile {k : ℕ} (r : D.format.obj) (base : B D.scheme.m → B k) : (D.profileShape k).obj :=
  fun v => (D.heads (D.live r v) (base v) (base ∘ D.nav r v),
    fun i => (Match.rowIndex D.scheme.ℓ D.count).symm ((r.1 v).2 i, D.counter r v i))

def getLoad (u Z d : ℕ) (x : B D.profileBits) (i : B D.widthCols) : B d :=
  let p := Match.rowIndex D.scheme.ℓ D.count x
  Fin.ofNat _ <| ((halves D.scheme.d).symm i).elim
    (fun _ => ⌊D.load p.2 * Z⌋₊)
    (fun j => ((D.scheme.decode p.1).uses j).card * u * Z)

def col (v : B D.scheme.m) (j : B D.scheme.d ⊕ B D.scheme.d) :=
  (Match.rowIndex D.scheme.m D.widthCols).symm (v, halves D.scheme.d j)

theorem header_col {k : ℕ} (r : D.format.obj) (base : B D.scheme.m → B k) v j :
    Mixing.header (D.profile r base) (D.col v j) =
      j.elim (fun i => (D.live r v && decide (i = 0), false, base v))
        (fun i => (D.live r v, true, max (base v) (base (D.nav r v i)))) := by
  simp [Mixing.header, profile, col, heads]

theorem digit_col {k : ℕ} (r : D.format.obj) (base : B D.scheme.m → B k) u Z d v j b :
    (Mixing.digit (D.getLoad u Z d) (D.profile r base) (D.col v j) b).val =
      (j.elim (fun _ => ⌊D.load (D.counter r v b) * Z⌋₊)
        (fun i => ((D.scheme.decode ((r.1 v).2 b)).uses i).card * u * Z)) % 2 ^ d := by
  simp [Mixing.digit, profile, col, getLoad]

namespace Encodes

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u k : ℕ}
  {D : Template F} {G : HostNet F L D.scheme.h u} {r : D.format.obj} (p : D.Encodes r G)

def rowId : G.V ⊕ CoreContact G.C ↪ B (D.scheme.m + D.widthCols) where
  toFun := Sum.elim (fun v => D.col (p.post.host v) (.inl 0))
    (fun c => D.col (p.contactLoc c).1 (.inr (p.contactLoc c).2))
  inj' := by
    rintro (v|c) (w|e) he <;>
      simp only [Sum.elim_inl, Sum.elim_inr, col, Equiv.symm_apply_eq, Equiv.apply_symm_apply,
        Prod.mk.injEq, (halves D.scheme.d).injective.eq_iff, reduceCtorEq, and_false] at he
    · exact congrArg Sum.inl (p.post.host.injective he.1)
    · exact congrArg Sum.inr (p.contact_inj (Prod.ext he.1 (Sum.inr.inj he.2)))

def depth (b : B D.scheme.m → B k) (v : G.V) := (b (p.post.host v)).val

theorem header_node (b : B D.scheme.m → B k) (v : G.V) :
    Mixing.header (D.profile r b) (p.rowId (.inl v)) = (true, false, b (p.post.host v)) := by
  change Mixing.header _ (D.col (p.post.host v) (.inl 0)) = _
  simp [D.header_col, (p.live _).mpr ⟨v, rfl⟩]

theorem header_link (b : B D.scheme.m → B k) (c : CoreContact G.C) :
    Mixing.header (D.profile r b) (p.rowId (.inr c)) =
      (true, true, max (b (p.post.host c.val.1)) (b (p.post.host c.val.2))) := by
  change Mixing.header _ (D.col (p.post.host c.val.1) (.inr (p.contactCol c))) = _
  simp [D.header_col, (p.live _).mpr ⟨c.val.1, rfl⟩, p.nav_contact]

theorem idle_col (hu : 0 < u) (b : B D.scheme.m → B k) (Z d : ℕ) (i : B (D.scheme.m + D.widthCols))
    (hi : i ∉ Set.range p.rowId) :
    (Mixing.header (D.profile r b) i).1 = false ∨
      ∀ z, (Mixing.digit (D.getLoad u Z d) (D.profile r b) i (cellIndex _ z)).val = 0 := by
  obtain ⟨⟨v, j⟩, rfl⟩ := (Match.rowIndex _ _).symm.surjective i
  obtain ⟨q, rfl⟩ := (halves _).surjective j
  change D.col v q ∉ Set.range p.rowId at hi
  change (Mixing.header _ (D.col v q)).1 = false ∨ _
  rw [D.header_col]
  by_cases hl : D.live r v = true
  swap
  · left
    cases q <;> simp [Bool.eq_false_iff.mpr hl]
  obtain ⟨w, rfl⟩ := (p.live _).mp hl
  cases q with
  | inl j =>
    have hn : j ≠ 0 := by rintro rfl; exact hi ⟨.inl w, rfl⟩
    left; simp [hn]
  | inr j =>
    right
    intro z
    have hn : (p.post.host w, j) ∉ Set.range p.contactLoc := by
      rintro ⟨c, hc⟩
      exact hi ⟨.inr c, congrArg (fun t : B D.scheme.m × B D.scheme.d => D.col t.1 (.inr t.2)) hc⟩
    change (Mixing.digit _ _ (D.col _ (.inr j)) _).val = _
    rw [D.digit_col]
    change ((p.usedCol w z j).card * u * Z) % 2 ^ d = 0
    simp [p.unused hu _ _ _ hn]

end Encodes
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! # Correctness of load extraction from a posting -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Encodes
open Coloring Packing Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u k d Z : ℕ}
  {D : Template F} {G : HostNet F L D.scheme.h u} {r : D.format.obj} (p : D.Encodes r G)
  (hu : 0 < u) (b : B D.scheme.m → B k)

omit [Field F] in
include hu in
theorem amounts_le (c : CoreContact G.C) (z : Cell D.scheme.h) :
    (coreDemands G.ix G.edge).amounts u c z ≤ G.load c.val.1 z := by
  refine ((coreDemands G.ix G.edge).amount_le u (by positivity) c false z).trans ?_
  unfold Demands.incident
  rw [← degree_push]
  exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load _ _)

theorem digit_self (v : G.V) (z : Cell D.scheme.h)
    (bound : ∃ n : B d, G.load v z * Z = n.val) :
    (Mixing.digit (D.getLoad u Z d) (D.profile r b) (p.rowId (.inl v)) (cellIndex _ z)).val =
      G.load v z * Z := by
  obtain ⟨n, hn⟩ := bound
  change ((Mixing.digit _ _ (D.col _ (.inl 0)) _).val : ℝ) = _
  rw [D.digit_col, Sum.elim_inl, ← p.block, p.load, hn, Nat.floor_natCast, Nat.mod_eq_of_lt n.isLt]

include hu in
theorem digit_link (c : CoreContact G.C) (z : Cell D.scheme.h)
    (bound : ∃ n : B d, G.load c.val.1 z * Z = n.val) :
    (Mixing.digit (D.getLoad u Z d) (D.profile r b) (p.rowId (.inr c)) (cellIndex _ z)).val =
      (coreDemands G.ix G.edge).amounts u c z * Z := by
  obtain ⟨n, hn⟩ := bound
  let j := (p.usedCol c.val.1 z (p.contactCol c)).card
  have hc : (coreDemands G.ix G.edge).amounts u c z = j * (u : ℝ) := p.contact_load hu c z u
  have hj : j * u * Z < 2 ^ d := by
    have h' := mul_le_mul_of_nonneg_right (amounts_le hu c z) (Nat.cast_nonneg (α := ℝ) Z)
    rw [hc, hn] at h'
    have : j * u * Z ≤ n.val := by exact_mod_cast h'
    exact this.trans_lt n.isLt
  change ((Mixing.digit _ _ (D.col _ (.inr (p.contactCol c))) _).val : ℝ) = _
  rw [D.digit_col, Sum.elim_inr, hc]
  change ((j * u * Z % 2 ^ d : ℕ) : ℝ) = _
  simp only [Nat.mod_eq_of_lt hj, Nat.cast_mul]

include hu in
theorem profiled (hk : D.scheme.h < 2 ^ k) (depths : ∀ v, p.depth b v ≤ D.scheme.h)
    (g : ℕ) (hg : 4 * g ^ 2 < 2 ^ d) (hw : 6 * 2 ^ D.scheme.h < 2 ^ d) (hZ : 0 < Z)
    (bound : ∀ v z, ∃ n : B d, G.load v z * Z = n.val) (W : ℝ) (hW : 0 < W) :
    let E := coreDemands G.ix G.edge
    Mixing.Encodes (p.depth b) (contactDepth (p.depth b) E.ends) (fun v z => G.load v z / W)
      (E.amounts (u / W)) g hk (Mixing.rows g (D.getLoad u Z d) (D.profile r b)) p.rowId (1 / (Z * W)) := by
  intro E
  have hq c : contactDepth (p.depth b) E.ends c ≤ D.scheme.h := max_le (depths _) (depths _)
  apply Mixing.encodes _ _ _ _ _ _ _ _ _ _ depths hq hg hw
  · intro v
    exact p.header_node b v
  · intro c
    exact p.header_link b c
  · exact p.idle_col hu b Z d
  · intro i z
    have ht : (Z : ℝ) ≠ 0 := by positivity
    cases i with
    | inl v =>
      rw [p.digit_self b v z (bound v z)]
      change G.load v z / W = _
      field_simp
    | inr c =>
      rw [p.digit_link hu b c z (bound c.val.1 z)]
      change E.amounts (u / W) c z = _
      unfold Demands.amounts
      rw [push_div]
      dsimp only [E]
      field_simp

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Encodes
end

/-!
# Computing base depths from the navigation masks

A port may repeat its own host address. Take the maximum of all
reported lower bounds. Missing tethers are harmless when their
delay exceeds the entire range of possible base depths.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
open Coloring Packing Finset
open scoped Classical

variable {m d k : ℕ}

def update (Δ D : ℕ) (marks : (Group.Flags d).obj) (start : ℕ) (neighbor : B d → ℕ) :=
  max start (univ.sup fun j => if (marks j).2 then neighbor j - 32 * Nat.clog 2 (2 * Δ)
    else if (marks j).1 then neighbor j - 32 * Nat.clog 2 (2 * D) else 0)

def wave (Δ D : ℕ) (nav : B m → B d → B m) (flags : B m → (Group.Flags d).obj)
    (start : B m → B k) : ℕ → B m → B k
  | 0 => start
  | n + 1 => fun v => Fin.ofNat _ (update Δ D (flags v) (start v).val
      (fun j => (wave Δ D nav flags start n (nav v j)).val))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Encodes
open Coloring Packing Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u k : ℕ}
  {A : Template F} {G : HostNet F L A.scheme.h u} {r : A.format.obj} (p : A.Encodes r G)
  {a Δ D : ℕ}

private theorem update_eq (hle : Δ ≤ D) (late : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
    (v : G.V) (l : ℕ) (lo : a ≤ l) (f : B A.scheme.m → ℕ) (high : ∀ w, f (p.post.host w) ≤ A.scheme.h) :
    Mixing.update Δ D (A.flags r (p.post.host v)) l (f ∘ A.nav r (p.post.host v)) =
      max l ((G.N v).sup fun z => f (p.post.host z) - 8 * resetDelay G.C Δ D v z) := by
  let M := A.flags r (p.post.host v)
  let N := A.nav r (p.post.host v)
  let cost j := if (M j).2 then f (N j) - 32 * Nat.clog 2 (2 * Δ)
    else if (M j).1 then f (N j) - 32 * Nat.clog 2 (2 * D) else 0
  let due z := f (p.post.host z) - 8 * resetDelay G.C Δ D v z
  change max l (univ.sup cost) = max l ((G.N v).sup due)
  have edge i z (hz : N i = p.post.host z) (hi : (M i).1 = true) : z ∈ G.N v := by
    have he := (p.edge v z).mpr ⟨i, hz, hi⟩
    unfold Template.adj at he
    split_ifs at he
    · exact he
    · exact G.sub _ he
  have core i z (hz : N i = p.post.host z) (hi : (M i).2 = true) : z ∈ G.C v :=
    (p.core v z).mpr ⟨i, hz, hi⟩
  have low := Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 hle)
  apply le_antisymm
  · refine max_le_max_left l (Finset.sup_le fun i _ => ?_)
    obtain ⟨z, hz⟩ := p.closed v i
    have eq : N i = p.post.host z := hz.symm
    unfold cost
    rw [eq]
    split_ifs with hc he
    · have hh := core i z eq hc
      apply le_trans _ (le_sup (f := due) (G.sub _ hh))
      simp only [due, resetDelay, if_pos hh]
      omega
    · apply le_trans _ (le_sup (f := due) (edge i z eq he))
      unfold due resetDelay
      split_ifs <;> omega
    · exact Nat.zero_le _
  refine max_le (le_max_left _ _) (Finset.sup_le fun z hz => ?_)
  by_cases hc : z ∈ G.C v
  · obtain ⟨i, hi, hm⟩ := (p.core v z).mp hc
    refine le_trans ?_ ((le_sup (f := cost) (mem_univ i)).trans (le_max_right _ _))
    change N i = _ at hi
    change (M i).2 = true at hm
    simp only [due, resetDelay, if_pos hc, cost, hm, ite_true, hi]
    omega
  by_cases full : A.full = true
  · obtain ⟨i, hi, hm⟩ := (p.edge v z).mp (by simpa [Template.adj, full] using hz)
    refine le_trans ?_ ((le_sup (f := cost) (mem_univ i)).trans (le_max_right _ _))
    change N i = _ at hi
    change (M i).1 = true at hm
    simp only [due, resetDelay, if_neg hc, cost, hm, ite_true, hi]
    split_ifs <;> omega
  · apply le_max_of_le_left
    have ht := late (Bool.eq_false_iff.mpr full)
    have := high z
    simp only [due, resetDelay, if_neg hc]
    omega

theorem wave_eq (hle : Δ ≤ D) (late : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
    (hk : A.scheme.h < 2 ^ k) (l : G.V → ℕ) (s : B A.scheme.m → B k)
    (bounds : ∀ v, a ≤ l v ∧ l v ≤ A.scheme.h) (init : ∀ v, (s (p.post.host v)).val = l v)
    (n : ℕ) (v : G.V) :
    (Mixing.wave Δ D (A.nav r) (A.flags r) s n (p.post.host v)).val =
      iterateDepth G.N (resetDelay G.C Δ D) l n v := by
  let iter := iterateDepth G.N (resetDelay G.C Δ D) l
  have bound n v : iter n v ≤ A.scheme.h :=
    depth_bounded _ _ _ (fun _ => A.scheme.h) (fun v => (bounds v).2)
      (fun _ _ _ => Nat.le_add_right _ _) n v
  induction n generalizing v with
  | zero => exact init v
  | succ n ih =>
    let f j := (Mixing.wave Δ D (A.nav r) (A.flags r) s n j).val
    have hm := p.update_eq hle late v (l v) (bounds v).1 f (fun w => (ih w).trans_le (bound n w))
    change Mixing.update Δ D _ _ (f ∘ _) % 2 ^ k = _
    rw [init, hm]
    simp only [f, ih]
    exact Nat.mod_eq_of_lt ((bound (n + 1) v).trans_lt hk)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Encodes
end

/-!
# Exact summaries of a posted network

The counter and the pattern of a single occurrence determine its
scaled load and its unit counts by outgoing contact. The initial
base depth is read from the sum of these short load words.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template

open Coloring Packing Finset
open scoped Classical

variable {F : Type} (A : Template F)

abbrev CounterBits := A.scheme.e + 1
abbrev CountBits := A.CounterBits + A.scheme.h
abbrev MixSource := Format.pair (.addr A.scheme.ℓ) (.addr A.count)
abbrev Summand (d : ℕ) := Format.pair (.addr d) (Mixing.Num A.scheme.d A.CounterBits)
abbrev Statistics (k : ℕ) := Format.pair (.addr k) (Mixing.Num A.scheme.d A.CountBits)

def source (r : A.format.obj) (v : B A.scheme.m) (i : B A.scheme.h) : A.MixSource.obj :=
  ((r.1 v).2 i, A.counter r v i)

def summand (Z d : ℕ) (t : A.MixSource.obj) : (A.Summand d).obj :=
  (Fin.ofNat _ ⌊A.load t.2 * Z⌋₊, fun j => ⟨((A.scheme.decode t.1).uses j).card, by
    refine (card_le_univ _).trans_lt ?_
    rw [Fintype.card_fin, CounterBits, pow_succ]
    have : 0 < (2 : ℕ) ^ A.scheme.e := by positivity
    omega⟩)

def request (a Z k : ℕ) (W : ℝ) {d : ℕ} (t : B d) : B k :=
  Fin.ofNat _ (requested a (t.val / ((Z : ℝ) * W)))

def summary (a Z k d : ℕ) (W : ℝ) (x : B A.scheme.h → A.MixSource.obj) : (A.Statistics k).obj :=
  (request a Z k W (total A.scheme.h d (fun i => (A.summand Z d (x i)).1)),
   Mixing.collect fun i => (A.summand Z d (x i)).2)

def unitCount (r : A.format.obj) (v : B A.scheme.m) (j : B A.scheme.d) : B A.CountBits :=
  (A.summary 0 0 0 0 0 (A.source r v)).2 j

def startDepth (a Z k d : ℕ) (W : ℝ) (r : A.format.obj) (v : B A.scheme.m) :=
  (A.summary a Z k d W (A.source r v)).1

def baseDepth (a t Δ D Z k d : ℕ) (W : ℝ) (r : A.format.obj) :=
  Mixing.wave Δ D (A.nav r) (A.flags r) (A.startDepth a Z k d W r) (A.scheme.h - t - a)

namespace Encodes
variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u k d Z : ℕ}
  {A : Template F} {G : HostNet F L A.scheme.h u} {r : A.format.obj} (p : A.Encodes r G)

theorem unit_count (v : G.V) (j : B A.scheme.d) :
    (A.unitCount r (p.post.host v) j).val = ∑ b, (p.usedCol v b j).card := by
  change (∑ b, ((A.scheme.decode ((r.1 (p.post.host v)).2 b)).uses j).card) = _
  rw [← (cellIndex _).sum_comp]
  rfl

theorem amount_total (hu : 0 < u) (c : CoreContact G.C) (w : ℝ) :
    (∑ z, (coreDemands G.ix G.edge).amounts w c z) =
      (A.unitCount r (p.post.host c.val.1) (p.contactCol c)).val * w := by
  rw [p.unit_count, Nat.cast_sum, sum_mul]
  exact sum_congr rfl (fun z _ => p.contact_load hu c z w)

theorem requested_eq (a : ℕ) (hk : A.scheme.h < 2 ^ k) (hZ : 0 < Z) (W : ℝ) (hW : 0 < W)
    (bound : ∀ v z, ∃ n : B d, G.load v z * Z = n.val)
    (req : ∀ v, requested a (∑ z, G.load v z / W) ≤ A.scheme.h) (v : G.V) :
    (A.startDepth a Z k d W r (p.post.host v)).val = requested a (∑ z, G.load v z / W) := by
  let s b := (A.summand Z d (A.source r (p.post.host v) b)).1
  have eq z : ((s (cellIndex _ z)).val : ℝ) = G.load v z * Z := by
    obtain ⟨n, hn⟩ := bound v z
    change ((⌊A.load (A.counter r _ (cellIndex _ z)) * Z⌋₊ % 2 ^ d : ℕ) : ℝ) = _
    rw [← p.block, p.load, hn, Nat.floor_natCast, Nat.mod_eq_of_lt n.isLt]
  have he : (total _ d s).val / ((Z : ℝ) * W) = ∑ z, G.load v z / W := by
    change (↑(∑ i, (s i).val) : ℝ) / _ = _
    rw [Nat.cast_sum, ← (cellIndex _).sum_comp, sum_div]
    apply sum_congr rfl
    intro z _
    rw [eq]
    field_simp
  change requested a ((total _ d s).val / ((Z : ℝ) * W)) % 2 ^ k = _
  rw [he, Nat.mod_eq_of_lt ((req _).trans_lt hk)]

theorem depths_eq {a t Δ D : ℕ} (hΔ : 0 < Δ) (hle : Δ ≤ D)
    (late : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
    (hk : A.scheme.h < 2 ^ k) (gap : a + t ≤ A.scheme.h) (hZ : 0 < Z) (W : ℝ) (hW : 0 < W)
    (bound : ∀ v z, ∃ n : B d, G.load v z * Z = n.val)
    (caps : ∀ v z, G.load v z / W ≤ 1 / (2 : ℝ) ^ t)
    (hc : ∀ v, (G.C v).card ≤ Δ) (hd : ∀ v, (G.N v).card ≤ D) :
    p.depth (A.baseDepth a t Δ D Z k d W r) =
      Mixing.depths G.N (resetDelay G.C Δ D) a t (fun v z => G.load v z / W) := by
  let l := fun v z => G.load v z / W
  have hb := (Mixing.depths_spec (delay := resetDelay G.C Δ D)
    (edge_weight_sum G.N G.C Δ D 4 hΔ (hΔ.trans_le hle) G.ns G.cs hd hc (by decide))
    gap l (fun v z => ⟨div_nonneg (G.load_nonneg v z) hW.le, caps v z⟩)).1
  have up v : requested a (∑ z, l v z) ≤ A.scheme.h :=
    ((requested_le _ _ _).mpr ⟨(hb v).1, (hb v).2.2⟩).trans ((hb v).2.1.trans (Nat.sub_le _ _))
  funext v
  exact p.wave_eq hle late hk _ _ (fun v => ⟨le_max_left _ _, up v⟩)
    (p.requested_eq a hk hZ W hW bound up) _ _

end Encodes
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! # Selecting a valid reset schedule from a template -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template

open Packing Coloring Finset
open scoped Classical

variable {F : Type} (A : Template F)

def mixerChoice (a t Δ D u g Z k d : ℕ) (hk : A.scheme.h < 2 ^ k) (W : ℝ) (r : A.format.obj) :=
  Mixing.choose hk (Mixing.rows g (A.getLoad u Z d) (A.profile r (A.baseDepth a t Δ D Z k d W r)))

namespace Encodes

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ}
  {A : Template F} {G : HostNet F L A.scheme.h u} {r : A.format.obj} (p : A.Encodes r G)

/-- Number-format and graph bounds required by the reset controller. -/
structure Fits (a t Δ D g Z k d : ℕ) (W ε : ℝ) : Prop where
  corePos : 0 < Δ
  full : Δ ≤ D
  late : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D)
  gap : a + t ≤ A.scheme.h
  depth : A.scheme.h < 2 ^ k
  integer : ∀ v z, ∃ n : B d, G.load v z * Z = n.val
  denominator : 0 < Z
  width : 0 < u
  margin : 0 < g
  widthLimit : 4 * g ^ 2 < 2 ^ d
  weightLimit : 6 * 2 ^ A.scheme.h < 2 ^ d
  capacity : 0 < W
  bound : ∀ v z, G.load v z / W ≤ 1 / (2 : ℝ) ^ t
  cdeg : ∀ v, (G.C v).card ≤ Δ
  ndeg : ∀ v, (G.N v).card ≤ D
  small : 144 * resetWeight t / (2 : ℝ) ^ t + 4 * (g : ℝ) ^ 2 / (2 : ℝ) ^ t ≤ ε

variable {a t Δ D g Z k d : ℕ} {W ε : ℝ}
  (ok : Fits (G := G) a t Δ D g Z k d W ε)

def resetSchedule : Schedule (coreDemands G.ix G.edge) G.N (resetDelay G.C Δ D) a t
    (fun v z => G.load v z / W) ((u : ℝ) / W) g ε := by
  let b := A.baseDepth a t Δ D Z k d W r
  let l := fun v z => G.load v z / W
  let delay := resetDelay G.C Δ D
  have budget := edge_weight_sum G.N G.C Δ D 4 ok.corePos (ok.corePos.trans_le ok.full)
    G.ns G.cs ok.ndeg ok.cdeg (by decide)
  have hl v z : 0 ≤ l v z ∧ l v z ≤ 1 / (2 : ℝ) ^ t :=
    ⟨div_nonneg (G.load_nonneg v z) ok.capacity.le, ok.bound v z⟩
  have hb := (Mixing.depths_spec (delay := delay) budget ok.gap l hl).1
  have eq := p.depths_eq ok.corePos ok.full ok.late ok.depth ok.gap ok.denominator W ok.capacity
    ok.integer ok.bound ok.cdeg ok.ndeg
  have depth v : p.depth b v ≤ A.scheme.h :=
    (congrFun eq v).trans_le ((hb v).2.1.trans (Nat.sub_le _ _))
  have enc := p.profiled ok.width b ok.depth depth g ok.widthLimit ok.weightLimit
    ok.denominator ok.integer W ok.capacity
  rw [show p.depth b = _ from eq] at enc
  refine Mixing.schedule _ G.N delay a t l _ _ ε ok.depth _ enc budget ok.gap hl
    ?_ (div_pos (Nat.cast_pos.mpr ok.width) ok.capacity) (Nat.cast_pos.mpr ok.margin) ok.small
  intro v z
  unfold Demands.incident
  rw [push_div, ← degree_push]
  exact div_le_div_of_nonneg_right
    ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load v z)) ok.capacity.le

theorem reset_mixer : (p.resetSchedule ok).π = menu _ (A.mixerChoice a t Δ D u g Z k d ok.depth W r) :=
  rfl

theorem reset_depth (v : G.V) :
    (p.resetSchedule ok).base v = (A.baseDepth a t Δ D Z k d W r (p.post.host v)).val :=
  congrFun (p.depths_eq ok.corePos ok.full ok.late ok.depth ok.gap ok.denominator W ok.capacity
    ok.integer ok.bound ok.cdeg ok.ndeg).symm v

theorem reset_capacity (c : CoreContact G.C) :
    (p.resetSchedule ok).capacity c =
      (A.unitCount r (p.post.host c.val.1) (p.contactCol c)).val * (u / W) /
        (2 : ℝ) ^ (contactDepth (p.resetSchedule ok).base unitEnds c) + 1 / g := by
  unfold Schedule.capacity mean
  rw [p.amount_total ok.width]
  rfl

end Encodes
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.DictionaryHeaders -/

/-! # Contracting two copies of a channel test with a station weight -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Kernel
open Coloring
open scoped Classical

variable {F : Type} [Field F] {u m n k : ℕ} {L : Set (Table F)} {A B C X Z : Format}

/-- Move the output record of a kernel to its input. -/
private theorem close {f : A.obj → B.obj → F} (h : Kernel F u L A B f m) (hu : 3 ≤ u) :
    Kernel F u L (A.pair B) (.wire .unit) (fun p _ => f p.1 p.2) (m + 4 * B.width) := by
  let a := word A.width
  let b := word B.width
  obtain ⟨s, hs, hf⟩ := h a b (names A) (names B)
  obtain ⟨t, ht, hg⟩ := (Tagged.cap (F := F) b).includeWide (L := L) hu
  have hw := (((hf.par hg).pre (Rewire.assoc a b b)).post (Rewire.swap .unit b)).trace
  refine of_layout (a := .pair a b) (b := .unit) ((names A).sumCongr (names B)) (.refl _)
    ⟨s + t, Nat.add_le_add hs (by simpa [b] using ht), ?_⟩
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hw
  exact hw

/-- Contract one latent tape with two constraints and a dictionary.
The exterior tape remains available as an independent argument. -/
theorem contract [Fintype Z.obj]
    {f : (A.pair Z).obj → Z.obj → F}
    {g : (B.pair Z).obj → X.obj → F} {c : C.obj → Z.obj → F}
    (hu : 3 ≤ u) (hf : Kernel F u L (A.pair Z) Z f m)
    (hg : Kernel F u L (B.pair Z) X g n) (hc : Kernel F u L C Z c k) :
    Kernel F u L (((A.pair B).pair C).pair X) (.wire .unit)
      (fun p _ => ∑ z, f (p.1.1.1, z) z * g (p.1.1.2, z) p.2 * c p.1.2 z)
      (m + n + k + 64 * (A.width + B.width + C.width + X.width + Z.width)) := by
  let Y := ((A.pair B).pair C).pair X
  let P := Y.pair Z
  let Q := (((A.pair Z).pair (B.pair Z)).pair C).pair ((Z.pair X).pair Z)
  let gather (p : P.obj) : Q.obj := ((((p.1.1.1.1, p.2), (p.1.1.1.2, p.2)), p.1.1.2), ((p.2, p.1.2), p.2))
  have hp : Circuit F P Q gather (P.width + 2 * Q.width) := by
    let atBit : Q.pins → P.pins
      | .inl (.inl (.inl (.inl i))) => .inl (.inl (.inl (.inl i)))
      | .inl (.inl (.inl (.inr i))) => .inr i
      | .inl (.inl (.inr (.inl i))) => .inl (.inl (.inl (.inr i)))
      | .inl (.inl (.inr (.inr i))) => .inr i
      | .inl (.inr i) => .inl (.inl (.inr i))
      | .inr (.inl (.inl i)) => .inr i
      | .inr (.inl (.inr i)) => .inl (.inr i)
      | .inr (.inr i) => .inr i
    exact Circuit.project atBit (by rintro _ ((((i|i)|(i|i))|i)|((i|i)|i)) <;> rfl)
  have joined := ((hf.par hg).par hc).close hu
  have result := (Map.circuit hu hp).then_kernel joined
  refine (sum_hidden (C := Z) hu result).mono ?_
  simp only [P, Q, Y, Format.width_pair]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Kernel
end

/-!
# A bank for the arguments of the live stations

The block order is unchanged. A station with no bits uses no
positions in the bank. Each live station uses a fixed-width record
of padded spans.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal

open Coloring
open scoped Classical
variable {F : Type} (S : Scheme F) (r : S.format.obj)

def Active (v : S.Vtx) := Nonempty (S.LocalPin r v)

abbrev Live := {v // Active S r v}

def position (v : Live S r) := v.val.1

abbrev localLive (i : B S.m) := {v : Live S r // position S r v = i}

def count (i : B S.m) := Fintype.card (localLive S r i)

def localIndex {i : B S.m} (v : localLive S r i) := (Match.rowIndex S.h S.k).symm v.val.val.2

private theorem local_inj {i : B S.m} : Function.Injective (localIndex S r (i := i)) := by
  intro a b h
  exact Subtype.ext (Subtype.ext (Prod.ext (a.2.trans b.2.symm)
    ((Match.rowIndex _ _).symm.injective h)))

def ordinal (i : B S.m) : localLive S r i ≃ Fin (count S r i) :=
  letI : LinearOrder (localLive S r i) := LinearOrder.lift' _ (local_inj S r)
  (Fintype.orderIsoFinOfCardEq _ rfl).toEquiv.symm

def serial : Live S r ≃ Σ i, Fin (count S r i) :=
  (Equiv.sigmaFiberEquiv (position S r)).symm.trans (Equiv.sigmaCongrRight (ordinal S r))

def height (t : ℕ) := S.h + S.k + (S.e + t)

structure Fits (V t : ℕ) : Prop where
  width : ∀ p, S.width r p ≤ 2 ^ t
  total : 2 ^ S.m + Fintype.card (Live S r) * 2 ^ (S.e + t) ≤ V

variable {V t : ℕ} (h : Fits S r V t)

def bank : Payload S.m V (height S t) where
  length i := count S r i * 2 ^ (S.e + t)
  total := by
    have hc : Fintype.card (Live S r) = ∑ i, count S r i := by
      rw [Fintype.card_congr (serial S r), Fintype.card_sigma]
      simp
    refine le_trans ?_ h.total
    rw [hc, Finset.sum_mul]
    have := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      show max 1 (count S r i * 2 ^ (S.e + t)) ≤ 1 + count S r i * 2 ^ (S.e + t) by omega
    simpa [Finset.sum_add_distrib] using this
  longest i := by
    have he := Fintype.card_le_of_injective _ (local_inj S r (i := i))
    rw [Fintype.card_fin] at he
    unfold height
    rw [pow_add 2 (S.h + S.k) (S.e + t)]
    exact Nat.mul_le_mul_right _ he

abbrev Row (S : Scheme F) (t : ℕ) := B S.e × B t
abbrev Data (t : ℕ) := Live S r × Row S t

def index : Data S r t ≃ (bank S r h).Bit :=
  ((serial S r).prodCongr (Match.rowIndex S.e t).symm).trans
    ((Equiv.sigmaProdDistrib _ _).trans (Equiv.sigmaCongrRight fun _ => finProdFinEquiv))

def pin : S.Pin r ↪ Data S r t where
  toFun i := (⟨i.1.1, ⟨i.1.2, i.2⟩⟩, i.1.2, i.2.castLE (h.width i.1))
  inj' x y he := by
    have ha : x.1.1 = y.1.1 := congrArg (fun i => i.1.val) he
    have hb : x.1.2 = y.1.2 := congrArg (fun i => i.2.1) he
    have hc : x.2.val = y.2.val := congrArg (fun i => i.2.2.val) he
    have hd : x.1 = y.1 := Prod.ext ha hb
    exact Sigma.ext hd ((Fin.heq_ext_iff (congrArg _ hd)).mpr hc)

def place : S.Pin r ↪ (bank S r h).Bit := (pin S r h).trans (index S r h).toEmbedding

def slot : Data S r t ↪ Fmt.Port S.m V (height S t) :=
  (index S r h).toEmbedding.trans (bank S r h).wire

def wire : S.Pin r ↪ Fmt.Port S.m V (height S t) := (pin S r h).trans (slot S r h)

def store (z : S.Pin r → Bool) : (Fmt.payload S.m V (height S t)).obj :=
  (bank S r h).store (Function.extend (place S r h) z (fun _ => false))

@[simp] theorem read_store (z : S.Pin r → Bool) (i : S.Pin r) :
    store S r h z (wire S r h i) = z i := by
  change (bank S r h).store _ ((bank S r h).wire (place S r h i)) = _
  rw [Payload.read_store, (place S r h).injective.extend_apply]

theorem store_injective : Function.Injective (store S r h) := by
  intro x y he
  funext i
  simpa using congrFun he (wire S r h i)

theorem pin_range (i : Data S r t) : i ∈ Set.range (pin S r h) ↔ i.2.2.val < S.width r (i.1.val, i.2.1) := by
  constructor
  · rintro ⟨p, rfl⟩
    exact p.2.isLt
  · intro hp
    exact ⟨⟨(i.1.val, i.2.1), i.2.2.val, hp⟩, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

/-! # Reserved payload space for each lane at an active station -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring Finset
open scoped Classical

variable {F : Type} (S : Scheme F) (r : S.format.obj) (t : ℕ)

def chunk (s : S.Span) : ℕ := if Active S r s.1 then 2 ^ t else 0

def chunkStart (s : S.Span) :=
  ∑ j with j < S.spanIndex s, chunk S r t (S.hostSpan (s.1.1, j))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

/-!
# Addresses in the padded terminal bank

Compaction removes inactive stations in order. Every lane of a
surviving station has one chunk, even if the lane itself is empty.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring Finset
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {v : B S.m}

private abbrev Lane (S : Scheme F) (r : S.format.obj) (v : B S.m) := localLive S r v × B S.e

private def original (p : Lane S r v) := S.spanIndex (p.1.val.val, p.2)

private theorem restore (p : Lane S r v) : S.hostSpan (v, original p) = (p.1.val.val, p.2) :=
  (congrArg (fun j => S.hostSpan (j, original p)) p.1.property.symm).trans
    (S.hostSpan_spanIndex (p.1.val.val, p.2))

private def ordinalLane (S : Scheme F) (r : S.format.obj) (v : B S.m) :
    Lane S r v ≃ Fin (count S r v * 2 ^ S.e) :=
  ((ordinal S r v).prodCongr (Equiv.refl _)).trans finProdFinEquiv

private theorem sum_lanes (f : B S.spanRows → ℕ) :
    (∑ j, if Active S r (S.hostSpan (v, j)).1 then f j else 0) =
      ∑ p : Lane S r v, f (original p) := by
  rw [←sum_filter]
  symm
  refine sum_bij (fun p _ => original p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p _
    rw [mem_filter, restore]
    exact ⟨mem_univ _, p.1.val.property⟩
  · intro p _ q _ he
    have h := (restore p).symm.trans ((congrArg (fun j => S.hostSpan (v, j)) he).trans (restore q))
    exact Prod.ext (Subtype.ext (Subtype.ext (Prod.mk.inj h).1)) (Prod.mk.inj h).2
  · intro j hj
    let x := S.hostSpan (v, j)
    exact ⟨(⟨⟨x.1, (mem_filter.mp hj).2⟩, rfl⟩, x.2), mem_univ _, S.spanIndex_hostSpan v j⟩

private theorem pair_lt {n m : ℕ} (i j : Fin n) (p q : Fin m) :
    p.val + m * i.val < q.val + m * j.val ↔ i < j ∨ i = j ∧ p < q := by
  rcases lt_trichotomy i j with h|rfl|h
  · have := Nat.mul_le_mul_left m (show i.val + 1 ≤ j.val from h)
    rw [mul_add, mul_one] at this
    omega
  · simp
  · have := Nat.mul_le_mul_left m (show j.val + 1 ≤ i.val from h)
    rw [mul_add, mul_one] at this
    omega

private theorem lift_lt {I : Type} [Fintype I] {n : ℕ} (f : I → B n)
    (hf : Function.Injective f) (i j : I) :
    letI := LinearOrder.lift' f hf
    let o := (Fintype.orderIsoFinOfCardEq I rfl).symm
    o i < o j ↔ f i < f j := by
  let : LinearOrder I := LinearOrder.lift' f hf
  exact (Fintype.orderIsoFinOfCardEq I rfl).symm.lt_iff_lt

private theorem original_lt (p q : Lane S r v) :
    original p < original q ↔ ordinalLane S r v p < ordinalLane S r v q := by
  have hf : Function.Injective (localIndex S r (i := v)) := by
    intro x y h
    exact Subtype.ext (Subtype.ext (Prod.ext (x.property.trans y.property.symm)
      ((Match.rowIndex _ _).symm.injective h)))
  have h : ordinal S r v p.1 < ordinal S r v q.1 ↔ localIndex S r p.1 < localIndex S r q.1 :=
    lift_lt _ hf p.1 q.1
  change (p.2.val + 2 ^ S.e * (localIndex S r p.1).val < q.2.val + 2 ^ S.e * (localIndex S r q.1).val) ↔
    (p.2.val + 2 ^ S.e * (ordinal S r v p.1).val < q.2.val + 2 ^ S.e * (ordinal S r v q.1).val)
  simp only [pair_lt, h, hf.eq_iff, (ordinal S r v).injective.eq_iff]

variable {V t : ℕ} (h : Fits S r V t)

theorem chunks_sum (i : B S.m) :
    (∑ j, chunk S r t (S.hostSpan (i, j))) = (bank S r h).length i := by
  unfold chunk
  rw [sum_lanes]
  simp [bank, Lane, count, pow_add, mul_assoc]

private theorem chunk_start (p : Lane S r v) :
    chunkStart S r t (p.1.val.val, p.2) = (ordinalLane S r v p).val * 2 ^ t := by
  have he : p.1.val.val.1 = v := p.1.property
  simp only [chunkStart, he, sum_filter, chunk]
  have swap (i : B S.spanRows) :
      (if i < S.spanIndex (p.1.val.val, p.2) then if Active S r (S.hostSpan (v, i)).1 then 2 ^ t else 0 else 0) =
        if Active S r (S.hostSpan (v, i)).1 then if i < original p then 2 ^ t else 0 else 0 := by
    unfold original
    split_ifs <;> rfl
  simp_rw [swap]
  rw [sum_lanes]
  simp_rw [original_lt]
  rw [Equiv.sum_comp (ordinalLane S r v) (fun i => if i < ordinalLane S r v p then 2 ^ t else 0), ←sum_filter]
  rw [show (univ.filter fun i => i < ordinalLane S r v p) = Iio (ordinalLane S r v p) by ext; simp]
  simp

theorem index_val (i : Data S r t) :
    (index S r h i).2.val = chunkStart S r t (i.1.val, i.2.1) + i.2.2.val := by
  let v := position S r i.1
  let p : Lane S r v := (⟨i.1, rfl⟩, i.2.1)
  change (index S r h i).2.val = chunkStart S r t (p.1.val.val, p.2) + i.2.2.val
  rw [chunk_start]
  change i.2.2.val + 2 ^ t * i.2.1.val + 2 ^ (S.e + t) * (ordinal S r v p.1).val =
    (i.2.1.val + 2 ^ S.e * (ordinal S r v p.1).val) * 2 ^ t + i.2.2.val
  rw [pow_add]
  ring

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

/-! # Summing over a padded bank of station arguments -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal

open Coloring
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {V t : ℕ}
  (h : Fits S r V t)

abbrev Tape (S : Scheme F) (V t : ℕ) := (Fmt.payload S.m V (height S t)).obj

def outerZero (z : Tape S V t) := ∀ i ∉ Set.range (bank S r h).wire, z i = false

def innerZero (z : Tape S V t) :=
  ∀ i : Data S r t, S.width r (i.1.val, i.2.1) ≤ i.2.2.val → z (slot S r h i) = false

theorem padded (z : S.Pin r → Bool) :
    outerZero h (store S r h z) ∧ innerZero h (store S r h z) := by
  refine ⟨(bank S r h).padding _, fun i hi => ?_⟩
  have he : index S r h i ∉ Set.range (place S r h) := by
    rintro ⟨p, he⟩
    exact hi.not_gt ((pin_range S r h i).mp ⟨p, (index S r h).injective he⟩)
  change (bank S r h).store _ ((bank S r h).wire _) = false
  rw [Payload.read_store]
  exact Function.extend_apply' _ _ _ he

theorem unpack (z : Tape S V t) (ho : outerZero h z) (hi : innerZero h z) :
    z = store S r h (z ∘ wire S r h) := by
  apply Payload.store_unique _ _ _ _ ho
  intro j
  by_cases he : j ∈ Set.range (place S r h)
  · obtain ⟨p, rfl⟩ := he
    rw [(place S r h).injective.extend_apply]
    rfl
  · rw [Function.extend_apply' _ _ _ he]
    obtain ⟨i, rfl⟩ := (index S r h).surjective j
    apply hi
    apply le_of_not_gt
    intro hb
    obtain ⟨p, rfl⟩ := (pin_range S r h i).mpr hb
    exact he ⟨p, rfl⟩

variable [Field F]

/-- Empty stations outside the bank are neutral. -/
def Neutral (S : Scheme F) (r : S.format.obj) :=
  ∀ v, ¬Active S r v → ∀ z, S.table r v z = 1

def localValue (z : Tape S V t) : F :=
  if innerZero h z then ∏ v : Live S r, S.table r v.val (z ∘ wire S r h ∘ S.port r v.val) else 0

theorem localValue_store (hn : Neutral S r) (z : S.Pin r → Bool) :
    localValue h (store S r h z) = ∏ v, S.table r v (z ∘ S.port r v) := by
  rw [localValue, if_pos (padded h z).2]
  have he (v : Live S r) : store S r h z ∘ wire S r h ∘ S.port r v.val = z ∘ S.port r v.val :=
    funext (fun i => read_store _ _ _ _ _)
  simp_rw [he]
  rw [← Finset.prod_subtype (Finset.univ.filter (Active S r)) Finset.mem_filter_univ
    (fun v => S.table r v (z ∘ S.port r v))]
  exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi =>
    hn i (fun ha => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha⟩)) _

/-- Equality checks need only be characterized on canonical encodings.
On rejected outer padding they must vanish. -/
theorem contract (hn : Neutral S r) (x : S.exposed r → Bool)
    (check : Tape S V t → F) (hmask : ∀ z, check z ≠ 0 → outerZero h z)
    (he : ∀ z, check (store S r h z) = if S.Agrees r x z then 1 else 0) :
    ∑ z, check z * localValue h z = S.eval r x := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (store S r h)))]
  · rw [Finset.sum_image (store_injective S r h).injOn]
    unfold Scheme.eval
    simp only [he, localValue_store h hn, ite_mul, one_mul, zero_mul]
  · intro z _ hout
    by_cases h₀ : check z = 0
    · simp only [h₀, zero_mul]
    by_cases hi : innerZero h z
    · exact (hout (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, (unpack h z (hmask z h₀) hi).symm⟩)).elim
    · simp only [localValue, hi, ite_false, mul_zero]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

/-! # A shared station table on complete records of the physical bank -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Dictionary

open Coloring Transcript
open scoped Classical
variable {F : Type} (S : Scheme F) (V t : ℕ)

abbrev Seat := Σ s : Slot (2 ^ S.m) V (height S t), Fin (capacity s / 2 ^ (S.e + t))
abbrev header := Format.pair .bit (.pair (.addr S.ℓ) (.addr S.k))
abbrev headers := Fmt.pi (fun _ : Seat S V t => header S)

def port (a : Seat S V t) (i : Row S t) : Fmt.Port S.m V (height S t) :=
  ⟨a.1, (finProdFinEquiv (a.2, (Match.rowIndex S.e t).symm i)).castLE (Nat.div_mul_le_self _ _)⟩

theorem footprint : Fintype.card (Seat S V t) * 2 ^ (S.e + t) ≤
    (Fmt.payload S.m V (height S t)).width := by
  simp only [Seat, Format.width, Fmt.payload, Fmt.Port, Fintype.card_sigma, Fintype.card_fin, Finset.sum_mul]
  exact Finset.sum_le_sum fun _ _ => Nat.div_mul_le_self _ _

def pad : (header S).obj := (false, 0, 0)

def name (r : S.format.obj) (v : Live S r) : (header S).obj :=
  (true, (r v.val.1).2 v.val.2.1, v.val.2.2)

variable {S V t} {r : S.format.obj} (h : Fits S r V t)

def seat : Live S r ↪ Seat S V t :=
  (serial S r).toEmbedding.trans (Function.Embedding.sigmaMap
    ⟨(bank S r h).seat.write, (bank S r h).seat.injective⟩
    (fun i => Fin.castLEEmb ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
      ((bank S r h).fits i))))

theorem seat_port (v : Live S r) (i : Row S t) :
    port S V t (seat h v) i = slot S r h (v, i) := rfl

def encode : (headers S V t).obj :=
  Function.extend (seat h) (name S r) (fun _ => pad S)

@[simp] theorem encode_seat (v : Live S r) : encode h (seat h v) = name S r v :=
  (seat h).injective.extend_apply _ _ _

theorem encode_pad (a : Seat S V t) (ha : a ∉ Set.range (seat h)) :
    encode h a = pad S := Function.extend_apply' _ _ _ ha

variable [Field F] (S V t)

def entry (q : (header S).obj) (x : Row S t → Bool) : F :=
  let p := S.decode q.2.1
  let j := q.2.2
  if q.1 then
    if ∀ i : Row S t, p.width j i.1 ≤ i.2.val → x i = false then
      p.value j (fun s i => x (s, Fin.ofNat _ i.val))
    else 0
  else 1

def weight (q : (headers S V t).obj) (z : Tape S V t) : F :=
  ∏ a, entry S t (q a) (z ∘ port S V t a)

variable {S V t}

private theorem entry_seat (z : Tape S V t) (v : Live S r) :
    entry S t (name S r v) (z ∘ port S V t (seat h v)) =
      if ∀ i : Row S t, S.width r (v.val, i.1) ≤ i.2.val → z (slot S r h (v, i)) = false then
        S.table r v.val (z ∘ wire S r h ∘ S.port r v.val) else 0 := by
  unfold entry name
  simp only [ite_true, Function.comp_apply, seat_port]
  congr 1
  apply congrArg ((S.pattern r v.val).value v.val.2.2)
  funext s i
  have he : Fin.ofNat (2 ^ t) i.val = i.castLE (h.width (v.val, s)) :=
    Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt (h.width (v.val, s))))
  rw [he]
  rfl

theorem weight_encode (z : Tape S V t) : weight S V t (encode h) z = localValue h z := by
  unfold weight
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image (seat h)))]
  · rw [Finset.prod_image (seat h).injective.injOn]
    simp_rw [encode_seat, entry_seat]
    unfold localValue
    by_cases hi : innerZero h z
    · rw [if_pos hi]
      exact Finset.prod_congr rfl fun v _ => if_pos (fun i => hi (v, i))
    · rw [if_neg hi]
      obtain ⟨⟨v, i⟩, hv⟩ := not_forall.mp hi
      exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg (fun hh => hv (hh i)))
  · intro a _ ha
    have he : a ∉ Set.range (seat h) := by simpa using ha
    rw [encode_pad h a he]
    rfl

variable (S V t)

abbrev record := Format.pair (header S) ⟨Row S t → Bool, Row S t, Equiv.refl _⟩
def arity := (header S).width + 2 ^ (S.e + t)
def price := 40 * ((headers S V t).width + (Fmt.payload S.m V (height S t)).width)

omit [Field F] in
theorem width_record : (record S t).width = arity S t := by
  rw [Format.width_pair]
  simp [arity, Format.width, Row, pow_add]

private def look (z : (record S t).pins → Bool) : F :=
  let x := (record S t).code.symm z
  entry S t x.1 x.2

def label : Table F :=
  let A := record S t
  ⟨word A.width, .unit, fun x _ => look S t (bits (word A.width) x ∘ names A)⟩

variable {S V t} {u : ℕ} {L : Set (Table F)}

private theorem one (ha : arity S t ≤ u) (hl : label S t ∈ L) :
    WideWeight F u L (look S t) (1 + arity S t) := by
  let A := record S t
  let a := word A.width
  let f := fun (x : Val a) (_ : Val .unit) => look S t (bits a x ∘ names A)
  have he : wd a = arity S t := (wd_word _).trans (width_record S t)
  have hw : Wide F u L a .unit f (1 + wd a) :=
    Wide.table _ _ _ (he.le.trans ha) (.inr hl)
  intro b j
  refine ⟨1 + wd a, by rw [he], ?_⟩
  simpa [f, Function.comp_def] using hw.pre (rewire_reindex ((names A).symm.trans j))

theorem realize (hu : 3 ≤ u) (ha : arity S t ≤ u) (hl : label S t ∈ L) :
    Kernel F u L (headers S V t) (Fmt.payload S.m V (height S t))
      (weight S V t) (price S V t) := by
  let A := headers S V t
  let D := Fmt.payload S.m V (height S t)
  let k := fun _ : Seat S V t => look S t
  let read (i : Seat S V t) : (record S t).pins → (A.pins ⊕ D.pins) ⊕ Empty
    | .inl p => .inl (.inl ⟨i, p⟩)
    | .inr p => .inl (.inr (port S V t i p))
  have hw := Kernel.factors (A := A) (B := D) k read (fun _ => 1 + arity S t) hu
    (fun _ => one ha hl)
  have he (q : A.obj) (z : D.obj) :
      weightedSum k read (Sum.elim (A.code q) (D.code z)) = weight S V t q z := by
    unfold weightedSum weight
    rw [Fintype.sum_unique]
    apply Finset.prod_congr rfl
    intro i _
    change entry S t ((header S).code.symm ((header S).code (q i))) _ = _
    rw [Equiv.symm_apply_apply]
    rfl
  simp only [he] at hw
  apply hw.mono
  have hb := footprint S V t
  have hc := (Nat.le_mul_of_pos_right (Fintype.card (Seat S V t)) (Nat.two_pow_pos (S.e + t))).trans hb
  simp only [price, A, D, arity, headers, Fmt.width_pi, Finset.sum_const, Finset.card_univ,
    Nat.nsmul_eq_mul, Fintype.card_empty, mul_add, mul_one]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Dictionary
end

/-! # Stable compaction of station headers on one host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Header

open Coloring Dictionary
open scoped Classical
variable {F : Type} (S : Scheme F) (r : S.format.obj)

abbrev n := S.h + S.k
abbrev key := Format.pair (.addr S.ℓ) (.addr S.k)
abbrev line := Format.vec (n S) (header S)
abbrev wordSize (t : ℕ) := S.e + t + 1 + n S

def labels (i : B S.m) (j : B (n S)) : (key S).obj :=
  ((r i).2 (Match.rowIndex S.h S.k j).1, (Match.rowIndex S.h S.k j).2)

def select (x : (key S).obj) : (header S).obj :=
  if Nonempty (Σ s, Fin ((S.decode x.1).width x.2 s)) then (true, x) else pad S

def row (i : B S.m) : (line S).obj := select S ∘ labels S r i

def flag (b : Bool) : B 1 := if b then 0 else 1

def keys (x : (line S).obj) := fun j => flag (x j).1

def pack (x : (line S).obj) := x ∘ Coloring.order (keys S x)

def amount (t : ℕ) (b : Bool) : B (S.e + t + 1) :=
  if b then ⟨2 ^ (S.e + t), Nat.pow_lt_pow_right (by decide) (by omega)⟩ else 0

def length (t : ℕ) (x : (line S).obj) := total (n S) (S.e + t + 1) (fun j => amount S t (x j).1)

variable {S r} {i : B S.m}

private theorem local_inj : Function.Injective (localIndex S r (i := i)) := by
  intro a b h
  exact Subtype.ext (Subtype.ext (Prod.ext (a.2.trans b.2.symm)
    ((Match.rowIndex _ _).symm.injective h)))

private theorem row_live (v : localLive S r i) :
    row S r i (localIndex S r v) = name S r v.val := by
  rcases v with ⟨⟨⟨a, b⟩, hv⟩, rfl⟩
  simp only [row, Function.comp_apply, labels, localIndex, Equiv.apply_symm_apply]
  exact if_pos hv

private theorem row_other (j : B (n S)) (hj : j ∉ Set.range (localIndex S r (i:=i))) :
    row S r i j = pad S := by
  apply if_neg
  intro hv
  exact hj ⟨⟨⟨(i, Match.rowIndex S.h S.k j), hv⟩, rfl⟩, (Match.rowIndex _ _).symm_apply_apply j⟩

private theorem marked (j : B (n S)) :
    keys S (row S r i) j = 0 ↔ j ∈ Set.range (localIndex S r (i:=i)) := by
  by_cases hj : j ∈ Set.range (localIndex S r (i:=i))
  · obtain ⟨v, rfl⟩ := hj
    simp [keys, row_live, name, flag]
  · simp [keys, row_other j hj, pad, flag, hj]

theorem length_row (t : ℕ) (i : B S.m) :
    (length S t (row S r i)).val = count S r i * 2 ^ (S.e + t) := by
  change ∑ j, (amount S t (row S r i j).1).val = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (localIndex S r (i:=i))))]
  · rw [Finset.sum_image local_inj.injOn]
    simp [row_live, name, amount, count]
  · intro j _ hj
    have ho : j ∉ Set.range (localIndex S r (i:=i)) := by simpa using hj
    rw [row_other j ho]
    rfl

private theorem rank_index {I : Type} [Fintype I] {m : ℕ} (f : B m → B 1)
    (index : I → B m) (hindex : Function.Injective index)
    (h : ∀ u, f (index u) = 0) (hc : Control.histogram f 0 none = Fintype.card I) (v : I) :
    letI := LinearOrder.lift' index hindex
    ((Coloring.order f).symm (index v)).val = ((Fintype.orderIsoFinOfCardEq I rfl).symm v).val := by
  let a := f ∘ Coloring.order f
  let j := (Coloring.order f).symm (index v)
  have hj : a j = 0 := by simp [a, j, h]
  have hz : a 0 = a j := le_antisymm (order_mono f (Fin.zero_le _)) (by rw [hj]; exact Fin.zero_le _)
  have hl : leader a j = 0 :=
    le_antisymm ((leader_spec a (order_mono f) j).2 0 hz) (Fin.zero_le _)
  let g (u : I) : Fin (Fintype.card I) := ⟨Control.rank f (index u), by
    simpa only [h, hc] using Control.rank_lt f (index u)⟩
  let _ : LinearOrder I := LinearOrder.lift' _ hindex
  let e := Fintype.orderIsoFinOfCardEq (I) rfl
  have hm : StrictMono (g ∘ e) := fun x y hxy =>
    Control.rank_mono f ((h _).trans (h _).symm) (e.strictMono hxy)
  have he := congrFun hm.eq_id (e.symm v)
  simp only [Function.comp_apply, OrderIso.apply_symm_apply, id_eq] at he
  change j.val = (e.symm v).val
  rw [← he]
  change _ = Control.rank f (index v)
  rw [← groupRank_val]
  change _ = (j - leader a j).val
  rw [hl, sub_zero]

private theorem rank_live (v : localLive S r i) :
    ((Coloring.order (keys S (row S r i))).symm (localIndex S r v)).val =
      (ordinal S r i v).val := by
  let f := keys S (row S r i)
  have h (u : localLive S r i) : f (localIndex S r u) = 0 := (marked _).mpr ⟨u, rfl⟩
  have hc : Control.histogram f 0 none = count S r i := by
    rw [Control.histogram_none]
    have he : Finset.univ.filter (fun j => f j = 0) = Finset.univ.image (localIndex S r (i:=i)) := by
      ext j
      simpa only [Finset.mem_filter_univ, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
        using (marked (S:=S) (r:=r) (i:=i) j)
    rw [he, Finset.card_image_of_injective _ local_inj]
    rfl
  exact rank_index f (localIndex S r) local_inj h hc v

theorem pack_live (v : localLive S r i) (j : B (n S)) (hj : j.val = (ordinal S r i v).val) :
    pack S (row S r i) j = name S r v.val := by
  have he := Fin.ext (hj.trans (rank_live v).symm)
  rw [pack, Function.comp_apply, he, Equiv.apply_symm_apply, row_live]

theorem pack_other (j : B (n S)) (hj : ∀ v : localLive S r i, j.val ≠ (ordinal S r i v).val) :
    pack S (row S r i) j = pad S := by
  apply row_other
  rintro ⟨v, hv⟩
  apply hj v
  rw [← rank_live v, hv, Equiv.symm_apply_apply]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Header
end

/-! # Distributing station headers into the physical dictionary -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Header
open Coloring Transcript Dictionary
open scoped Classical
variable {F : Type} (S : Scheme F) (V t : ℕ)

abbrev source := Redistribute.input S.m (wordSize S t) (line S)
abbrev dest := Redistribute.output S.m V (height S t) (line S)

def paired (r : S.format.obj) : (source S t).obj :=
  (fun i => length S t (row S r i), fun i => pack S (row S r i))

private theorem limit (a : Slot (2 ^ S.m) V (height S t)) :
    capacity a / 2 ^ (S.e + t) ≤ 2 ^ (n S) := by
  have he : capacity a ≤ 2 ^ (n S) * 2 ^ (S.e + t) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ a.1.isLt)
  exact Nat.div_le_of_le_mul (by simpa only [mul_comm] using he)

def pick (a : Seat S V t) : B (n S) := a.2.castLE (limit S V t a.1)

def cut (z : (dest S V t).obj) (a : Seat S V t) := z a.1 (pick S V t a)

def eval (r : S.format.obj) : (headers S V t).obj :=
  cut S V t (Redistribute.eval (line S) (fun _ => pad S) (paired S t r))

theorem width_dest : (dest S V t).width ≤ (height S t + 1) * (2 ^ S.m * (line S).width) := by
  simp only [dest, Redistribute.output, Fmt.width_pi, Finset.sum_const, Finset.card_univ,
    Nat.nsmul_eq_mul, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Transcript.card_slots _ _ _)

theorem width_headers : (headers S V t).width ≤ (dest S V t).width := by
  simp only [headers, dest, Redistribute.output, Fmt.width_pi, line, Format.width_vec]
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro a _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (limit S V t a)

variable {S V t} {r : S.format.obj} (h : Fits S r V t)

theorem correct : eval S V t r = encode h := by
  unfold eval
  rw [Redistribute.correct (bank S r h) _ _ _ (length_row t)]
  funext a
  simp only [cut]
  by_cases he : a ∈ Set.range (seat h)
  · obtain ⟨v, rfl⟩ := he
    have hs : (bank S r h).seat.read (seat h v).1 = some (position S r v) :=
      ((bank S r h).seat.valid _ _).mpr rfl
    rw [hs, encode_seat]
    exact pack_live (⟨v, rfl⟩ : localLive S r (position S r v)) _ rfl
  · rw [encode_pad h a he]
    cases hs : (bank S r h).seat.read a.1 with
    | none => rfl
    | some i =>
      refine pack_other (S:=S) (r:=r) (i:=i) (pick S V t a) ?_
      rintro ⟨v, rfl⟩ hv
      apply he
      have hf : (seat h v).1 = a.1 := (((bank S r h).seat.valid _ _).mp hs).symm
      exact ⟨v, Sigma.ext hf ((Fin.heq_ext_iff (congrArg (fun s => capacity s / 2 ^ (S.e + t)) hf)).mpr hv.symm)⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Header
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail.Hop -/

/-!
# Following original exterior stacks

A span carries a local channel and the original stack key. The
long global name of the channel is shared by every block at its host.
This record contains no values of the exterior input bits.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail

open Assembly Coloring Packing Classical
variable {F : Type} {x y : Wire} {h u d e : ℕ}

abbrev Short (h d : ℕ) := Fin d ⊕ Fin h

def tag (c : Fin d) (s : Cell h) : Short h d → Bool :=
  Sum.elim (fun j => decide (j = c)) (Fintype.equivOfCardEq
    (show Fintype.card (Cell h) = Fintype.card (Fin h → Bool) by simp [Cell]) s)

theorem tag_injective {c c' : Fin d} {s s' : Cell h} (ht : tag c s = tag c' s') :
    c = c' ∧ s = s' := by
  have h₁ := congrFun ht (.inl c)
  have h₂ := congrArg (fun f => f ∘ Sum.inr) ht
  refine ⟨by simpa [tag] using h₁.symm, ?_⟩
  exact (Fintype.equivOfCardEq
    (show Fintype.card (Cell h) = Fintype.card (Fin h → Bool) by simp [Cell])).injective h₂

structure Record (S : Scheme F) (h d e : ℕ) where
  short : S.Span → Short h d → Bool
  long : B S.m → Fin d → Fin e → Bool

abbrev format (S : Scheme F) (h d e : ℕ) : Format where
  obj := Record S h d e
  pins := (S.Span × Short h d) ⊕ (B S.m × Fin d × Fin e)
  code :=
    { toFun := fun t => Sum.elim (fun v => t.short v.1 v.2) (fun v => t.long v.1 v.2.1 v.2.2)
      invFun := fun x => ⟨fun a b => x (.inl (a, b)), fun a b c => x (.inr (a, b, c))⟩
      left_inv := fun _ => rfl
      right_inv := by intro f; funext i; cases i <;> rfl }

variable [Field F] {S : Scheme F} {r : S.format.obj}
  {G : Diagram F (copies x (2 ^ h * u)) (copies y (2 ^ h * u))} (p : S.Presentation r G)
  (name : Stack.Outer x y ↪ (Fin e → Bool)) (data : Record S h d e)

def Marked (lane : B S.m → Stack.Outer x y → Fin d) : Prop :=
  ∀ (i : Stack.Outer x y) (s : Cell h), ∃ a : S.Span,
    S.width r a = u ∧ data.short a = tag (lane a.1.1 i) s ∧
    data.long a.1.1 (lane a.1.1 i) = name i ∧ ∀ t : Fin u,
      let v := (p.boundary (Stack.bit h u x y ((s, t), i))).val
      v.1 = a ∧ v.2.val = t.val

def Tracks : Prop := ∃ lane, Marked p name data lane

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

/-!
# Tracking the incoming exterior spans at a new host

A host receives a bounded bank of old names. Each occupied exterior
span points into that bank and selects one old span. Pointwise
preservation of offsets and widths implies preservation of entire
stacks, by injectivity of the two boundary maps.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Assembly Coloring Packing Classical
variable {F : Type} {S U : Scheme F} {k : ℕ}

abbrev Stub (S : Scheme F) := B S.h × B S.k × B S.e

def locate (i : B S.m) (q : Stub S) : S.Span := ((i, q.1, q.2.1), q.2.2)
def stub (x : S.Span) : Stub S := (x.1.2.1, x.1.2.2, x.2)

structure Move (S U : Scheme F) (k : ℕ) where
  nav : B U.m → B k → B S.m
  read : U.Span → Option (B k × Stub S)

namespace Move
variable (M : Move S U k)

def previous (q : U.Span) := (M.read q).map (fun p => locate (M.nav q.1.1 p.1) p.2)

variable [Field F] {x y : Wire} {G G' : Diagram F x y} {r : S.format.obj} {R : U.format.obj}
  (p : S.Presentation r G) (q : U.Presentation R G')

structure Agrees : Prop where
  mapped : ∀ j,
    let a := (p.boundary j).val
    let b := (q.boundary j).val
    M.previous b.1 = some a.1 ∧ U.width R b.1 = S.width r a.1 ∧ b.2.val = a.2.val
  active : ∀ w, (M.read w).isSome → ∃ j, (q.boundary j).val.1 = w

variable {M p q}

theorem Agrees.same (h : M.Agrees p q) {a b : slots x ⊕ slots y}
    (hs : (p.boundary a).val.1 = (p.boundary b).val.1) :
    (q.boundary a).val.1 = (q.boundary b).val.1 := by
  let n := (p.boundary b).val.2.val
  have hn : n < U.width R (q.boundary a).val.1 := by
    rw [(h.mapped a).2.1, hs]
    exact (p.boundary b).val.2.isLt
  let t : U.exposed R := ⟨⟨_, ⟨n, hn⟩⟩, (q.boundary a).property⟩
  obtain ⟨c, hc⟩ := q.boundary.surjective t
  have hc' : (q.boundary c).val.1 = (q.boundary a).val.1 := congrArg (fun x => x.val.1) hc
  have he : (p.boundary c).val.1 = (p.boundary b).val.1 := by
    apply Eq.trans _ hs
    apply Option.some.inj
    rw [← (h.mapped c).1, ← (h.mapped a).1, hc']
  have hd : (p.boundary c).val.2.val = (p.boundary b).val.2.val := by
    rw [← (h.mapped c).2.2, hc]
  have : c = b := p.boundary.injective (Subtype.ext (Sigma.ext he
    ((Fin.heq_ext_iff (congrArg (S.width r) he)).mpr hd)))
  exact this ▸ hc'.symm

end Move
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

/-!
# Candidate origin marks

An incoming channel consists of a local hop and a channel at the
corresponding previous host. Only channels used by an actual span
contribute to the bound on the number of distinct source names.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Assembly Coloring Packing Classical

abbrev Candidate (k d : ℕ) := B k × Fin d
abbrev Bits (J K : Type) (h e : ℕ) := (J × (K ⊕ Fin h)) ⊕ (K × Fin e)
abbrev Local {F : Type} (S : Scheme F) (h d e : ℕ) := Bits (Stub S) (Fin d) h e

variable {F : Type} {S U : Scheme F} {k h d e : ℕ}

def Record.row (a : Record S h d e) (v : B S.m) : Local S h d e → Bool :=
  Sum.elim (fun i => a.short (locate v i.1) i.2) (fun t => a.long v t.1 t.2)

/-- Translate a short lane number to a pair of hop and lane number. -/
def mark (p : B k) (x : Short h d → Bool) : Candidate k d ⊕ Fin h → Bool
  | .inl (j, i) => if j = p then x (.inl i) else false
  | .inr t => x (.inr t)

def flagged (c : Candidate k d) (s : Cell h) : Candidate k d ⊕ Fin h → Bool
  | .inl j => decide (j = c)
  | .inr t => tag c.2 s (.inr t)

theorem mark_tag (p : B k) (c : Fin d) (s : Cell h) :
    mark p (tag c s) = flagged (p, c) s := by
  funext q
  rcases q with ⟨j, i⟩ | t
  · by_cases he : j = p <;> simp [mark, tag, flagged, he]
  · rfl

def Move.marked (M : Move S U k) (a : Record S h d e) (q : U.Span) :=
  (M.read q).elim (fun _ => false) (fun t =>
    mark t.1 (a.short (locate (M.nav q.1.1 t.1) t.2)))

def Move.incoming (M : Move S U k) (a : Record S h d e) (v : B U.m) :
    Bits (Stub U) (Candidate k d) h e → Bool :=
  Sum.elim (fun t => M.marked a (locate v t.1) t.2)
    (fun t => a.long (M.nav v t.1.1) t.1.2 t.2)

variable [Field F] {x y : Wire} {u : ℕ}
  {G H : Diagram F (copies x (2 ^ h * u)) (copies y (2 ^ h * u))}
  {r : S.format.obj} {R : U.format.obj} {p : S.Presentation r G} {q : U.Presentation R H}
  {name : Stack.Outer x y ↪ (Fin e → Bool)} {a : Record S h d e} {M : Move S U k}

/-- One original stack becomes one entire span with exactly one incoming
mark. The name may occur through different hops for other stacks. -/
theorem Tracks.incoming (hT : Tracks p name a) (hM : M.Agrees p q) (hu : 0 < u)
    (i : Stack.Outer x y) (s : Cell h) :
    ∃ v c, U.width R v = u ∧ M.marked a v = flagged c s ∧
      a.long (M.nav v.1.1 c.1) c.2 = name i ∧ ∀ t : Fin u,
        let b := (q.boundary (Stack.bit h u x y ((s, t), i))).val
        b.1 = v ∧ b.2.val = t.val := by
  obtain ⟨lane, ht⟩ := hT
  obtain ⟨o, hw, ho, he, hb⟩ := ht i s
  let bit (t : Fin u) := Stack.bit h u x y ((s, t), i)
  let j : Fin u := ⟨0, hu⟩
  let v := (q.boundary (bit j)).val.1
  have h₀ := hM.mapped (bit j)
  have hv : M.previous v = some o := h₀.1.trans (congrArg some (hb j).1)
  obtain ⟨⟨w, t⟩, hr, hs⟩ := Option.map_eq_some_iff.mp hv
  have hloc : locate (M.nav v.1.1 w) t = o := hs
  have hname : M.nav v.1.1 w = o.1.1 := congrArg (fun z => z.1.1) hloc
  refine ⟨v, (w, lane o.1.1 i), h₀.2.1.trans ?_, ?_, ?_, fun t => ?_⟩
  · rw [(hb j).1, hw]
  · simp only [Move.marked, hr, Option.elim_some, hloc, ho, mark_tag]
  · exact hname ▸ he
  · exact ⟨hM.same ((hb t).1.trans (hb j).1.symm), ((hM.mapped _).2.2).trans (hb t).2⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

section
/-! # A short return hop and predecessor-span address -/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Coloring Assembly

variable {F : Type}

abbrev pointer (S : Scheme F) (k : ℕ) :=
  Format.pair .bit (.pair (.addr k) (.pair (.addr S.h) (.pair (.addr S.k) (.addr S.e))))

def point {k : ℕ} (S : Scheme F) : Option (B k × Stub S) → (pointer S k).obj
  | none => (false, 0, 0, 0, 0)
  | some p => (true, p)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

/-! # Padding short predecessor pointers to batch-read addresses -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail

open Assembly Coloring Classical
variable {F : Type} (S U : Scheme F) (k : ℕ)

def addressWidth := 1 + max (k + S.h + S.k + S.e) (U.h + U.k + U.e)

private def pointerSlot : (pointer S k).pins ↪ slots (word (addressWidth S U k)) :=
  choice (Function.Embedding.nonempty_of_card_le (by
    change (pointer S k).width ≤ Fintype.card (slots (word (addressWidth S U k)))
    rw [card_slots, wd_word]
    simp only [pointer, Format.width_pair, Format.width_addr, addressWidth]
    change 1 + (k + (S.h + (S.k + S.e))) ≤ _
    omega))

def projection : slots (word (addressWidth S U k)) → (pointer S k).pins ⊕ Bool :=
  Function.extend (pointerSlot S U k) Sum.inl (fun _ => .inr false)

def addresses : Option (B k × Stub S) ↪ B (addressWidth S U k) where
  toFun p := Control.decode _ (Sum.elim ((pointer S k).code (point S p)) id ∘ projection S U k)
  inj' := by
    intro x y he
    have h := (Control.decode _).injective he
    have hx : point S x = point S y := by
      apply (pointer S k).code.injective
      funext j
      have hh := congrFun h (pointerSlot S U k j)
      simpa only [Function.comp_apply, projection, (pointerSlot S U k).injective.extend_apply,
        Sum.elim_inl] using hh
    cases x <;> cases y <;> simp [point] at hx ⊢
    exact hx

abbrev Controls := Stub U × slots (word (addressWidth S U k))

variable {S U k}

def Move.control (M : Move S U k) (v : B U.m) (q : Controls S U k) : Bool :=
  (Control.decode _).symm (addresses S U k (M.read (locate v q.1))) q.2

theorem Move.control_eq (M : Move S U k) (v : B U.m) (q : Controls S U k) :
    M.control v q = Sum.elim ((pointer S k).code (point S (M.read (locate v q.1)))) id
      (projection S U k q.2) :=
  congrFun ((Control.decode _).symm_apply_apply _) q.2

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

/-! # Long and short fields of an exterior-tracking step -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Assembly Coloring
variable {F : Type} {S U : Scheme F} {k h d e : ℕ}

abbrev rowFormat (S : Scheme F) (h d e : ℕ) : Format :=
  ⟨Local S h d e → Bool, Local S h d e, .refl _⟩

abbrev localCommands (S U : Scheme F) (k : ℕ) : Format :=
  .vec U.h (.vec U.k (.vec U.e (pointer S k)))

abbrev controls (S U : Scheme F) (k : ℕ) := (localCommands S U k).vec U.m

abbrev receipts (S U : Scheme F) (k h d e : ℕ) :=
  Format.vec U.m (.vec k (rowFormat S h d e))

def Move.commands (M : Move S U k) : (controls S U k).obj :=
  fun a b c d => point S (M.read ((a, b, c), d))

def Move.received (M : Move S U k) (data : Record S h d e) : (receipts S U k h d e).obj :=
  fun a b => data.row (M.nav a b)

theorem width_row (S : Scheme F) (h d e : ℕ) :
    (rowFormat S h d e).width = 2 ^ (S.h + S.k + S.e) * (d + h) + d * e := by
  simp [rowFormat, Format.width, Local, Bits, Stub, pow_add, mul_assoc]

theorem width_format (S : Scheme F) (h d e : ℕ) :
    (format S h d e).width = 2 ^ S.m * (rowFormat S h d e).width := by
  simp only [format, rowFormat, Format.width, Local, Bits, Stub, Short, Scheme.Span, Scheme.Vtx,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem width_controls (S U : Scheme F) (k : ℕ) :
    (controls S U k).width = 2 ^ U.m * 2 ^ (U.h + U.k + U.e) * (1 + k + S.h + S.k + S.e) := by
  simp only [controls, localCommands, pointer, Format.width_vec, Format.width_pair,
    Format.width_addr, pow_add]
  rw [Format.width_bit]
  ring

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Coloring Assembly

def hop (k : ℕ) : Option (B k) → B (k + 1)
  | some i => ⟨i.val, by have := i.isLt; rw [pow_succ]; omega⟩
  | none => ⟨2 ^ k, by have := Nat.two_pow_pos k; rw [pow_succ]; omega⟩

def subroundNav {F : Type} {S U : Scheme F} (parent : B U.m → B S.m) (r : S.format.obj)
    (i : B U.m) (j : B (S.d + 1)) : B S.m :=
  if hj : j.val < 2 ^ S.d then (r (parent i)).1 ⟨j.val, hj⟩ else parent i

theorem nav_hop {F : Type} {S U : Scheme F} (parent : B U.m → B S.m) (r : S.format.obj)
    (i : B U.m) (j : Option (B S.d)) :
    subroundNav (U := U) parent r i (hop S.d j) = j.elim (parent i) (r (parent i)).1 := by
  cases j <;> simp [subroundNav, hop]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

/-!
# Looking up a batch of incoming markers

Each bit of a translated marker is either constant or an old marker
bit. Read the resulting columns at the predecessor pointers, then
append the long names, which require no indirect reads.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail

open Assembly Coloring Classical Install
variable {F : Type} (S U : Scheme F) (k h d e : ℕ)

abbrev ReadInput := (B k × Local S h d e) ⊕ Controls S U k
private abbrev Flag := Candidate k d ⊕ Fin h
private abbrev Column (w : ℕ) := B w ⊕ B w × slots (word w)

private theorem stub_card : Fintype.card (Stub S) = 2 ^ (S.h + S.k + S.e) := by
  simp [Stub, B, pow_add, mul_assoc]

private theorem target_le : Fintype.card (Stub U) ≤ 2 ^ addressWidth S U k := by
  rw [stub_card]
  exact Nat.pow_le_pow_right (by decide) (by unfold addressWidth; omega)

private def target : Stub U ↪ B (addressWidth S U k) :=
  choice (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact target_le S U k))

private def tap (q : Flag k h d) : Option (B k × Stub S) → ReadInput S U k h d e ⊕ Bool
  | none => .inr false
  | some (j, i) => match q with
    | .inl (p, b) => if p = j then .inl (.inl (j, .inl (i, .inl b))) else .inr false
    | .inr b => .inl (.inl (j, .inl (i, .inr b)))

private def collect : Flag k h d × Column (addressWidth S U k) → ReadInput S U k h d e ⊕ Bool
  | (j, .inl i) => tap S U k h d e j (Function.invFun (addresses S U k) i)
  | (_, .inr (i, b)) => .inl (.inr (Function.invFun (target S U k) i, b))

private def select (q : Stub U × Flag k h d) := (q.2, target S U k q.1)

private def longTap (q : Candidate k d × Fin e) : ReadInput S U k h d e :=
  .inl (q.1.1, .inr (q.1.2, q.2))

private def incoming (x : ReadInput S U k h d e → Bool) : Bits (Stub U) (Candidate k d) h e → Bool :=
  Sum.elim (fun q => Control.read (addressWidth S U k)
    (fun j => Sum.elim x id (collect S U k h d e (q.2, j))) (target S U k q.1))
    (x ∘ longTap S U k h d e)

private theorem incoming_eq (M : Move S U k) (a : Record S h d e) (v : B U.m) :
    incoming S U k h d e (Sum.elim (fun p => a.row (M.nav v p.1) p.2) (M.control v)) =
      M.incoming a v := by
  funext t
  rcases t with ⟨i, j⟩|⟨⟨p, i⟩, z⟩
  · have hi := Function.leftInverse_invFun (target S U k).injective i
    have ha (p) := Function.leftInverse_invFun (addresses S U k).injective p
    simp only [incoming, Sum.elim_inl, Control.read, collect, hi, Sum.elim_inr, Move.control,
      Equiv.apply_symm_apply, ha, Move.incoming, Move.marked]
    cases hp : M.read (locate v i) with
    | none => rfl
    | some q =>
      rcases j with ⟨p, b⟩|b
      · by_cases h : p = q.1 <;> simp [tap, mark, h, Record.row, locate]
      · rfl
  · rfl

private theorem total {x f o l w n m : ℕ} (hw : w + 1 ≤ m) (hm : 100 ≤ m)
    (hc : 2 ^ w ≤ n) (hx : x ≤ 4 * n * m ^ 2) (hf : f ≤ m ^ 2) (ho : o ≤ n) (hl : l ≤ n * m ^ 2) :
    5 * x + (x + 34 * (f * (2 ^ w + 2 ^ w * w)) + f * (10000 * 2 ^ w * (w + 1) ^ 3) +
      (f * 2 ^ w + 2 * (o * f) + o * f)) + (x + 2 * l + l) ≤ n * m ^ 8 := by
  have hw' : w ≤ m := by omega
  have hpow (j : ℕ) (hj : j ≤ 5) : m ^ j ≤ m ^ 5 := Nat.pow_le_pow_right (by omega) hj
  calc
    _ ≤ 5 * (4 * n * m ^ 2) + (4 * n * m ^ 2 + 34 * (m ^ 2 * (n + n * m)) + m ^ 2 * (10000 * n * m ^ 3) +
       (m ^ 2 * n + 2 * (n * m ^ 2) + n * m ^ 2)) + (4 * n * m ^ 2 + 2 * (n * m ^ 2) + n * m ^ 2) := by gcongr
    _ = n * (69 * m ^ 2 + 34 * m ^ 3 + 10000 * m ^ 5) := by ring
    _ ≤ n * (10103 * m ^ 5) := Nat.mul_le_mul_left _ (by have := hpow 2 (by decide); have := hpow 3 (by decide); omega)
    _ ≤ _ := by
      have h : 10103 ≤ m ^ 3 := (by decide : 10103 ≤ 100 ^ 3) |>.trans (Nat.pow_le_pow_left hm _)
      rw [show m ^ 8 = m ^ 3 * m ^ 5 by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)

variable (F : Type) [Field F]

theorem incoming_net (S U : Scheme F) (k h d e : ℕ) :
    let w := addressWidth S U k
    ∃ f : (ReadInput S U k h d e → Bool) → Bits (Stub U) (Candidate k d) h e → Bool,
      BNet F f ((2 ^ w + e) * (100 + w + 2 ^ k + h + d) ^ 8) ∧
      ∀ (M : Move S U k) (a : Record S h d e) (v : B U.m),
        f (Sum.elim (fun p => a.row (M.nav v p.1) p.2) (M.control v)) = M.incoming a v := by
  intro w
  refine ⟨incoming S U k h d e, ?_, incoming_eq S U k h d e⟩
  have prep := (tap_depends (collect S U k h d e)).bnet F
  have read := (Control.read_net F w).copies (Flag k h d)
  have out := (BNet.id F (Stub U × Flag k h d)).pull (select S U k h d)
  have long := (BNet.id F (Candidate k d × Fin e)).pull (longTap S U k h d e)
  apply (((prep.comp read).comp out).pair long).mono
  let n := 2 ^ w + e
  let m := 100 + w + 2 ^ k + h + d
  have hkpos : 0 < 2 ^ k := by positivity
  have hwpos : 0 < 2 ^ w := by positivity
  have hc : 2 ^ w ≤ n := by omega
  have hm : 100 ≤ m := by omega
  have hk : 2 ^ k * d + h ≤ m ^ 2 := by
    calc
      _ ≤ (2 ^ k + h) * (d + 1) := by rw [mul_add, add_mul, mul_one]; omega
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have ho := (target_le S U k).trans hc
  have hs : 2 ^ k * Fintype.card (Stub S) ≤ n := by
    rw [stub_card, ← pow_add]
    apply le_trans _ hc
    exact Nat.pow_le_pow_right (by decide) (by unfold w addressWidth; omega)
  have hl : Fintype.card (Candidate k d × Fin e) ≤ n * m ^ 2 := by
    simp only [Candidate, B, Fintype.card_prod, Fintype.card_fin]
    rw [mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hf : Fintype.card (Flag k h d) ≤ m ^ 2 := by simpa [Flag, Candidate, B] using hk
  have hx : Fintype.card (ReadInput S U k h d e) ≤ 4 * n * m ^ 2 := by
    have hz := Nat.le_pow (a := m) (by decide : 0 < 2)
    have hb : d + h ≤ m ^ 2 := by omega
    have hw : w ≤ m ^ 2 := by omega
    calc
      _ = (2 ^ k * Fintype.card (Stub S)) * (d + h) + Fintype.card (Candidate k d × Fin e) +
          Fintype.card (Stub U) * w := by
        simp only [ReadInput, Local, Bits, Controls, Candidate, Fintype.card_sum, Fintype.card_prod,
          B, Fintype.card_fin, card_slots, wd_word, w]
        ring
      _ ≤ n * m ^ 2 + n * m ^ 2 + n * m ^ 2 := by gcongr
      _ ≤ _ := by ring_nf; omega
  have H := total (by omega : w + 1 ≤ m) hm hc hx hf ho hl
  simpa only [Column, B, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    card_slots, wd_word, show localCost 1 = 34 by decide, n, m, w] using H

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

section
/-! # Cost of updating long names and short marks separately -/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Assembly Coloring
variable {F : Type} (S U : Scheme F) (k h d d' e : ℕ)

def cost :=
  let w := addressWidth S U k
  let m := 100 + w + 2 ^ k * (d + 1) + h + d + d'
  2 ^ U.m * (2 ^ w * m ^ 10 + (m + e) ^ 104)

private theorem overhead (m e n : ℕ) (hm : 100 ≤ m) :
    160 * (n * m ^ 8 + (m + e) ^ 102) ≤ n * m ^ 10 + (m + e) ^ 104 := by
  have h (x j : ℕ) (hx : 100 ≤ x) : 160 * x ^ j ≤ x ^ (j + 2) := by
    rw [pow_add, mul_comm (x ^ j)]
    exact Nat.mul_le_mul_right _ ((by decide : 160 ≤ 100 ^ 2) |>.trans (Nat.pow_le_pow_left hx 2))
  rw [mul_add, mul_left_comm 160 n]
  exact Nat.add_le_add (Nat.mul_le_mul_left n (h m 8 hm)) (h (m + e) 102 (by omega))

private theorem mixed (m e n : ℕ) (hm : 100 ≤ m) :
    (n + e) * m ^ 8 ≤ n * m ^ 8 + (m + e) ^ 102 := by
  rw [add_mul]
  apply Nat.add_le_add_left
  calc
    _ ≤ (m + e) * (m + e) ^ 8 := by gcongr <;> omega
    _ = (m + e) ^ 9 := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

theorem execute_bound :
    let w := addressWidth S U k
    let readCost := (2 ^ w + e) * (100 + w + 2 ^ k + h + d) ^ 8
    let x := 100 + Fintype.card (Candidate k d) + d' + h
    let updateCost := Fintype.card (Stub U) * x ^ 8 + (x + e) ^ 102
    ((receipts S U k h d e).pair (controls S U k)).width +
      34 * (2 ^ U.m * Fintype.card (ReadInput S U k h d e)) +
      2 ^ U.m * (readCost + updateCost) + 3 * (format U h d' e).width ≤ cost S U k h d d' e := by
  intro w readCost x updateCost
  let m := 100 + w + 2 ^ k * (d + 1) + h + d + d'
  let T := 2 ^ w * m ^ 8 + (m + e) ^ 102
  have hm : 100 + w + 2 ^ k + 2 ^ k * d + h + d + d' = m := by unfold m; ring
  have hp : 1 ≤ 2 ^ k := by exact Nat.one_le_pow _ _ (by decide)
  have hm' : 100 ≤ m := by omega
  have ho : 2 ^ (U.h + U.k + U.e) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by unfold w addressWidth; omega)
  have hi : 2 ^ k * 2 ^ (S.h + S.k + S.e) ≤ 2 ^ w := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold w addressWidth; omega)
  have hmix : (2 ^ w + e) * m ≤ T :=
    (Nat.mul_le_mul_left _ (Nat.le_pow (by decide : 0 < 8))).trans (mixed m e (2 ^ w) hm')
  have hr : readCost ≤ T := by
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 8)).trans (mixed m e (2 ^ w) hm')
  have hc : updateCost ≤ T := by
    have h₁ : Fintype.card (Stub U) ≤ 2 ^ w := by simpa [Stub, B, pow_add, mul_assoc] using ho
    have h₂ : x ≤ m := by
      simp only [x, Candidate, B, Fintype.card_prod, Fintype.card_fin]
      omega
    unfold updateCost T
    gcongr
  have ha : 2 ^ k * (rowFormat S h d e).width ≤ T := by
    rw [width_row]
    calc
      _ = (2 ^ k * 2 ^ (S.h + S.k + S.e)) * (d + h) + e * (2 ^ k * d) := by ring
      _ ≤ 2 ^ w * m + e * m := Nat.add_le_add (Nat.mul_le_mul hi (by omega)) (Nat.mul_le_mul_left _ (by omega))
      _ ≤ T := by rw [← add_mul]; exact hmix
  have hb : 2 ^ (U.h + U.k + U.e) * w ≤ T :=
    (Nat.mul_le_mul (ho.trans (Nat.le_add_right _ _)) (by omega)).trans hmix
  have hin : Fintype.card (ReadInput S U k h d e) ≤ 2 * T := by
    rw [Fintype.card_sum, Fintype.card_prod (B k), Fintype.card_fin,
      Fintype.card_prod (Stub U), card_slots, wd_word,
      show Fintype.card (Stub U) = 2 ^ (U.h + U.k + U.e) by simp [Stub, B, pow_add, mul_assoc], two_mul]
    exact Nat.add_le_add ha hb
  have hfeed : ((receipts S U k h d e).pair (controls S U k)).width ≤ 2 ^ U.m * (2 * T) := by
    rw [Format.width_pair, width_controls, Format.width_vec, Format.width_vec, mul_assoc, ← mul_add, two_mul]
    apply Nat.mul_le_mul_left
    exact Nat.add_le_add ha ((Nat.mul_le_mul_left _ (by unfold w addressWidth; omega)).trans hb)
  have hout : (format U h d' e).width ≤ 2 ^ U.m * T := by
    rw [width_format, width_row, mul_comm d']
    apply Nat.mul_le_mul_left
    refine le_trans ?_ hmix
    rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul ho (by omega)) (Nat.mul_le_mul_left _ (by omega))
  calc
    _ ≤ 2 ^ U.m * (2 * T) + 34 * (2 ^ U.m * (2 * T)) + 2 ^ U.m * (T + T) + 3 * (2 ^ U.m * T) := by gcongr
    _ ≤ 2 ^ U.m * (160 * T) := by ring_nf; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (overhead m e _ hm')

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

/-! # Relabeling incoming spans by a compact table of distinct names -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Assembly Coloring Packing Classical Finset

variable {F J K : Type} [Fintype J] [Fintype K] {S U : Scheme F} {k h d e : ℕ}

def pool (x : Bits J K h e → Bool) : Compact.Input K e → Bool
  | (c, none) => decide (∃ j, x (.inl (j, .inl c)) = true)
  | (c, some i) => x (.inr (c, i))

def rename (x : Bits J K h e → Bool) (y : Compact.Output K d e → Bool) :
    Bits J (Fin d) h e → Bool
  | .inl (j, .inl i) => decide (∃ c, x (.inl (j, .inl c)) = true ∧ y (.inr (c, i)) = true)
  | .inl (j, .inr t) => x (.inl (j, .inr t))
  | .inr (i, s) => y (.inl (i, s))

def update (d : ℕ) (x : Bits J K h e → Bool) := rename x (Compact.run d (pool x))

def fromRows (x : B S.m → Local S h d e → Bool) : Record S h d e where
  short j t := x j.1.1 (.inl (stub j, t))
  long j c p := x j (.inr (c, p))

def Move.update (M : Move S U k) (d' : ℕ) (a : Record S h d e) : Record U h d' e :=
  fromRows (fun v => Trail.update d' (M.incoming a v))

variable [Field F] {x y : Wire} {u : ℕ}
  {G H : Diagram F (copies x (2 ^ h * u)) (copies y (2 ^ h * u))}
  {r : S.format.obj} {R : U.format.obj} {p : S.Presentation r G} {q : U.Presentation R H}
  {name : Stack.Outer x y ↪ (Fin e → Bool)} {a : Record S h d e} {M : Move S U k}

def origins (q : U.Presentation R H) (v : B U.m) :=
  univ.filter (fun j : Stack.Outer x y => ∃ s t, (q.boundary (Stack.bit h u x y ((s, t), j))).val.1.1.1 = v)

private theorem names_subset (hT : Tracks p name a) (hM : M.Agrees p q) (hu : 0 < u) (v : B U.m) :
    Compact.names (pool (M.incoming a v)) ⊆ (origins q v).image name := by
  rintro _ hname
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hname
  obtain ⟨j, hj⟩ := of_decide_eq_true (mem_filter.mp hc).2
  change M.marked a (locate v j) (.inl c) = true at hj
  have has : (M.read (locate v j)).isSome := by
    cases hp : M.read (locate v j) with
    | none => simp [Move.marked, hp] at hj
    | some v => rfl
  obtain ⟨t, ht⟩ := hM.active _ has
  obtain ⟨⟨⟨s, t⟩, i⟩, rfl⟩ := (Stack.bit h u x y).surjective t
  obtain ⟨v', c', _, hm, he, hb⟩ := hT.incoming hM hu i s
  have hv := (hb t).1.symm.trans ht
  rw [hv] at hm he
  rw [hm] at hj
  have : c = c' := of_decide_eq_true hj
  subst c'
  refine mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, s, t, ?_⟩, he.symm⟩
  exact congrArg (fun v => v.1.1) ht

/-- The name width is paid once per channel, independently of how
many exterior spans and blocks use it. -/
theorem Tracks.update (hT : Tracks p name a) (hM : M.Agrees p q) (hu : 0 < u)
    {d' : ℕ} (hd : 0 < d') (cap : ∀ v, (origins q v).card ≤ d') :
    Tracks q name (M.update d' a) := by
  let b v := M.incoming a v
  have hc (v) : (Compact.names (pool (b v))).card ≤ d' :=
    (card_le_card (names_subset hT hM hu v)).trans (card_image_le.trans (cap v))
  choose f hf using fun v => Compact.correct hd (pool (b v)) (hc v)
  refine ⟨fun z i => f z (name i), fun i s => ?_⟩
  obtain ⟨v, c, hw, hv, he, hb⟩ := hT.incoming hM hu i s
  let z := v.1.1
  have ht (t) : b z (.inl (stub v, t)) = flagged c s t := congrFun hv t
  have hp : pool (b z) (c, none) = true :=
    decide_eq_true ⟨stub v, by rw [ht]; simp [flagged]⟩
  have hn : Compact.name (pool (b z)) c = name i := he
  obtain ⟨hl, hs⟩ := hf z c hp
  rw [hn] at hl hs
  refine ⟨v, hw, ?_, funext hl, hb⟩
  funext t
  change Trail.update d' (b z) (.inl (stub v, t)) = tag (f z (name i)) s t
  cases t with
  | inl t =>
    simp only [Trail.update, rename, ht, flagged, decide_eq_true_eq, exists_eq_left, hs, tag, Sum.elim_inl]
  | inr t => exact ht (.inr t)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

/-! # Routing channel flags without repeating the long names per block -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Classical Install

variable {F I J K : Type} [Field F] [Fintype I] [Fintype J] [Fintype K]

private theorem any_gate (p : (I → Bool) → J × K → Bool) (hp : Depends p 2) :
    BNet F (fun x j => decide (∃ k, p x (j, k) = true))
      (Fintype.card I + Fintype.card J * (70 * Fintype.card K + 1)) := by
  have h := (hp.bnet F).comp ((BNet.any F K).copies J)
  apply (h.rename (.refl _) (Equiv.prodUnique J Unit)).mono
  rw [Fintype.card_prod, show localCost 2 = 68 by decide]
  exact le_of_eq (by ring)

private theorem join_gate {p : (I → Bool) → K → Bool} {m : ℕ} (hp : BNet F p m)
    (e : J → I ⊕ K) :
    BNet F (fun x => Sum.elim x (p x) ∘ e)
      (7 * Fintype.card I + Fintype.card K + 3 * Fintype.card J + m) := by
  have h := ((BNet.id F I).pair hp).comp ((BNet.id F J).pull e)
  apply h.mono
  rw [Fintype.card_sum]
  omega

variable {h e d : ℕ}

def poolCost (J K : Type) [Fintype J] [Fintype K] (h e : ℕ) :=
  8 * Fintype.card (Bits J K h e)+ 3 * Fintype.card (Compact.Input K e) +
    Fintype.card K * (70 * Fintype.card J + 2)

theorem pool_net : BNet F (pool (J := J) (K := K) (h := h) (e := e)) (poolCost J K h e) := by
  let p (x : Bits J K h e → Bool) (k : K × J) := x (.inl (k.2, .inl k.1))
  have hd : Depends p 2 := by
    intro k
    exact ⟨{.inl (k.2, .inl k.1)}, by simp, fun _ _ H => H _ (by simp)⟩
  let f : Compact.Input K e → Bits J K h e ⊕ K
    | (k, none) => .inr k
    | (k, some j) => .inl (.inr (k, j))
  have hb := join_gate (any_gate (F := F) p hd) f
  convert hb using 1
  · funext x j
    rcases j with ⟨k, _|t⟩ <;> rfl
  · unfold poolCost
    ring

abbrev Join (J K : Type) (h d e : ℕ) := Bits J K h e ⊕ Compact.Output K d e

def renameCost (J K : Type) [Fintype J] [Fintype K] (h d e : ℕ) :=
  8 * Fintype.card (Join J K h d e) + 3 * Fintype.card (Bits J (Fin d) h e) +
    Fintype.card (J × Fin d) * (70 * Fintype.card K + 2)

theorem rename_net :
    BNet F (fun x : Join J K h d e → Bool => rename (x ∘ Sum.inl) (x ∘ Sum.inr))
      (renameCost J K h d e) := by
  let p (x : Join J K h d e → Bool) (k : (J × Fin d) × K) :=
    x (.inl (.inl (k.1.1, .inl k.2))) && x (.inr (.inr (k.2, k.1.2)))
  have hd : Depends p 2 := by
    intro k
    let a : Join J K h d e := .inl (.inl (k.1.1, .inl k.2))
    let b : Join J K h d e := .inr (.inr (k.2, k.1.2))
    exact ⟨{a, b}, Finset.card_le_two, fun _ _ H => congrArg₂ Bool.and (H a (by simp)) (H b (by simp))⟩
  let f : Bits J (Fin d) h e → Join J K h d e ⊕ (J × Fin d)
    | .inl (j, .inl t) => .inr (j, t)
    | .inl (j, .inr t) => .inl (.inl (.inl (j, .inr t)))
    | .inr p => .inl (.inr (.inl p))
  have hb := join_gate (any_gate (F := F) p hd) f
  convert hb using 1
  · funext x t
    rcases t with ⟨j, i|i⟩|⟨k, u⟩
    · simp only [rename, Function.comp_apply, f, Sum.elim_inr, p, Bool.and_eq_true]
    · rfl
    · rfl
  · unfold renameCost
    ring

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

section
/-! # Cost of updating long channel names and short span tags -/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail

open Install

private theorem update_bound (J K : Type) [Fintype J] [Fintype K] (h d e : ℕ) :
    5 * Fintype.card (Bits J K h e) + Fintype.card (Bits J K h e) +
      (poolCost J K h e + (Fintype.card K + d + e + 2) ^ 100) + renameCost J K h d e ≤
      Fintype.card J * (100 + Fintype.card K + d + h) ^ 8 +
        (100 + Fintype.card K + d + h + e) ^ 102 := by
  let k := Fintype.card K
  let T := 100 + k + d + h
  let U := T + e
  let per := 22 * (k + h) + 70 * k + 3 * (d + h) + d * (70 * k + 2)
  let common := 22 * k * e + 3 * k * (e + 1) + 2 * k + 8 * (d * e + k * d) + 3 * d * e
  have hp : per ≤ 200 * T ^ 2 := by unfold per T; ring_nf; omega
  have he : common ≤ 200 * U ^ 2 := by unfold common U T; ring_nf; omega
  have aux (m : ℕ) (hm : 100 ≤ m) : 200 * m ^ 2 ≤ m ^ 4 := by
    rw [show m ^ 4 = m ^ 2 * m ^ 2 from pow_add m 2 2]
    exact Nat.mul_le_mul_right _ ((by decide : 200 ≤ 100 ^ 2).trans (Nat.pow_le_pow_left hm _))
  have hp' : per ≤ T ^ 8 :=
    (hp.trans (aux T (by omega))).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have he' : common ≤ U ^ 100 :=
    (he.trans (aux U (by omega))).trans (Nat.pow_le_pow_right (by omega) (by decide))
  calc
    _ = Fintype.card J * per + (common + (k + d + e + 2) ^ 100) := by
      simp only [poolCost, renameCost, Join, Bits, Compact.Input, Compact.Output,
        Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
      unfold per common k
      generalize (Fintype.card K + d + e + 2) ^ 100 = c
      ring
    _ ≤ Fintype.card J * T ^ 8 + (U ^ 100 + U ^ 100) := by
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hp')
        (Nat.add_le_add he' (Nat.pow_le_pow_left (by omega) _))
    _ ≤ _ := by
      apply Nat.add_le_add_left
      change U ^ 100 + U ^ 100 ≤ U ^ 102
      rw [← mul_two, show U ^ 102 = U ^ 100 * U ^ 2 from pow_add U 100 2]
      exact Nat.mul_le_mul_left _ ((by omega : 2 ≤ U).trans (Nat.le_pow (by decide)))

theorem update_net (F J K : Type) [Field F] [Fintype J] [Fintype K] (h d e : ℕ) :
    BNet F (Trail.update (J := J) (K := K) (h := h) (e := e) d)
      (Fintype.card J * (100 + Fintype.card K + d + h) ^ 8 +
        (100 + Fintype.card K + d + h + e) ^ 102) := by
  have hc := (pool_net (J := J) (h := h)).comp (Compact.net F K d e)
  exact (((BNet.id F _).pair hc).comp rename_net).mono (update_bound J K h d e)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

/-! # Executing a trail update simultaneously at all hosts -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail

open Assembly Coloring Install Classical
variable {F : Type} (S U : Scheme F) (k h d e : ℕ)

abbrev feed := (receipts S U k h d e).pair (controls S U k)
private abbrev inputRow : Format := ⟨ReadInput S U k h d e → Bool, _, .refl _⟩

private def wires : B U.m × ReadInput S U k h d e → (feed S U k h d e).pins ⊕ Bool
  | (v, .inl a) => .inl (.inl (v, a))
  | (v, .inr (a, b)) => Sum.map (fun j => .inr (v, a.1, a.2.1, a.2.2, j)) id (projection S U k b)

private def prepare (x : (feed S U k h d e).obj) (v : B U.m) (i : ReadInput S U k h d e) :=
  Sum.elim ((feed S U k h d e).code x) id (wires S U k h d e (v, i))

private theorem prepare_eq (M : Move S U k) (a : Record S h d e) (v : B U.m) :
    prepare S U k h d e (M.received a, M.commands) v =
      Sum.elim (fun p => a.row (M.nav v p.1) p.2) (M.control v) := by
  funext i
  rcases i with ⟨j, b⟩ | ⟨⟨j, p, q⟩, b⟩
  · rfl
  · simp only [prepare, wires, Sum.elim_inr, Move.control_eq]
    cases projection S U k b <;> rfl

private theorem prepare_net [Field F] :
    Circuit F (feed S U k h d e) (.vec U.m (inputRow S U k h d e)) (prepare S U k h d e)
      ((feed S U k h d e).width + 34 * (2 ^ U.m * Fintype.card (ReadInput S U k h d e))) := by
  have ht := (tap_depends (wires S U k h d e)).bnet F
  unfold Circuit
  convert ht using 1
  · funext x ⟨v, i⟩
    change Sum.elim ((feed S U k h d e).code ((feed S U k h d e).code.symm x)) id _ = _
    rw [Equiv.apply_symm_apply]
    rfl
  · rw [Fintype.card_prod (B U.m), Fintype.card_fin, show localCost 1 = 34 by decide]

private theorem fromRows_net [Field F] :
    Circuit F (.vec U.m (rowFormat U h d e)) (format U h d e) fromRows
      (3 * (format U h d e).width) := by
  let p : (format U h d e).pins → B U.m × Local U h d e
    | .inl (j, b) => (j.1.1, .inl (stub j, b))
    | .inr (v, j, b) => (v, .inr (j, b))
  have q := Circuit.project (F := F) (A := .vec U.m (rowFormat U h d e))
    (D := format U h d e) (f := fromRows) p (by rintro x (j | j) <;> rfl)
  apply q.mono
  rw [width_format, Format.width_vec]
  omega

theorem execute_net (F : Type) [Field F] (S U : Scheme F) (k h d d' e : ℕ) :
    ∃ f, Circuit F (feed S U k h d e) (format U h d' e) f (cost S U k h d d' e) ∧
      ∀ (M : Move S U k) (a : Record S h d e), f (M.received a, M.commands) = M.update d' a := by
  obtain ⟨r, hr, he⟩ := incoming_net F S U k h d e
  have up := update_net F (Stub U) (Candidate k d) h d' e
  have step := Circuit.map (F := F) (A := inputRow S U k h d e) (D := rowFormat U h d' e)
    (fun _ : B U.m => Trail.update d' ∘ r) (fun _ => hr.comp up)
  have net := ((prepare_net S U k h d e).comp step).comp (fromRows_net U h d' e)
  refine ⟨_, net.mono (execute_bound S U k h d d' e), fun M a => ?_⟩
  unfold Move.update
  apply congrArg fromRows
  funext i
  exact congrArg (Trail.update d') ((congrArg r (prepare_eq S U k h d e M a i)).trans (he M a i))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Factor -/

/-! # Pulling a scalar factor through the attached border -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Border

variable {F T : Type} [Field F] [Fintype T] {a b x y : Wire}
  (Z : Border F T x y a b) {G : Diagram F a b}
  {S : Assembly.Scheme F} {r : S.format.obj}

theorem attach_factor (q : S.Presentation r G) (v : Val x) (w : Val y) :
    (Z.attach G).eval v w = Assembly.Fmt.weight S.scalar r * (Z.attach G.sweep).eval v w := by
  rw [Z.eval_attach, Z.eval_attach]
  simp only [q.sweep_eval, Finset.mul_sum, mul_assoc]

end OAI.LinearAlgebra.MatrixExponent.Packing.Border
end

/-!
# Addresses of the frozen stations after a change of host

The parent host is shared by all blocks of a child. Within a block,
a short pair of indices suffices to recover the old table and pins.
Unused candidates and the core station require no frozen record.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Packing Coloring
open scoped Classical

variable {F T : Type} {D : Template F} (A : Attachment D) (Y : Template F) (k : ℕ)

abbrev Place (Y : Template F) (k : ℕ) := B Y.scheme.m × B Y.scheme.h × B k

abbrev pointer := Format.pair .bit (.pair (.addr D.scheme.h) (.addr A.k))

def tag : Option (B D.scheme.h × B A.k) → A.pointer.obj
  | none => (false, 0, 0)
  | some t => (true, t)

def untag (x : A.pointer.obj) := if x.1 then some x.2 else none

theorem untag_tag (x : Option (B D.scheme.h × B A.k)) : A.untag (A.tag x) = x := by
  cases x <;> rfl

structure Relocation where
  parent : B Y.scheme.m → B D.scheme.m
  prev : B Y.scheme.m → B Y.scheme.h → B k → Option (B D.scheme.h × B A.k)

namespace Relocation
variable {A Y k} (R : A.Relocation Y k)

def flags : (Format.vec Y.scheme.m (.vec Y.scheme.h (.vec k A.pointer))).obj :=
  fun i j l => A.tag (R.prev i j l)

def back (j : Place Y k) : Option A.scheme.Vtx :=
  (R.prev j.1 j.2.1 j.2.2).map (Prod.mk (R.parent j.1))

def kept (r : A.format.obj) (j : Place Y k) :=
  (R.back j).filter (fun u => A.live (r.2 u.1 u.2.1) u.2.2 && decide (u.2.2 ≠ 0))

variable [Field F] [Fintype T] {x y a b : Wire} {u v : ℕ} {L : Fringe x y T}
  {G : HostNet F L D.scheme.h u} {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y}
  {r : A.format.obj} {s : Y.format.obj}
  (q : A.Encloses r G Z) (p : Y.Encodes s H) (slot : T → B k)

structure Moves : Prop where
  positive : ∀ t, slot t ≠ 0
  iff : ∀ j t, R.back j = some (q.pres.vertex (.inr t)) ↔
    j = (p.post.host (H.park t).1, p.post.block (H.park t).2, slot t)

theorem active (j : Place Y k) (w : A.scheme.Vtx) (h : R.kept r j = some w) :
    ∃ t, w = q.pres.vertex (.inr t) := by
  simp only [kept, Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨t|t, ht⟩ := (q.occupied w).mp h.2.1
  · exact (h.2.2 (by rw [← ht, q.internal])).elim
  · exact ⟨t, ht.symm⟩

theorem kept_iff (h : R.Moves q p slot) (j : Place Y k) (t : T) :
    R.kept r j = some (q.pres.vertex (.inr t)) ↔
      j = (p.post.host (H.park t).1, p.post.block (H.park t).2, slot t) := by
  have he := (q.occupied _).mpr ⟨.inr t, rfl⟩
  have hn : (q.pres.vertex (.inr t)).2.2 ≠ 0 := by rw [q.frozen]; exact q.positive t
  simp only [kept, Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq, he, true_and, h.iff]
  exact and_iff_left hn

end Relocation
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Bounding the number of live frozen stations at one occurrence -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment

open Coloring Packing Finset
open scoped Classical

def occupiedSeats {k : ℕ} (live : B k → Bool) : Finset (B k) :=
  univ.filter fun j => j ≠ 0 ∧ live j = true

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D : Template F}
  {A : Attachment D} {r : A.format.obj} {u N : ℕ} {L : Fringe x y T}
  {G : HostNet F L D.scheme.h u} {Z : Border F T a b x y} {δ : ℝ}

/-- Every occupied seat apart from the core pays at least one charge
of size `δ`, and all its charges occur at the same parked location. -/
theorem Encloses.slot_count (q : A.Encloses r G Z) (hd : 0 < δ)
    (charge : ∀ t, δ ≤ L.scale * L.charge t)
    (bound : ∀ v i, G.load v i ≤ (N : ℝ) * δ) (v : B D.scheme.m) (i : B D.scheme.h) :
    (occupiedSeats (A.live (r.2 v i))).card ≤ N := by
  let seats := occupiedSeats (A.live (r.2 v i))
  have image (j) (hj : j ∈ seats) :
      ∃ t, q.core.post.host (G.park t).1 = v ∧ q.core.post.block (G.park t).2 = i ∧ q.slot t = j := by
    obtain ⟨hn, hl⟩ := (mem_filter.mp hj).2
    obtain ⟨t | t, ht⟩ := (q.occupied (v, i, j)).mp hl
    · rw [q.internal] at ht
      exact (hn (congrArg (fun p => p.2.2) ht).symm).elim
    · rw [q.frozen] at ht
      exact ⟨t, (Prod.mk.inj ht).1, Prod.mk.inj (Prod.mk.inj ht).2⟩
  change seats.card ≤ N
  by_cases he : seats.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp he]
  obtain ⟨j, hj⟩ := he
  obtain ⟨t, ht, ht', _⟩ := image j hj
  let p := G.park t
  let s := univ.filter fun y => G.park y = p
  have hsub : seats ⊆ s.image q.slot := by
    intro k hk
    obtain ⟨y, hy, hy', hslot⟩ := image k hk
    have hp : G.park y = p := Prod.ext (q.core.post.host.injective (hy.trans ht.symm))
      (q.core.post.block.injective (hy'.trans ht'.symm))
    exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hp⟩, hslot⟩
  refine ((card_le_card hsub).trans card_image_le).trans ?_
  have hcost : (s.card : ℝ) * δ ≤ (N : ℝ) * δ := calc
    _ = ∑ _ ∈ s, δ := by simp
    _ ≤ ∑ y ∈ s, L.scale * L.charge y := sum_le_sum fun y _ => charge y
    _ = L.scale * push G.park L.charge p := by
      rw [← mul_sum, push]
      simp only [s, sum_filter]
      congr 1
      apply sum_congr rfl
      intro i _
      split <;> rfl
    _ ≤ G.load p.1 p.2 := by
      unfold HostNet.load
      have := G.rate_nonneg
      exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    _ ≤ _ := bound _ _
  exact_mod_cast le_of_mul_le_mul_right hcost hd

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Relabeling attachment records without changing any port order -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment

open Coloring Packing

variable {F T : Type} {D : Template F} (A : Attachment D) (n : ℕ) (read : B n → B A.ℓ)

/-- Only the label code changes. All local station and span indices are preserved. -/
abbrev recode : Attachment D where
  k := A.k
  e := A.e
  ℓ := n
  decode := A.decode ∘ read
  live := A.live ∘ read
  charge := A.charge ∘ read
  coreSpan := A.coreSpan

variable [Field F] [Fintype T] {x y a b : Wire} {u : ℕ} {L : Fringe x y T}
  {G : HostNet F L D.scheme.h u} {Z : Border F T a b x y} {A n read}
  {core : D.format.obj} {old : A.label.obj} {fresh : (A.recode n read).label.obj}

def Encloses.recode (q : A.Encloses (core, old) G Z) (h : old = fun i j => read (fresh i j)) :
    (A.recode n read).Encloses (core, fresh) G Z := by
  subst old
  exact {
    full := q.full
    tether := q.tether
    core := q.core
    pres := {
      vertex := q.pres.vertex
      pin := q.pres.pin
      cover := q.pres.cover
      sample := q.pres.sample
      vacant := q.pres.vacant
      proper := q.pres.proper
      internal := q.pres.internal
      input := q.pres.input
      output := q.pres.output }
    directed := q.directed
    occupied := q.occupied
    slot := q.slot
    positive := q.positive
    internal := q.internal
    frozen := q.frozen
    charge := q.charge
    ordered := q.ordered }

variable (q : A.Encloses (core, old) G Z) (h : old = fun i j => read (fresh i j))

@[simp] theorem Encloses.recode_core : (q.recode h).core = q.core := by subst old; rfl
@[simp] theorem Encloses.recode_slot : (q.recode h).slot = q.slot := by subst old; rfl
@[simp] theorem Encloses.recode_vertex : (q.recode h).pres.vertex = q.pres.vertex := by subst old; rfl

variable {width height : ℕ}

omit [Field F] in
include h in
theorem recode_fits (fit : A.scheme.Fits (A.rows (core, old)) width height) :
    (A.recode n read).scheme.Fits ((A.recode n read).rows (core, fresh)) width height := by
  subst old
  exact fit

theorem Encloses.recode_store (fit : A.scheme.Fits (A.rows (core, old)) width height)
    (i : Val a) (j : Val b) :
    (A.recode n read).scheme.store _ (recode_fits h fit) ((q.recode h).pres.exterior i j) =
      A.scheme.store _ fit (q.pres.exterior i j) := by
  subst old
  rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Enlarging a station's span index without changing its bits or value -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring
open scoped Classical

structure Station (F : Type) (e : ℕ) where
  width : B e → ℕ
  value : ((Σ j, Fin (width j)) → Bool) → F

namespace Station
variable {F : Type} {d k e f : ℕ}

def ofPattern (p : Pattern F d k e) (t : B k) : Station F e :=
  ⟨p.width t, fun x => p.value t (fun s i => x ⟨s, i⟩)⟩

def blank [One F] : Station F e := ⟨fun _ => 0, fun _ => 1⟩

abbrev Pins (s : Station F e) := Σ j, Fin (s.width j)

variable (s : Station F e) (index : B e ↪ B f)

private def size := Function.extend index s.width (fun _ => 0)

private theorem size_at (i : B e) : s.size index (index i) = s.width i :=
  index.injective.extend_apply _ _ _

private def embed : s.Pins ≃ (Σ j, Fin (s.size index j)) := by
  let g : s.Pins ↪ (Σ j, Fin (s.size index j)) :=
    Function.Embedding.sigmaMap index (fun i => (finCongr (s.size_at index i).symm).toEmbedding)
  refine Equiv.ofBijective g ⟨g.injective, ?_⟩
  rintro ⟨j, i⟩
  by_cases h : j ∈ Set.range index
  · obtain ⟨t, rfl⟩ := h
    exact ⟨⟨t, i.cast (s.size_at index t)⟩, rfl⟩
  · have hz : s.size index j = 0 := Function.extend_apply' _ _ _ h
    exact Fin.elim0 (i.cast hz)

def enlarge : Station F f := ⟨s.size index, fun x => s.value (x ∘ s.embed index)⟩

variable {s index} {t : Station F f} (h : t = s.enlarge index)

def ports : s.Pins ≃ t.Pins := h.symm ▸ s.embed index

theorem ports_at (j : s.Pins) :
    (ports h j).1 = index j.1 ∧ (ports h j).2.val = j.2.val := by
  subst t
  exact ⟨rfl, rfl⟩

theorem eval_at (x : t.Pins → Bool) : t.value x = s.value (x ∘ ports h) := by
  subst t
  rfl

include h in
theorem width_at (j : B e) : t.width (index j) = s.width j := by rw [h]; exact s.size_at index j

end Station
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-!
# The label of a reattached occurrence

One core table is selected per occurrence. Each frozen station keeps
its old table selector and station number. New peer indices refer to
a common neighbor list and carry no global host names.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring Packing
open scoped Classical

variable {F : Type} {D : Template F} (A : Attachment D) (Y : Template F) (k : ℕ)

abbrev spanBits := max A.e Y.scheme.e
def inner : B Y.scheme.e ↪ B (A.spanBits Y) := Fin.castLEEmb (Nat.pow_le_pow_right (by decide) (le_max_right ..))
def outer : B A.e ↪ B (A.spanBits Y) := Fin.castLEEmb (Nat.pow_le_pow_right (by decide) (le_max_left ..))

abbrev member := Format.pair .bit (.pair (.addr A.ℓ) (.addr A.k))
abbrev endpoint := Format.pair (.addr Y.scheme.d) (.pair (.addr k) (.addr (A.spanBits Y)))
abbrev contact := Format.pair .bit (.pair .bit (A.endpoint Y k))
abbrev record := Format.pair (.addr Y.scheme.ℓ) (.vec k (A.member.pair (.vec (A.spanBits Y) (A.contact Y k))))

abbrev Links := Place Y k × B (A.spanBits Y) → Bool × Option (A.endpoint Y k).obj

def point (p : Bool × Option (A.endpoint Y k).obj) : (A.contact Y k).obj :=
  (p.1, p.2.isSome, p.2.getD (0, 0, 0))

variable [Field F]

def station (r : (A.record Y k).obj) (j : B k) : Station F (A.spanBits Y) :=
  let t := (r.2 j).1
  if t.1 then
    if j = 0 then (Station.ofPattern (Y.scheme.decode r.1) 0).enlarge (A.inner Y)
    else (Station.ofPattern (A.decode t.2.1) t.2.2).enlarge (A.outer Y)
  else Station.blank

def pattern (r : (A.record Y k).obj) : Pattern F Y.scheme.d k (A.spanBits Y) where
  width j := (A.station Y k r j).width
  direction j l := ((r.2 j).2 l).1
  peer j l :=
    let p := (r.2 j).2 l
    if p.2.1 ∧ 0 < (A.station Y k r j).width l then some p.2.2 else none
  value j x := (A.station Y k r j).value (fun p => x p.1 p.2)

abbrev transport : Attachment Y where
  k := k
  e := A.spanBits Y
  ℓ := (A.record Y k).width
  decode := A.pattern Y k ∘ (A.record Y k).serial.symm
  live i j := (((A.record Y k).serial.symm i).2 j).1.1
  charge i j :=
    let t := (((A.record Y k).serial.symm i).2 j).1
    if j ≠ 0 ∧ t.1 then A.charge t.2.1 t.2.2 else 0
  coreSpan := A.inner Y

namespace Relocation
variable {A Y k} (R : A.Relocation Y k) (r : A.format.obj) (s : Y.format.obj)
    (active : B Y.scheme.m → B Y.scheme.h → Bool) (links : A.Links Y k)

def origin (j : Place Y k) : A.member.obj :=
  if j.2.2 = 0 then (active j.1 j.2.1, 0, 0) else
    (R.kept r j).elim (false, 0, 0) (fun v => (true, r.2 v.1 v.2.1, v.2.2))

def localRecord (i : B Y.scheme.m) (t : B Y.scheme.h) : (A.record Y k).obj :=
  ((s.1 i).2 t, fun j => (R.origin r active (i, t, j), fun l => A.point Y k (links ((i, t, j), l))))

def write : (A.transport Y k).format.obj :=
  (s, fun i t => (A.record Y k).serial (R.localRecord r s active links i t))

local notation "U" => A.transport Y k
local notation "w" => R.write r s active links
local notation "out" => rows U w

theorem shape (j : Place Y k) :
    Station.ofPattern ((U).scheme.pattern out j) j.2.2 =
      A.station Y k (R.localRecord r s active links j.1 j.2.1) j.2.2 := by
  change Station.ofPattern (A.pattern Y k ((A.record Y k).serial.symm ((A.record Y k).serial _))) _ = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem live_at (j : Place Y k) :
    (U).live ((w).2 j.1 j.2.1) j.2.2 = (R.origin r active j).1 := by
  simp only [transport, write, Equiv.symm_apply_apply]
  rfl

theorem direction_at (j : (U).scheme.Span) : (U).scheme.direction out j = (links j).1 := by
  simp only [Scheme.direction, Scheme.pattern, scheme, rows, transport, write, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

def resolve (j : Place Y k) (p : (A.endpoint Y k).obj) : (U).scheme.Span :=
  ((Y.nav s j.1 p.1, j.2.1, p.2.1), p.2.2)

theorem peer_at (j : (U).scheme.Span) : (U).scheme.peer out j =
    if 0 < (U).scheme.width out j then (links j).2.map (resolve s j.1) else none := by
  simp only [Scheme.peer, Scheme.width, Scheme.pattern, scheme, rows, transport, write, Function.comp_apply, Equiv.symm_apply_apply]
  let u := A.station Y k (R.localRecord r s active links j.1.1 j.1.2.1) j.1.2.2
  change (if (links j).2.isSome ∧ 0 < u.width j.2 then some ((links j).2.getD (0, 0, 0)) else none).map
    (resolve s j.1) = if 0 < u.width j.2 then (links j).2.map (resolve s j.1) else none
  cases (links j).2 <;> by_cases h : 0 < u.width j.2 <;> simp [h]

end Relocation
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-!
# Finding the new peer of a tether

A core exterior span points to its previous core span. A frozen
span points to its previous station and keeps its span number.
Compare these names to the old peer name over the new neighbor list.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring Packing BatchDescent
open scoped Classical

variable {F : Type} {D Y : Template F} (A : Attachment D) {k m : ℕ}

def fromCore (j : D.scheme.Span) : A.scheme.Span :=
  ((j.1.1, j.1.2.1, 0), A.coreSpan j.2)

namespace Relocation
variable [Field F] {A} (R : A.Relocation Y k) (r : A.format.obj) (s : Y.format.obj)
    (M : Trail.Move D.scheme Y.scheme m)

local notation "U" => A.transport Y k
local notation "Sp" => Scheme.Span (scheme U)

def previous (j : Sp) : Option A.scheme.Span :=
  if j.1.2.2 = 0 then
    Function.extend (A.inner Y) (fun t => (M.previous ((j.1.1, j.1.2.1, 0), t)).map A.fromCore)
      (fun _ => none) j.2
  else Function.extend (A.outer Y) (fun t => (R.kept r j.1).map (fun z => (z, t))) (fun _ => none) j.2

def seek {X : Type} (test : X → Bool) : Option X :=
  if h : ∃ i, test i = true then some h.choose else none

def internal (j : Sp) : Bool × Option (A.endpoint Y k).obj :=
  let p := Y.scheme.decode ((s.1 j.1.1).2 j.1.2.1)
  Function.extend (A.inner Y) (fun t =>
    (p.direction 0 t, (p.peer 0 t).map (fun x => (x.1, 0, A.inner Y x.2.2)))) (fun _ => (false, none)) j.2

def links : A.Links Y k := fun j =>
  match R.previous r M j with
  | none => internal s j
  | some w => (A.scheme.direction (A.rows r) w, (A.scheme.peer (A.rows r) w).bind fun v =>
      seek (fun i => decide (R.previous r M (resolve s j.1 i) = some v)))

theorem previous_core (j : Y.scheme.Span) (h : j.1.2.2 = 0) :
    R.previous r M ((U).fromCore j) = (M.previous j).map A.fromCore := by
  rcases j with ⟨⟨x, y, z⟩, t⟩
  change z = 0 at h
  subst z
  simp only [previous, fromCore, ↓reduceIte, transport, (A.inner Y).injective.extend_apply]

theorem previous_frozen (j : Place Y k) (t : B A.e) (h : j.2.2 ≠ 0) :
    R.previous r M (j, A.outer Y t) = (R.kept r j).map (fun z => (z, t)) := by
  unfold previous
  rw [if_neg h, (A.outer Y).injective.extend_apply]

theorem native (j : Y.scheme.Span) (hz : j.1.2.2 = 0) (he : M.previous j = none) :
    let p := (U).fromCore j
    (R.links r s M p).1 = Y.scheme.direction s.1 j ∧
      (R.links r s M p).2.map (resolve s p.1) = (Y.scheme.peer s.1 j).map (U).fromCore := by
  intro p
  have hp : R.previous r M p = none := by rw [show p = (U).fromCore j from rfl, previous_core _ _ _ _ hz, he]; rfl
  simp only [links, hp, internal]
  rcases j with ⟨⟨x, y, z⟩, t⟩
  change z = 0 at hz
  subst z
  simp only [p, fromCore, transport, (A.inner Y).injective.extend_apply, Scheme.direction, Scheme.pattern, Scheme.peer]
  cases (Y.scheme.decode ((s.1 x).2 y)).peer 0 t <;> exact ⟨True.intro, rfl⟩

theorem detached {j : Sp} {w : A.scheme.Span} (hj : R.previous r M j = some w)
    (he : A.scheme.peer (A.rows r) w = none) :
    R.links r s M j = (A.scheme.direction (A.rows r) w, none) := by
  simp only [links, hj, he, Option.bind_none]

theorem linked {j l : Sp} {w v : A.scheme.Span} (hj : R.previous r M j = some w)
    (he : A.scheme.peer (A.rows r) w = some v)
    (hl : ∀ x, R.previous r M x = some v ↔ x = l)
    (reach : ∃ i, resolve s j.1 i = l) :
    (R.links r s M j).1 = A.scheme.direction (A.rows r) w ∧
      (R.links r s M j).2.map (resolve s j.1) = some l := by
  simp only [links, hj, he, Option.bind_some, true_and]
  have hit : ∃ i, decide (R.previous r M (resolve s j.1 i) = some v) = true := by
    simpa only [decide_eq_true_eq, hl] using reach
  rw [seek, dif_pos hit, Option.map_some]
  exact congrArg some ((hl _).mp (of_decide_eq_true hit.choose_spec))

end Relocation
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Occupied station slots in a moved attachment -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {D Y : Template F} {A : Attachment D} {k : ℕ}
  {x y a b : Wire} {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} (p : Y.Encodes s H) (slot : T → B k)

def WriteActive (live : B Y.scheme.m → B Y.scheme.h → Bool) : Prop :=
  ∀ i j, live i j = true ↔ (i, j, 0) ∈ Set.range p.post.vertex

def core (i : H.diagram.V) : Place Y k := (p.post.host (H.units.place i).1, p.post.block (H.units.place i).2, 0)
def frozen (t : T) : Place Y k := (p.post.host (H.park t).1, p.post.block (H.park t).2, slot t)

namespace Moves
variable {p slot} (h : R.Moves q p slot)

include h in
theorem kept_at (t : T) : R.kept r (frozen p slot t) = some (q.pres.vertex (.inr t)) :=
  (R.kept_iff q p slot h _ t).mpr rfl

def vertex : (Z.attach H.diagram).V ↪ Place Y k where
  toFun := Sum.elim (core p) (frozen p slot)
  inj' := by
    rintro (i|t) (j|w) he
    · have hi := congrArg (fun x : Place Y k => (x.1, x.2.1, (0 : B Y.scheme.k))) he
      exact congrArg Sum.inl (p.post.vertex.injective ((p.post.vertex_eq i).trans (hi.trans (p.post.vertex_eq j).symm)))
    · exact (h.positive w (congrArg (fun x => x.2.2) he).symm).elim
    · exact (h.positive t (congrArg (fun x => x.2.2) he)).elim
    · exact congrArg Sum.inr (Sum.inr.inj (q.pres.vertex.injective (Option.some.inj
        ((h.kept_at t).symm.trans ((congrArg (R.kept r) he).trans (h.kept_at w))))))

variable {live : B Y.scheme.m → B Y.scheme.h → Bool} (ok : WriteActive p live)
  (links : A.Links Y k)

include ok in
theorem core_origin (i : H.diagram.V) : R.origin r live (h.vertex (.inl i)) = (true, 0, 0) := by
  have he := (ok _ _).mpr ⟨i, p.post.vertex_eq i⟩
  change R.origin r live (core p i) = _
  simp only [origin, core, ↓reduceIte, he]

theorem frozen_origin (t : T) :
    R.origin r live (h.vertex (.inr t)) =
      (true, r.2 (q.pres.vertex (.inr t)).1 (q.pres.vertex (.inr t)).2.1, (q.pres.vertex (.inr t)).2.2) := by
  change R.origin r live (frozen p slot t) = _
  rw [origin, if_neg (show (frozen p slot t).2.2 ≠ 0 from h.positive t), h.kept_at]
  rfl

include ok in
theorem in_range (j : Place Y k) : (R.origin r live j).1 = true ↔ j ∈ Set.range h.vertex := by
  constructor
  · intro hj
    by_cases hz : j.2.2 = 0
    · rw [origin, if_pos hz] at hj
      obtain ⟨i, hi⟩ := (ok _ _).mp hj
      rw [p.post.vertex_eq] at hi
      have hi₁ := congrArg Prod.fst hi
      have hi₂ := congrArg (fun x => x.2.1) hi
      exact ⟨.inl i, Prod.ext hi₁ (Prod.ext hi₂ hz.symm)⟩
    · rw [origin, if_neg hz] at hj
      cases he : R.kept r j with
      | none => rw [he] at hj; cases hj
      | some z =>
        obtain ⟨t, rfl⟩ := R.active q j z he
        exact ⟨.inr t, ((R.kept_iff q p slot h j t).mp he).symm⟩
  · rintro ⟨i|t, rfl⟩
    · rw [h.core_origin ok]
    · rw [h.frozen_origin]

include h in
theorem charge (t : T) : (A.transport Y k).charge ((R.write r s live links).2
    (p.post.host (H.park t).1) (p.post.block (H.park t).2)) (slot t) = L.charge t := by
  simp only [transport, write, Equiv.symm_apply_apply, localRecord]
  have he := h.frozen_origin (live := live) t
  rw [q.frozen] at he
  change R.origin r live (_, _, _) = _ at he
  rw [he, if_pos ⟨h.positive t, rfl⟩]
  exact q.charge t

end Moves
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation
end

/-!
# Short queries for the old attachment records

Each new core span and each candidate frozen station reads at most
one old label. A host index on a query refers to a shared list of
sources, including the parent itself.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring Packing BatchDescent
open scoped Classical

variable {F : Type} {D Y : Template F} (A : Attachment D) (Y : Template F) (k p : ℕ)

abbrev depth := max Y.scheme.e k + 1
abbrev Item := B Y.scheme.e ⊕ B k

def request : Item Y k ↪ B (depth Y k) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_sum, Fintype.card_fin, depth, pow_succ]
    rw [Nat.mul_two]
    exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (le_max_left ..))
      (Nat.pow_le_pow_right (by decide) (le_max_right ..))))

abbrev orders := Format.pair (.vec Y.scheme.e (Trail.pointer D.scheme p)) (.vec k A.pointer)
abbrev ticket := Format.pair (.addr Y.scheme.ℓ) (.pair .bit (A.orders Y k p))
abbrev ask := Format.vec (depth Y k) (.pair (.addr p) (.addr D.scheme.h))
abbrev bundle := (A.ticket Y k p).pair (.vec (depth Y k) (.addr A.ℓ))

variable {Y k p}

def question (self : B p) (x : (A.ticket Y k p).obj) : (ask (D := D) Y k p).obj :=
  Function.extend (request Y k) (Sum.elim
    (fun i => ((x.2.2.1 i).2.1, (x.2.2.1 i).2.2.1))
    (fun j => (self, (x.2.2.2 j).2.1))) (fun _ => (self, 0))

variable {A}

structure Query (A : Attachment D) (Y : Template F) (k p : ℕ) where
  R : A.Relocation Y k
  M : Trail.Move D.scheme Y.scheme p
  old : A.format.obj
  fresh : Y.format.obj
  active : B Y.scheme.m → B Y.scheme.h → Bool

namespace Query
variable (q : Query A Y k p) (self : B p) (i : B Y.scheme.m) (j : B Y.scheme.h)

def ticketAt : (A.ticket Y k p).obj :=
  ((q.fresh.1 i).2 j, q.active i j, q.M.commands i j 0, q.R.flags i j)

def received : (A.bundle Y k p).obj :=
  (q.ticketAt i j, fun a =>
    let b := A.question self (q.ticketAt i j) a
    q.old.2 (q.M.nav i b.1) b.2)

theorem answer_core (l : B Y.scheme.e) (w : B p × Trail.Stub D.scheme)
    (hw : q.M.read ((i, j, 0), l) = some w) :
    (q.received self i j).2 (request Y k (.inl l)) = q.old.2 (q.M.nav i w.1) w.2.1 := by
  simp only [received, question, (request Y k).injective.extend_apply, Sum.elim_inl, ticketAt, Trail.Move.commands, hw]
  rfl

theorem answer_slot (hl : q.M.nav i self = q.R.parent i) (l : B k) (w : B D.scheme.h × B A.k)
    (hw : q.R.prev i j l = some w) :
    (q.received self i j).2 (request Y k (.inr l)) = q.old.2 (q.R.parent i) w.1 := by
  simp only [received, question, (request Y k).injective.extend_apply, Sum.elim_inr, ticketAt, Relocation.flags, hw, hl]
  rfl

end Query
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Pin bijections for the retained border and the new core -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring Packing
open scoped Classical

def atVertex {F : Type} (S : Scheme F) (s : S.format.obj) (i : S.Vtx) :=
  Station.ofPattern (S.pattern s i) i.2.2

namespace Relocation.Moves
variable {F T : Type} [Field F] [Fintype T] {D Y : Template F} {A : Attachment D} {k : ℕ}
  {x y a b : Wire} {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}
  (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) (links : A.Links Y k)

local notation "W" => scheme (A.transport Y k)
local notation "out" => rows (A.transport Y k) (R.write r s live links)

include ok in
theorem core_shape (i : H.diagram.V) :
    atVertex W out (h.vertex (.inl i)) =
      (atVertex Y.scheme s.1 (p.post.vertex i)).enlarge (A.inner Y) := by
  unfold atVertex
  rw [R.shape, p.post.vertex_eq]
  simp only [station, localRecord, Prod.mk.eta, h.core_origin ok, ↓reduceIte]
  rfl

theorem outer_shape (i : T) :
    atVertex W out (h.vertex (.inr i)) =
      (atVertex A.scheme (A.rows r) (q.pres.vertex (.inr i))).enlarge (A.outer Y) := by
  unfold atVertex
  rw [R.shape]
  have hi : (h.vertex (.inr i)).2.2 ≠ 0 := h.positive i
  simp only [station, localRecord, Prod.mk.eta, h.frozen_origin, if_neg hi, ↓reduceIte]
  rfl

include ok in
theorem blank_shape (j : Place Y k) (hj : j ∉ Set.range h.vertex) :
    atVertex W out j = Station.blank := by
  unfold atVertex
  rw [R.shape]
  have hf := mt (h.in_range ok j).mp hj
  simp only [station, localRecord, Prod.mk.eta, if_neg hf]

def seating : (W).Seating out (Z.attach H.diagram) where
  vertex := h.vertex
  pin
    | .inl i => (p.post.pin i).trans (Station.ports (h.core_shape ok links i))
    | .inr i => (q.pres.pin (.inr i)).trans (Station.ports (h.outer_shape links i))
  cover j := by
    by_contra! he
    have ht := h.blank_shape ok links j.1.1 (by rintro ⟨a, ha⟩; exact he a ha)
    have hw : (W).width out j.1 = 0 := congrArg (fun c => c.width j.1.2) ht
    exact Fin.elim0 (j.2.cast hw)
  sample := by
    rintro (v|t) q'
    · exact (Station.eval_at (h.core_shape ok links v) q').trans (p.post.sample v _)
    · exact (Station.eval_at (h.outer_shape links t) q').trans (q.pres.sample (.inr t) _)
  vacant j hj := by
    change ∀ t, (atVertex W out j).value t = 1
    rw [h.blank_shape ok links j hj]
    exact fun _ => rfl

theorem core_pin (i : H.diagram.V) (j : H.diagram.Port i) :
    ((h.seating ok links).pin (.inl i) j).1 = A.inner Y (p.post.pin i j).1 ∧
    ((h.seating ok links).pin (.inl i) j).2.val = (p.post.pin i j).2.val :=
  Station.ports_at (h.core_shape ok links i) (p.post.pin i j)

theorem outer_pin (i : T) (j : (Z.attach G.diagram).Port (.inr i)) :
    ((h.seating ok links).pin (.inr i) j).1 = A.outer Y (q.pres.pin (.inr i) j).1 ∧
    ((h.seating ok links).pin (.inr i) j).2.val = (q.pres.pin (.inr i) j).2.val :=
  Station.ports_at (h.outer_shape links i) (q.pres.pin (.inr i) j)

end Relocation.Moves
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Following the ordered bits from both sides of an attachment -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Coloring Packing
open scoped Classical

variable {F T : Type} [Fintype T] {x y a b : Wire}

namespace Packing.Border
variable (Z : Border F T a b x y) (G : Diagram F x y)

def coreEnd : G.End → (Z.attach G).End
  | .inl (.inl i) => .inl (.inr (.inr (.inl i)))
  | .inr (.inl i) => .inr (.inr (.inr (.inr i)))
  | .inl (.inr e) => .inl (.inr (.inl e))
  | .inr (.inr e) => .inr (.inr (.inl e))

theorem core_port (i : G.V) (j : G.Port i) :
    Z.coreEnd G (G.portEquiv ⟨i, j⟩) = (Z.attach G).portEquiv ⟨.inl i, j⟩ := by
  rcases j with j|j
  · change Z.coreEnd G (.inl (G.src ⟨i, j⟩)) = .inl (merge _ _ _ _ (.inl (G.src ⟨i, j⟩)))
    cases G.src ⟨i, j⟩ <;> rfl
  · change Z.coreEnd G (.inr (G.dst ⟨i, j⟩)) =
      .inr (Sum.map id (Sum.map id Sum.swap) (merge _ _ _ _ (.inl (G.dst ⟨i, j⟩))))
    cases G.dst ⟨i, j⟩ <;> rfl

abbrev Ends (a b x y : Wire) := (slots a ⊕ slots y) ⊕ (slots b ⊕ slots x)

def outerEnd : Ends a b x y → (Z.attach G).End
  | .inl (.inl i) => .inl (.inl i)
  | .inr (.inl i) => .inr (.inl i)
  | .inl (.inr i) => .inl (.inr (.inr (.inr i)))
  | .inr (.inr i) => .inr (.inr (.inr (.inl i)))

def ports : (Σ i, Transcript.Ports (Z.table i)) ≃ Ends a b x y :=
  (Equiv.sigmaSumDistrib _ _).trans (Z.src.sumCongr Z.dst)

def owner (i : Ends a b x y) := (Z.ports.symm i).1

theorem outer_port (i : T) (j : Transcript.Ports (Z.table i)) :
    Z.outerEnd G (Z.ports ⟨i, j⟩) = (Z.attach G).portEquiv ⟨.inr i, j⟩ := by
  rcases j with j|j
  · change Z.outerEnd G (.inl (Z.src ⟨i, j⟩)) = .inl (merge _ _ _ _ (.inr (Z.src ⟨i, j⟩)))
    cases Z.src ⟨i, j⟩ <;> rfl
  · change Z.outerEnd G (.inr (Z.dst ⟨i, j⟩)) =
      .inr (Sum.map id (Sum.map id Sum.swap) (merge _ _ _ _ (.inr (Z.dst ⟨i, j⟩))))
    cases Z.dst ⟨i, j⟩ <;> rfl

def other : slots x ⊕ slots y → Ends a b x y
  | .inl i => .inr (.inr i)
  | .inr i => .inl (.inr i)

omit [Fintype T] in
theorem owner_other (i : slots x ⊕ slots y) : Z.owner (other i) = Z.tensor i := by cases i <;> rfl

end Packing.Border

namespace Assembly.Attachment
variable [Field F] {D Y : Template F} {A : Attachment D} {k : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} (q : A.Encloses r G Z) {p : Y.Encodes s H} {slot : T → B k}

theorem Encloses.core_end (i : G.diagram.End) :
    let e := q.pres.toSeating.ends (Z.coreEnd G.diagram i)
    let f := q.core.post.toSeating.ends i
    e.1 = A.fromCore f.1 ∧ e.2.val = f.2.val := by
  obtain ⟨⟨w, j⟩, rfl⟩ := G.diagram.portEquiv.surjective i
  erw [Z.core_port, q.pres.toSeating.ends_at, q.core.post.toSeating.ends_at]
  have hv := q.internal w
  have hp := q.core.post.vertex_eq w
  exact ⟨Prod.ext (hv.trans (congrArg (fun z => (z.1, z.2.1, (0 : B A.k))) hp.symm))
    (q.ordered w j).1, (q.ordered w j).2⟩

theorem Encloses.outer_end (i : Border.Ends a b x y) :
    (q.pres.toSeating.ends (Z.outerEnd G.diagram i)).1.1 = q.pres.vertex (.inr (Z.owner i)) := by
  obtain ⟨⟨w, j⟩, rfl⟩ := Z.ports.surjective i
  erw [Z.outer_port, q.pres.toSeating.ends_at, Border.owner, Equiv.symm_apply_apply]
  rfl

namespace Relocation.Moves
variable {q} (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) (links : A.Links Y k)

theorem core_end (i : H.diagram.End) :
    let e := (h.seating ok links).ends (Z.coreEnd H.diagram i)
    let f := p.post.toSeating.ends i
    e.1 = (A.transport Y k).fromCore f.1 ∧ e.2.val = f.2.val := by
  obtain ⟨⟨w, j⟩, rfl⟩ := H.diagram.portEquiv.surjective i
  erw [Z.core_port, (h.seating ok links).ends_at, p.post.toSeating.ends_at]
  have hv := congrArg (fun z => (z.1, z.2.1, (0 : B k))) (p.post.vertex_eq w).symm
  exact ⟨Prod.ext hv (h.core_pin ok links w j).1, (h.core_pin ok links w j).2⟩

theorem outer_end (i : Border.Ends a b x y) :
    let e := (h.seating ok links).ends (Z.outerEnd H.diagram i)
    let f := q.pres.toSeating.ends (Z.outerEnd G.diagram i)
    e.1 = (frozen p slot (Z.owner i), A.outer Y f.1.2) ∧ e.2.val = f.2.val := by
  obtain ⟨⟨w, j⟩, rfl⟩ := Z.ports.surjective i
  erw [Z.outer_port, Z.outer_port, (h.seating ok links).ends_at, q.pres.toSeating.ends_at, Border.owner, Equiv.symm_apply_apply]
  exact ⟨Prod.ext rfl (h.outer_pin ok links w j).1, (h.outer_pin ok links w j).2⟩

end Relocation.Moves
end Assembly.Attachment
end OAI.LinearAlgebra.MatrixExponent
end


