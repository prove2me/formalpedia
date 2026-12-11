-- Prove2me | Definitions.hex_e9.hex_e8.Def_SQChunk070e
-- name    : SQChunk070e
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:17:38.16686+00:00
-- url     : https://prove2.me/theorems/e9e8ac1e-f348-50ad-bfbf-8c740466446b
-- title:
--   SQChunk070e
-- statement:
--   SQChunk070e is a chunk in the square-exponent development, the 070 successor importing only the published Def_SQChunk069e module. It develops the next stage of the sphere and print traces argument, carrying the two exterior lists to a frozen collector within the same block of a child of the old host.

import Definitions.hex_a6.hex_b3.Def_SQChunk069e
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Sphere.Panel.Terminal -/

/-!
# Carrying the two exterior lists to a frozen collector

Concentration moves the exterior of each input station as two
ordered lists, within the same block of a child of the old host.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Payload
open Assembly Coloring Packing
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {G H : Diagram F x y}
  {S U : Scheme F} {r : S.format.obj} {t : U.format.obj}
  (p : S.Presentation r G) (q : U.Presentation t H) {z : ℕ}
  (child : B U.m ≃ B S.m × B z) (outer : Bool ↪ B U.e)

structure Carrier (v : G.V) (w : H.V) : Prop where
  parent : (child (q.vertex w).1).1 = (p.vertex v).1
  block : (q.vertex w).2.1.val = (p.vertex v).2.1.val
  seat : (q.vertex w).2.2 = 0
  left : ∀ j : Fin (G.extLeft v).length, let a := (q.boundary (.inl ((G.extLeft v).get j))).val
    a.1 = (q.vertex w, outer false) ∧ a.2.val = j.val
  right : ∀ j : Fin (G.extRight v).length, let a := (q.boundary (.inr ((G.extRight v).get j))).val
    a.1 = (q.vertex w, outer true) ∧ a.2.val = j.val

def Retains := ∀ i : slots x ⊕ slots y, ∃ w, Carrier p q child outer (portEnd G i) w

theorem owner (i : slots x ⊕ slots y) : (p.boundary i).val.1.1 = p.vertex (portEnd G i) := by
  cases i <;> exact p.end_station _

variable {p q child outer} {v : G.V} {w : H.V}

theorem Carrier.owns (c : Carrier p q child outer v w) (i : slots x ⊕ slots y) (h : portEnd G i = v) :
    (q.boundary i).val.1 = (q.vertex w, outer i.isRight) := by
  cases i with
  | inl i =>
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ((G.mem_extLeft v i).mpr h)
    exact (c.left _).1
  | inr i =>
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ((G.mem_extRight v i).mpr h)
    exact (c.right _).1

namespace Retains
variable (f : Retains p q child outer)
include f

theorem parent (i : slots x ⊕ slots y) :
    (child (q.boundary i).val.1.1.1).1 = (p.boundary i).val.1.1.1 := by
  obtain ⟨w, c⟩ := f i
  rw [c.owns i rfl, owner]
  exact c.parent

theorem load_le (i : B U.m) : U.load t i ≤ S.load r (child i).1 := by
  let e := q.boundary.symm.trans p.boundary
  have he (j : U.exposed t) : S.owner r (e j) = (child (U.owner t j)).1 := by
    obtain ⟨s, rfl⟩ := q.boundary.surjective j
    rw [show e (q.boundary s) = p.boundary s by simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]]
    exact (f.parent s).symm
  let g (x : U.fiber t i) : S.fiber r (child i).1 := ⟨e x.val, by rw [he, x.property]⟩
  exact Fintype.card_le_of_injective g fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))

theorem fits {k V : ℕ} (h : S.Fits r V k) : U.Fits t (2 ^ U.m + wd x + wd y) k :=
  q.fits le_rfl (fun i => (f.load_le i).trans (h.2 _))

end Retains
end OAI.LinearAlgebra.MatrixExponent.Sphere.Payload
end

/-! # The initial tile as a function of the occupied cell's ordered ports -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere Surface Surface.Local Routing.Private SphereScale
open scoped Classical
variable {F K A B : Type} [Field F] [Field K] [Algebra K F]
  {x y : Wire} {q h ℓ D T b d g m : ℕ} {W : ℝ}

def seamName (color : ℕ → Fin q) (k : ℕ) := (color k.unpair.1, color k.unpair.2)

namespace Seed

private def drawRow (s : Seed F) (names : ℕ → A) (n i : ℕ) (pos : F) (e : ℕ) :
    Entry F (d * b) d B A :=
  let row := s.rows.getD i (0, ⟨⟨.unit, .unit, fun _ _ => 0⟩, false, []⟩)
  ⟨pos, e, 0, if row.2.mobile then .active 0 else .collector,
    if row.2.mobile then none else some (names row.1), [],
    row.2.label (d * b) d n (Nat.pair s.color row.1)⟩

private def draw (s : Seed F) (p : Pattern K D g (probes ℓ D)) (hK : Ready K ℓ D g m b d)
    (name : ℕ → A) (color : ℕ → Fin q) (stamp : B) (shape : Shape (probes ℓ D) b d) :
    Tile F (d * b) d q B A :=
  let u := p.template F (d * b)
  let w := p.patch (F := F) hK
  let head : Entry F (d * b) d B A :=
    ⟨w.pos (.inr none), 0, 0, .collector, none, [stamp], auxLabel w.program shape none⟩
  let aux : Fin (probes ℓ D) → Entry F (d * b) d B A := fun j =>
    ⟨w.pos (.inr (some j)), (shape.1 j).val, (shape.2 j).val, .residue, none, [stamp], auxLabel w.program shape (some j)⟩
  let rows := List.ofFn fun i : Fin u.stations =>
    s.drawRow name (probes ℓ D) i.val (w.pos (.inl (u.old i))) (u.level (u.old i))
  let ports := List.ofFn fun i : Fin u.ports =>
    (seamName color ((s.ordered (d * b)).getD i.val 0), w.pos (.inl (u.edge i)), u.level (u.edge i))
  ⟨⟨head :: (List.ofFn aux ++ rows), ports, {stamp}⟩, {(stamp, .inl w.program.labels)}⟩

/-- Every quantity used to construct the tile is local. The default
on malformed data is irrelevant to the contraction. -/
def tile (s : Seed F) (hK : Ready K ℓ D g m b d)
    (name : ℕ → A) (color : ℕ → Fin q) (stamp : B) (shape : Shape (probes ℓ D) b d) :
    Tile F (d * b) d q B A :=
  if h : ∃ p : Pattern K D g (probes ℓ D), s.Identifies (d * b) p then
    s.draw h.choose hK name color stamp shape
  else ⟨⟨[], [], ∅⟩, ∅⟩

end Seed

variable (P : Input F x y h D T (d * b) g W) (sc : Scales g ℓ D T m b d) (hK : Ready K ℓ D g m b d)
  (H : P.LocalRanks) (name : ℕ → A) (color : ℕ → Fin q) (stamp : P.Occupied → B)
  (shape : P.Occupied → Shape (probes ℓ D) b d) (c : P.Occupied)
include H

private theorem row_eq (i : Fin (P.grid.stations c).card) :
    let p := P.kit sc hK
    let a := Template.originalAt p P.tag c i
    (P.seed c).drawRow (B := B) name (probes ℓ D) i.val a.pos a.a =
      P.initialCopy p (P.maxPackets sc) (name ∘ P.stationRank) c i := by
  intro p a
  let v := P.grid.label c i
  have key : Nat.pair (P.seed c).color (P.stationRank v) = P.nodeRank v := by
    have h := congrArg (fun c : P.Occupied => c.val.1) (P.grid.label_cell c i)
    unfold nodeRank
    exact congrArg (fun x => Nat.pair (P.hostRank x) _) h.symm
  have hrow (w) : (P.seed c).rows.getD i.val w = P.entry v := by
    simp [seed, List.getD_eq_getElem?_getD, v]
  unfold Seed.drawRow
  rw [hrow]
  simp only [entry, key, P.inspect_label H sc.Rpos (P.maxPackets sc)]
  have hr : a.label = P.tag (n := probes ℓ D) c (.inl v) := rfl
  change _ = (⟨a.pos, a.a, 0, a.label.role, a.label.name.map _, [], _⟩ : Entry F (d * b) d B A)
  rw [hr]
  by_cases h : P.mobile v <;> simp [inspect, tag, h, v]

def initialTile : Tile F (d * b) d q B A :=
  let p := P.kit sc hK
  let row := P.originRecord p (P.maxPackets sc) (name ∘ P.stationRank) stamp shape
  ⟨row.body (seamName color ∘ P.grid.seamRank) c, {(stamp c, .inl (p c).program.labels)}⟩

theorem initial_tile :
    (P.seed c).tile hK name color (stamp c) (shape c) = P.initialTile sc hK name color stamp shape c := by
  let p := P.kit sc hK
  let u := P.grid.template K P.weight c
  let a := P.planAt sc K c
  have ha := P.seed_identifies (K := K) sc H c
  have he : ∃ q : Pattern K D g (probes ℓ D), (P.seed c).Identifies (d * b) q := ⟨a, ha⟩
  rw [Seed.tile, dif_pos he, he.choose_spec.unique ha]
  have rows (i : Fin (P.grid.stations c).card) :
      (P.seed c).drawRow (B := B) name (probes ℓ D) i.val ((p c).pos (.inl (u.old i))) (u.level (u.old i)) =
      P.initialCopy p (P.maxPackets sc) (name ∘ P.stationRank) c i := P.row_eq sc hK H name c i
  have ports (i : Fin (P.grid.ports c).card) :
      (seamName color (((P.seed c).ordered (d * b)).getD i.val 0), (p c).pos (.inl (u.edge i)), u.level (u.edge i)) =
      (seamName color (P.grid.seamRank (P.grid.seam c i)), (p c).pos (.inl (u.edge i)), P.grid.energy (d * b) (P.grid.seam c i)) := by
    rw [P.ordered_seams H sc.Rpos, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]
    change (_, _, (d * b) * (8 * (P.grid.mark c (Fin.natAdd _ i)).card ^ 2)) = _
    rw [Grid.mark_seam]
    rfl
  dsimp only [Seed.draw, initialTile, Record.body, originRecord]
  congr 2
  · change P.initialAux p stamp shape c none :: (List.ofFn (fun i => P.initialAux p stamp shape c (some i)) ++
      List.ofFn (fun i : Fin (P.grid.stations c).card => (P.seed c).drawRow name (probes ℓ D) i.val
        ((p c).pos (.inl (u.old i))) (u.level (u.old i)))) = _
    rw [funext rows]
  · change List.ofFn (fun i : Fin (P.grid.ports c).card =>
      (seamName color (((P.seed c).ordered (d * b)).getD i.val 0), (p c).pos (.inl (u.edge i)), u.level (u.edge i))) =
      (List.ofFn (fun i => (P.grid.seam c i, (p c).pos (.inl (u.edge i))))).map _
    rw [funext ports, List.map_ofFn]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-!
# Local initialization on a common host

An occurrence reads its own pattern and the patterns at its neighbors.
The mobile flags and short colors are additional local data. Vacant
slots can be detected because every actual station has positive arity.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Assembly Coloring Sphere
open scoped Classical

variable {F : Type} [Field F] {m d k e : ℕ}

/-- The route may specify arbitrarily wide bundles. It is a function
of the pattern labels, not a separate tape of individual bit addresses. -/
def localView (p : Pattern F d k e) (near : B d → Pattern F d k e) (tone : B d → ℕ)
    (mobile : B k → Bool) (j : B k) : StationView F :=
  ⟨p.orderedTable j, mobile j, Scheme.Presentation.route p j near (fun i j => Nat.pair (tone i) j.val)⟩

def localSeed (p : Pattern F d k e) (color : ℕ) (near : B d → Pattern F d k e) (tone : B d → ℕ)
    (mobile : B k → Bool) : Seed F :=
  arrange color ((univ.filter fun j => Nonempty (p.Pin j)).image fun j =>
    (j.val, localView p near tone mobile j))

variable {x y : Wire} {h D T r g : ℕ} {W : ℝ} (P : Input F x y h D T r g W)
    {S : Scheme F} {s : S.format.obj} (p : S.Presentation s P.diagram)

/-- Relation between the diagram placement and its ordered presentation. -/
structure Placed (addr : P.Occupied ↪ B S.m × B S.h) (tone : B S.m → ℕ)
    (mobile : S.Vtx → Bool) : Prop where
  standard : p.Canonical
  location : ∀ v, ((p.vertex v).1, (p.vertex v).2.1) = addr (P.grid.cell v)
  color : ∀ c, P.hostRank c.val.1 = tone (addr c).1
  name : ∀ v, P.stationRank v = (p.vertex v).2.2.val
  flag : ∀ v, decide (P.mobile v) = mobile (p.vertex v)

theorem occupied_slot (v : S.Vtx) : Nonempty (S.LocalPin s v) ↔ v ∈ Set.range p.vertex := by
  constructor
  · rintro ⟨x⟩
    exact p.cover (S.port s v x)
  · rintro ⟨i, rfl⟩
    let l := P.diagram.table i
    let j := (Transcript.positions (.pair l.1 l.2.1)).symm ⟨0, P.positive i⟩
    exact ⟨p.pin i j⟩

variable {P p} {addr : P.Occupied ↪ B S.m × B S.h} {tone : B S.m → ℕ}
  {mobile : S.Vtx → Bool} (H : P.Placed p addr tone mobile)
include H

theorem Placed.inspect (v : P.diagram.V) :
    let i := p.vertex v
    P.inspect v = localView (S.pattern s i) (fun j => S.pattern s ((s i.1).1 j, i.2.1, i.2.2))
      (fun j => tone ((s i.1).1 j)) (fun j => mobile (i.1, i.2.1, j)) i.2.2 := by
  intro i
  let f (j : S.Vtx) := Nat.pair (tone j.1) j.2.2.val
  have key : P.nodeRank = f ∘ p.vertex := by
    funext v
    unfold nodeRank
    have := H.color (P.grid.cell v)
    rw [← H.location] at this
    change P.hostRank (P.place v).1 = tone (p.vertex v).1 at this
    rw [this, H.name]; rfl
  unfold Input.inspect localView
  rw [key, (H.standard v).2 f, H.flag]
  congr 1
  exact (H.standard v).1

/-- Initial data depend only on local pattern records and short colors. -/
theorem Placed.seed_eq (hr : P.LocalRanks) (c : P.Occupied) :
    let i := addr c
    P.seed c = localSeed (S.decode ((s i.1).2 i.2)) (tone i.1)
      (fun j => S.decode ((s ((s i.1).1 j)).2 i.2)) (fun j => tone ((s i.1).1 j))
      (fun j => mobile (i.1, i.2, j)) := by
  intro i
  let A := S.decode ((s i.1).2 i.2)
  let row := localView A (fun j => S.decode ((s ((s i.1).1 j)).2 i.2))
    (fun j => tone ((s i.1).1 j)) (fun j => mobile (i.1, i.2, j))
  have e (v : P.diagram.V) (k : B S.k) (h : p.vertex v = (i.1, i.2, k)) :
      P.entry v = (k.val, row k) := by
    rw [entry, H.name, H.inspect, h]
    rfl
  have eq : (P.grid.stations c).image P.entry =
      (univ.filter fun j => Nonempty (A.Pin j)).image (fun k => (k.val, row k)) := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' : P.grid.cell v = c := by simpa [Grid.stations] using hv
      let k := (p.vertex v).2.2
      have he : p.vertex v = (i.1, i.2, k) := by
        have := H.location v
        rw [hv'] at this
        change ((p.vertex v).1, (p.vertex v).2.1) = (i.1, i.2) at this
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj this
        exact Prod.ext h₁ (Prod.ext h₂ rfl)
      exact ⟨k, (P.occupied_slot p _).mpr ⟨v, he⟩, (e v k he).symm⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨v, hv⟩ := (P.occupied_slot p (i.1, i.2, k)).mp hk
      have he : P.grid.cell v = c := by
        apply addr.injective
        rw [← H.location v, hv]
      exact ⟨v, by simp [Grid.stations, he], e v k hv⟩
  rw [P.seed_arrange hr, H.color, eq]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Putting a presented local input in canonical order -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {s : S.format.obj} {G : Diagram F x y}
  (p : S.Presentation s G) (h : p.Directed)

theorem ordered_source : (p.ordered h).source = G.source := rfl
theorem ordered_target : (p.ordered h).target = G.target := rfl
theorem ordered_portEnd : Packing.portEnd (p.ordered h) = Packing.portEnd G := rfl

theorem ordered_arity : (p.ordered h).arity = G.arity := by
  funext v
  have e := Fintype.card_congr ((p.stationPin v).trans (p.pin v).symm)
  simp only [Transcript.Ports, Fintype.card_sum, card_slots] at e
  exact e

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Assembly Coloring Sphere
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {s : S.format.obj}
  {x y : Wire} {h D T r g : ℕ} {W : ℝ} (P : Input F x y h D T r g W)
  (p : S.Presentation s P.diagram) (direct : p.Directed) (host : P.V → ℕ)

/-- Retain every port endpoint, station and host position. -/
def normalize : Input F x y h D T r g W where
  V := P.V
  diagram := p.ordered direct
  place := P.place
  adj := P.adj
  sym := P.sym
  degree := P.degree
  edge := P.edge
  loopless := P.loopless
  positive := by rw [p.ordered_arity direct]; exact P.positive
  width := P.width
  mobile := P.mobile
  ext := P.ext
  occupied := P.occupied
  immobile := P.immobile
  count := P.count
  mass := by rw [p.ordered_arity direct]; exact P.mass
  squares := by rw [p.ordered_arity direct]; exact P.squares
  ranks := some (fun v => (p.vertex v).2.2.val, host)

theorem normalize_eval : (P.normalize p direct host).diagram.eval = P.diagram.eval :=
  funext fun x => funext fun y => p.ordered_eval direct x y

theorem normalize_order : (P.normalize p direct host).diagram.PortOrder (2 ^ (S.e + 1)) :=
  p.ordered_order direct

theorem normalize_placed (addr : P.Occupied ↪ B S.m × B S.h) (tone : B S.m → ℕ)
    (mobile : S.Vtx → Bool)
    (loc : ∀ v, ((p.vertex v).1, (p.vertex v).2.1) = addr (P.grid.cell v))
    (color : ∀ c, host c.val.1 = tone (addr c).1)
    (mob : ∀ v, decide (P.mobile v) = mobile (p.vertex v)) :
    (P.normalize p direct host).Placed (p.toOrdered direct) addr tone mobile :=
  ⟨p.canonical_ordered direct, loc, color, fun _ => rfl, mob⟩

variable {P p}
theorem Placed.ranks {addr : P.Occupied ↪ B S.m × B S.h} {tone : B S.m → ℕ}
    {mobile : S.Vtx → Bool} (hp : P.Placed p addr tone mobile)
    (supplied : P.ranks.isSome) (inj : ∀ u, Set.InjOn P.hostRank (insert u (P.adj u) : Finset P.V)) :
    P.LocalRanks := by
  refine ⟨supplied, ?_, inj⟩
  intro u v h₁ h₂
  have cell : P.grid.cell u = P.grid.cell v := Subtype.ext h₁
  have eq := (hp.location u).trans ((congrArg addr cell).trans (hp.location v).symm)
  obtain ⟨ha, hb⟩ := Prod.mk.inj eq
  rw [hp.name, hp.name] at h₂
  exact p.vertex.injective (Prod.ext ha (Prod.ext hb (Fin.ext h₂)))

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # A common host chart for the initial sphere layout -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Assembly Coloring Sphere.Surface.Local
open scoped Classical

variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}
  (P : Input F x y h D T r g W) (S : Scheme F) (s : S.format.obj)

structure HostChart where
  host : P.V ↪ B S.m
  block : Packing.Cell h ↪ B S.h
  adjacent : ∀ i j, j ∈ P.adj i → i ≠ j → ∃ k, (s (host i)).1 k = host j
  reciprocal : Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) s

namespace HostChart
variable {P S s} (A : P.HostChart S s)

def coord : P.Occupied ↪ B S.m × B S.h :=
  ⟨fun c => (A.host c.val.1, A.block c.val.2), fun _ _ e =>
    Subtype.ext (Prod.ext (A.host.injective (congrArg Prod.fst e)) (A.block.injective (congrArg Prod.snd e)))⟩

def graph (_ : P.HostChart S s) (v : B S.m) := (s v).1

theorem sym : ∀ i j, A.graph i j ≠ i → ∃ k, A.graph (A.graph i j) k = i :=
  fun i j h => (A.reciprocal i j h).exists

def atlas (hr : 0 < r) : Atlas P.Occupied P.grid.Seam S.m S.d S.h where
  coord := A.coord
  graph := A.graph
  reciprocal := A.sym
  src j := j.val.1
  dst j := j.val.2
  links := Subtype.val_injective
  adjacent j := by
    obtain ⟨n, hn, hm⟩ := j.property.2
    have ne := j.property.1
    rw [← hn, ← hm] at ne ⊢
    obtain ⟨eq, hadj⟩ := P.contact hr n
    have dif : (P.place (P.grid.src n)).1 ≠ (P.place (P.grid.dst n)).1 :=
      fun he => ne (Subtype.ext (Prod.ext he eq.symm))
    exact ⟨congrArg A.block eq.symm, A.adjacent _ _ (hadj.resolve_left dif.symm) dif⟩

def tone (R : ℕ) := Neighborhood.tone A.graph R

def palette (hr : 0 < r) (R : ℕ) : Palette (A.atlas hr) R (Neighborhood.paletteSize S.d R) :=
  ⟨A.tone R, Neighborhood.tone_separates _ R A.sym⟩

def rank (R : ℕ) (v : P.V) := (A.tone R (A.host v)).val

theorem distinguishes (R : ℕ) (hR : 2 ≤ R) (v : P.V) :
    Set.InjOn (A.rank R) (insert v (P.adj v) : Finset P.V) := by
  have one (w : P.V) (h : w ∈ insert v (P.adj v)) : Neighborhood.Reach A.graph 1 (A.host v) (A.host w) := by
    by_cases e : w = v
    · subst w; exact .refl ..
    exact ⟨_, .inr (A.adjacent _ _ ((mem_insert.mp h).resolve_left e) (Ne.symm e)), rfl⟩
  intro i hi j hj he
  have two := ((one i hi).symm A.sym).join (one j hj)
  have e := two.join (Neighborhood.Reach.refl A.graph (R - 2) (A.host j))
  rw [show 1 + 1 + (R - 2) = R by omega] at e
  exact A.host.injective (Neighborhood.tone_separates _ _ A.sym _ _ e (Fin.ext he))

variable [Field F] (p : S.Presentation s P.diagram) (dir : p.Directed) (R : ℕ)

/-- Add short local ranks after putting the stations in span order. -/
def normalized := P.normalize p dir (A.rank R)

def next : (A.normalized p dir R).HostChart S s :=
  ⟨A.host, A.block, A.adjacent, A.reciprocal⟩

theorem normalized_placed (mobile : S.Vtx → Bool)
    (loc : ∀ v, ((p.vertex v).1, (p.vertex v).2.1) = A.coord (P.grid.cell v))
    (mob : ∀ v, decide (P.mobile v) = mobile (p.vertex v)) :
    (A.normalized p dir R).Placed (p.toOrdered dir) (A.next p dir R).coord (fun i => (A.tone R i).val) mobile :=
  P.normalize_placed p dir (A.rank R) A.coord _ mobile loc (fun _ => rfl) mob

theorem normalized_ranks (hR : 2 ≤ R) (mobile : S.Vtx → Bool)
    (loc : ∀ v, ((p.vertex v).1, (p.vertex v).2.1) = A.coord (P.grid.cell v))
    (mob : ∀ v, decide (P.mobile v) = mobile (p.vertex v)) : (A.normalized p dir R).LocalRanks :=
  (A.normalized_placed p dir R mobile loc mob).ranks rfl (A.distinguishes R hR)

end HostChart
end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # The initial frame of a colored, planted local concentration -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Finset Sphere Surface Surface.Local Assembly Coloring Routing.Private SphereScale
open scoped Classical

variable {F K : Type}

/-- Parameters shared across host records and all initial energy shapes. -/
abbrev design (S : Scheme F) (g ℓ D b d p l : ℕ) : Surface.Local.Design :=
  let U := D ^ 5
  let M := room ℓ D g
  let R := Neighborhood.paletteSize S.d (2 * U + 2)
  let Q := Neighborhood.paletteSize S.d (horizon U (R * M) 0)
  ⟨d * b, d, S.m, S.d, S.h, U, R, Q, M, 2 * g, SphereScale.energy ℓ D (d * b), depth ℓ D g (p ^ l) (d * b), p, l⟩

abbrev finiteName (j : ℕ) (v : ℕ) : B j := Fin.ofNat _ v

variable [Field F] [Field K] [Algebra K F] {x y : Wire} {h g ℓ D T b d p l : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W) {S : Scheme F} {z : S.format.obj}
  (A : P.HostChart S z) (sc : Scales g ℓ D T (p ^ l) b d) (hK : Ready K ℓ D g (p ^ l) b d)
  (s : P.Occupied → Shape (probes ℓ D) b d)

local notation "Cfg" => design S g ℓ D b d p l
local notation "kit" => P.kit sc hK

def scheduling := A.palette sc.Rpos (2 * (Cfg).U + 2)
def aliases := A.palette sc.Rpos (horizon (Cfg).U (Cfg).waves 0)

def bootMark (v : P.Occupied) : Stamp (Cfg).Q (Cfg).waves (Cfg).U :=
  ((P.aliases A sc).mark v, none)

def bootRecord := P.originRecord kit (P.maxPackets sc) (finiteName S.k ∘ P.stationRank)
  (P.bootMark A sc) s

def localWorld : Scenario F (B S.k) (B S.ℓ) Cfg x y where
  V := P.Occupied
  E := P.grid.Seam
  T := P.diagram.V
  X := P.Parameters kit
  J := P.Occupied
  L := P.grid.Seam
  atlas := A.atlas sc.Rpos
  π := P.scheduling A sc
  c := P.aliases A sc
  ref := P.reference kit (finiteName S.k ∘ P.stationRank)
  origin := P.plant kit s
  pos := (P.bootRecord A sc hK s).positions
  size v := (kit v).program.labels
  header j := (z j.1).2 j.2
  controls := ⟨_, _, P.plant_controls kit s⟩
  room _ reach := P.moved_room kit s sc reach
  close a b :=
    { toFun := fun f => ∑ k, f ((a, b), k)
      map_add' := by intros; simp [sum_add_distrib]
      map_smul' := by intros; simp [mul_sum] }

def start : (P.localWorld A sc hK s).At 0 := by
  have : NeZero (Cfg).Q := ⟨by unfold design Neighborhood.paletteSize; positivity⟩
  have mat := P.matches_origin kit (P.maxPackets sc) (finiteName S.k ∘ P.stationRank)
    (P.bootMark A sc) s (startName (P.aliases A sc)) (fun _ => rfl)
  refine Frame.initial (P.scheduling A sc) (P.aliases A sc) mat (fun _ => rfl)
    ?_ (P.plant_layout kit s sc.Rpos) (P.plant_valid kit s _) (P.plant_clock kit s)
  intro v
  exact ((P.moved_room kit s sc (U := D ^ 5) .refl).length v)

theorem start_sum (a : Val x) (b : Val y) :
    P.diagram.eval a b = ∑ s, (P.localWorld A sc hK s).eval (P.start A sc hK s) a b :=
  (P.eval_plant kit a b).symm

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Reading the initial wave records from the local input -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere Surface Surface.Local Assembly Coloring Routing.Private SphereScale
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h g ℓ D T b d p l : ℕ} {W : ℝ}

def live (S : Scheme F) (own : B S.ℓ) : Prop := ∃ j, Nonempty ((S.decode own).Pin j)

theorem Placed.live_iff {r : ℕ} {P : Input F x y h D T r g W}
    {S : Scheme F} {z : S.format.obj} {t : S.Presentation z P.diagram}
    {addr : P.Occupied ↪ B S.m × B S.h} {tone : B S.m → ℕ} {mobile : S.Vtx → Bool}
    (H : P.Placed t addr tone mobile) (w : B S.m × B S.h) :
    live S ((z w.1).2 w.2) ↔ w ∈ Set.range addr := by
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨v, hv⟩ := (P.occupied_slot t (w.1, w.2, j)).mp hj
    exact ⟨P.grid.cell v, by rw [← H.location v, hv]⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨v, _, hv⟩ := mem_image.mp c.property
    have he : P.grid.cell v = c := Subtype.ext hv
    rw [← he, ← H.location v]
    exact ⟨(t.vertex v).2.2, (P.occupied_slot t _).mpr ⟨v, rfl⟩⟩

variable (S : Scheme F)

local notation "Cfg" => design S g ℓ D b d p l
local notation "colorAt" => finiteName ((S.d + 1) * (2 * (Surface.Local.Design.U Cfg) + 2) + 1)

/-- The data of an occupied occurrence, using only its own pattern,
short colors, and the patterns at neighboring hosts. -/
def viewStart (hK : Ready K ℓ D g (p ^ l) b d) (own : B S.ℓ)
    (tone : Fin (Cfg).R) (keyTone : Fin (Cfg).Q) (near : B S.d → B S.ℓ)
    (colors : B S.d → Fin (Cfg).R) (mobile : B S.k → Bool)
    (shape : Shape (probes ℓ D) b d) : B S.ℓ × (Cfg).row F (B S.k) :=
  let v := localSeed (S.decode own) tone.val (fun j => S.decode (near j))
    (fun j => (colors j).val) mobile
  let stamp : Stamp (Cfg).Q (Cfg).waves (Cfg).U := (keyTone, none)
  let tile := v.tile hK (finiteName S.k) colorAt stamp shape
  (own, some (tone, keyTone, (fun i : Fin (Cfg).M => (tile.rows[i.val]?.map Entry.pos).getD 0), tile))

variable {S} (P : Input F x y h D T (d * b) g W) {z : S.format.obj}
  (A : P.HostChart S z) (sc : Scales g ℓ D T (p ^ l) b d) (hK : Ready K ℓ D g (p ^ l) b d)
  (s : P.Occupied → Shape (probes ℓ D) b d)

local notation "world" => P.localWorld A sc hK s
local notation "frame" => P.start A sc hK s
local notation "schedulingTone" => A.tone (2 * (Surface.Local.Design.U Cfg) + 2)
local notation "aliasTone" => A.tone (horizon (Surface.Local.Design.U Cfg) (Surface.Local.Design.waves Cfg) 0)

theorem start_away (w : B S.m × B S.h) (hw : w ∉ Set.range A.coord) :
    (world).stored frame w = ((z w.1).2 w.2, none) := by
  unfold Scenario.stored
  rw [Palette.records_away _ _ _ _ _ hw]
  rfl

variable {t : S.Presentation z P.diagram} {mobile : S.Vtx → Bool}
  (H : P.Placed t A.coord (fun i => (A.tone (2 * D ^ 5 + 2) i).val) mobile)
include H

private theorem edge_start :
    seamName colorAt ∘ P.grid.seamRank = (P.scheduling A sc).edge := by
  have h (v : P.Occupied) : colorAt (P.grid.cellRank v) = (P.scheduling A sc).mark v := by
    change colorAt (P.hostRank v.val.1) = schedulingTone (A.coord v).1
    rw [H.color]
    exact Fin.ext (Nat.mod_eq_of_lt (schedulingTone (A.coord v).1).isLt)
  funext j
  simp only [Function.comp_apply, Grid.seamRank, seamName, Nat.unpair_pair, h]
  rfl

theorem start_at (hr : P.LocalRanks) (c : P.Occupied) :
    let i := A.coord c
    (world).stored frame i = viewStart S hK ((z i.1).2 i.2)
      (schedulingTone i.1) (aliasTone i.1) (fun j => (z ((z i.1).1 j)).2 i.2)
      (fun j => schedulingTone ((z i.1).1 j)) (fun j => mobile (i.1, i.2, j)) (s c) := by
  intro i
  have info : (frame).info (world).size c = {(P.bootMark A sc c, .inl ((P.kit sc hK c).program.labels))} := by
    unfold Frame.info catalog
    rw [show (frame).stage.footprint c = {.inl c} from rfl, image_singleton]
    rfl
  have tile := P.initial_tile sc hK hr (finiteName S.k) colorAt (P.bootMark A sc) s c
  rw [H.seed_eq hr c, initialTile, P.edge_start A sc H] at tile
  unfold Scenario.stored
  erw [(world).π.records_at (world).c (world).pos (frame).record ((frame).info (world).size) c]
  unfold Record.tile
  rw [info]
  dsimp only [viewStart]
  erw [tile]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Exterior widths and port order at the named collectors -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Coloring Assembly Sphere
open scoped Classical

namespace Assembly.Scheme
variable {F : Type} (S : Scheme F)

/-- Width of the exposed part of a requested station and side. -/
def extWidth (own : B S.ℓ) (slot : Option (B S.k)) (b : Bool) :=
  slot.elim 0 fun j => Fintype.card {i : (S.decode own).Pin j //
    (S.decode own).peer j i.1 = none ∧ (S.decode own).direction j i.1 = b}

private abbrev Outside (r : S.format.obj) (v : S.Vtx) (b : Bool) :=
  {w : S.exposed r // w.val.1.1 = v ∧ S.direction r w.val.1 = b}

private theorem extWidth_eq (r : S.format.obj) (v : S.Vtx) (b : Bool) :
    S.extWidth ((r v.1).2 v.2.1) (some v.2.2) b = Fintype.card (S.Outside r v b) := by
  let Y := {i : S.LocalPin r v // (S.pattern r v).peer v.2.2 i.1 = none ∧
      (S.pattern r v).direction v.2.2 i.1 = b}
  let f (i : Y) : S.Outside r v b :=
    ⟨⟨S.port r v i.val, by simp [port, peer, i.property.1]⟩, rfl, i.property.2⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j he
      have h₁ : i.val.1 = j.val.1 := congrArg (fun w : S.Outside r v b => w.val.val.1.2) he
      have h₂ : i.val.2.val = j.val.2.val := congrArg (fun w : S.Outside r v b => w.val.val.2.val) he
      exact Subtype.ext (Sigma.ext h₁ ((Fin.heq_ext_iff (congrArg _ h₁)).mpr h₂))
    · rintro ⟨⟨⟨⟨u, i⟩, j⟩, he⟩, hv, hd⟩
      change u = v at hv
      subst u
      have hp : (S.pattern r v).peer v.2.2 i = none := by simpa [peer] using he
      exact ⟨⟨⟨i, j⟩, hp, hd⟩, rfl⟩
  exact Fintype.card_congr (Equiv.ofBijective f bij)

namespace Presentation
variable {S} [Field F] {x y : Wire} {G : Diagram F x y} {r : S.format.obj}
  (p : S.Presentation r G) (hd : p.Directed)
include hd

private theorem side_length {α : Type} (v : G.V) (b : Bool) (lift : α → slots x ⊕ slots y)
    (l : List α) (hi : Function.Injective lift) (side : ∀ a, (lift a).isRight = b)
    (onto : ∀ j, j.isRight = b → ∃ a, lift a = j)
    (hn : l.Nodup) (hm : ∀ a, a ∈ l ↔ Packing.portEnd G (lift a) = v) :
    l.length = Fintype.card (S.Outside r (p.vertex v) b) := by
  have dir (i : slots x ⊕ slots y) : S.direction r (p.boundary i).val.1 = i.isRight := by
    cases i <;> exact hd _
  let f (i : Fin l.length) : S.Outside r (p.vertex v) b :=
    ⟨p.boundary (lift (l.get i)), by rw [Sphere.Payload.owner, (hm _).mp (l.get_mem i)], (dir _).trans (side _)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j he
      have eq : l.get i = l.get j := hi (p.boundary.injective (congrArg Subtype.val he))
      rcases lt_trichotomy i j with lt|rfl|gt
      · exact ((List.pairwise_iff_get.mp hn) i j lt eq).elim
      · rfl
      · exact ((List.pairwise_iff_get.mp hn) j i gt eq.symm).elim
    · rintro ⟨w, hv, hb⟩
      obtain ⟨j, rfl⟩ := p.boundary.surjective w
      obtain ⟨a, rfl⟩ := onto j ((dir j).symm.trans hb)
      rw [Sphere.Payload.owner] at hv
      obtain ⟨i, rfl⟩ := List.get_of_mem ((hm a).mpr (p.vertex.injective hv))
      exact ⟨i, rfl⟩
  exact (Fintype.card_fin _).symm.trans (Fintype.card_congr (Equiv.ofBijective f bij))

theorem exterior_width (v : G.V) (b : Bool) :
    cond b (G.extRight v).length (G.extLeft v).length =
      S.extWidth ((r (p.vertex v).1).2 (p.vertex v).2.1) (some (p.vertex v).2.2) b := by
  rw [S.extWidth_eq]
  cases b
  · exact p.side_length hd v false Sum.inl _ Sum.inl_injective (fun _ => rfl)
      (by rintro (a|b) <;> simp) (G.extLeft_nodup v) (G.mem_extLeft v)
  · exact p.side_length hd v true Sum.inr _ Sum.inr_injective (fun _ => rfl)
      (by rintro (a|b) <;> simp) (G.extRight_nodup v) (G.mem_extRight v)

end Presentation
end Assembly.Scheme

namespace Rounds.Input
open Surface Routing.Private
open Sphere.Layout (Place item)

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ H U : ℕ} {W : ℝ} (P : Input F x y h D T (d * b) g W)
  (p : P.Tools K ℓ m) (s : P.Occupied → Shape (SphereScale.probes ℓ D) b d)
  {z : P.Configuration p} (hz : (P.plant p s).Reach m (2 * g) H U z)
  {S : Scheme F} {r : S.format.obj} {portal : S.Presentation r P.diagram}
  {loc : P.Occupied ↪ B S.m × B S.h} {tone : B S.m → ℕ} {mobile : S.Vtx → Bool}
  (placed : P.Placed portal loc tone mobile)
include placed

/-- An exterior wire stays with both of its station's ordered lists in the same cell. -/
theorem keeps (e : slots x ⊕ slots y) :
    let v := Packing.portEnd P.diagram e
    ∃ i : Place z.scene.cell, loc i.1 = ((portal.vertex v).1, (portal.vertex v).2.1) ∧
      (P.inputPorts p s hz).ports i = P.diagram.extLeft v ∧
      (P.outputPorts p s hz).ports i = P.diagram.extRight v := by
  intro v
  let i := P.draw p s hz e
  have name : (item z.scene.cell i).label.name = some v := P.draw_name p s hz e
  have pos : P.grid.cell v = i.1 := (P.reached_name p s hz (List.get_mem _ i.2) name).2
  refine ⟨i, by rw [← pos, placed.location], ?_⟩
  change (item z.scene.cell i).label.name.elim [] P.diagram.extLeft = _ ∧
    (item z.scene.cell i).label.name.elim [] P.diagram.extRight = _
  simp only [name, Option.elim_some, and_self]

theorem portsWidth (hd : portal.Directed) (i : Place z.scene.cell) (bit : Bool) :
    cond bit ((P.outputPorts p s hz).ports i).length ((P.inputPorts p s hz).ports i).length =
      S.extWidth ((r (loc i.1).1).2 (loc i.1).2)
        ((item z.scene.cell i).label.name.map (finiteName S.k ∘ P.stationRank)) bit := by
  let n := (item z.scene.cell i).label.name
  change cond bit (n.elim [] P.diagram.extRight).length (n.elim [] P.diagram.extLeft).length =
    S.extWidth _ (n.map _) bit
  cases he : n with
  | none => cases bit <;> rfl
  | some v =>
    have pos : P.grid.cell v = i.1 := (P.reached_name p s hz (List.get_mem _ i.2) he).2
    have name : finiteName S.k (P.stationRank v) = (portal.vertex v).2.2 := by
      rw [placed.name]
      exact Fin.ext (Nat.mod_eq_of_lt (portal.vertex v).2.2.isLt)
    simp only [Option.elim_some, Option.map_some, Function.comp_apply, name, ← pos, ← placed.location]
    exact portal.exterior_width hd v bit

end Rounds.Input
end OAI.LinearAlgebra.MatrixExponent
end

/-! # The records consumed by the printer at the end of the waves -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Assembly Coloring Routing.Private Sphere SphereScale Surface Surface.Local
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
    {h g ℓ D T b d p l j : ℕ} {W : ℝ} (S : Scheme F)

local notation "Cfg" => design S g ℓ D b d p l

abbrev panelKeys (a : Surface.Local.Design) := Stamp a.Q a.waves a.U

/-- Retain the initial exterior widths and the final station and seam data. -/
def panelFaces (menu : (Cfg).Menu F (B S.k) (B S.ℓ) j) (i : B j) :
    Option (Print.Face F (d * b) d (Cfg).R (panelKeys Cfg) (B S.k)) :=
  (menu i).2.map fun v => ⟨S.extWidth (menu i).1, v.1, v.2.2.2⟩

def printMenu (menu : (Cfg).Menu F (B S.k) (B S.ℓ) j) {M r t : ℕ}
    (ha : d * b = M * r) (hb : d = M * t) (i : B j) :
    Option (Print.Face F (M * r) (M * t) (Cfg).R (panelKeys Cfg) (B S.k)) :=
  cast (congrArg₂ (fun v w => Option (Print.Face F v w (Cfg).R (panelKeys Cfg) (B S.k))) ha hb)
    (panelFaces S menu i)

variable {S} (P : Input F x y h D T (d * b) g W)
    {z : S.format.obj} (A : P.HostChart S z)
    (sc : Scales g ℓ D T (p ^ l) b d) (hK : Ready K ℓ D g (p ^ l) b d)
    (s : P.Occupied → Shape (probes ℓ D) b d)

local notation "kit" => P.kit sc hK
local notation "world" => P.localWorld A sc hK s

abbrev finalSource (f : (world).At (Cfg).waves) := P.shared kit s f.reach sc.Rpos

theorem panelBounds (f : (world).At (Cfg).waves) :
    P.FinalBounds (P.finalSource A sc hK s f) ℓ (p ^ l) :=
  P.final_bounds kit sc s f.stage f.reach f.stopped

def panelExt (i : P.Occupied) := S.extWidth ((z (A.coord i).1).2 (A.coord i).2)

def panelIndex (v : P.Occupied) : (P.selectors kit).state v ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩

def panelFace (f : (world).At (Cfg).waves) (i : (world).V) :
    Print.Face F (d * b) d (Cfg).R (panelKeys Cfg) (B S.k) :=
  ⟨P.panelExt A i, (world).π.mark i, f.record.tile (world).π.edge (f.info (world).size) i⟩

theorem panel_read {menu : (Cfg).Menu F (B S.k) (B S.ℓ) j}
    (f : (world).Code (Cfg).waves menu) (i : B S.m × B S.h) :
    panelFaces S menu ((f.tape i.1).2 i.2) = (world).atlas.fill (P.panelFace A sc hK s f.frame) i := by
  unfold panelFaces
  rw [f.read]
  unfold Scenario.stored
  by_cases hi : i ∈ Set.range (world).atlas.coord
  · obtain ⟨v, rfl⟩ := hi
    erw [Palette.records_at, Atlas.fill_at]
    rfl
  · erw [Palette.records_away _ _ _ _ _ hi, Atlas.fill_away _ _ hi]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Assembly.Prepare.Status -/

/-! # Preparing the common pattern and host chart for local concentration -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing Rounds
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} (D : Template F)

structure Binning (a H T R : ℕ) (θ : ℝ) : Prop where
  ha : a < D.scheme.h
  hH : (4 * 5) ^ 300 < H
  hT : 0 < T
  hR : 0 < R
  hRT : R * H ^ 2 ≤ T
  floor : 0 < θ

namespace Binning
variable {D} {a H T R : ℕ} {θ L : ℝ} (B : D.Binning a H T R θ)

omit [Field F] in
theorem pos (B : D.Binning a H T R θ) : 0 < H := (Nat.zero_le _).trans_lt B.hH

abbrev depth (_ : D.Binning a H T R θ) := Presents.Plan.depth H θ
abbrev raw := Parcel.scheme D.scheme (D.childM a) (D.childD a 5) a (Sheet.slots H) B.depth
abbrev target := B.raw.padded R
abbrev frame (r : D.format.obj) := D.childFrame a B.ha 5 H T r B.pos B.depth
abbrev data (r : D.format.obj) : B.target.format.obj := Parcel.encode D.scheme (B.frame r)

variable {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} (p : D.Presents r P)

/-- A branch of the input family with a grouping elected by the controller. -/
structure Trial (L : ℝ) where
  ready : P.Ready 5 H T L θ
  slack : (P.seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (D.scheme.h - a)
  ext : ((wd x + wd y : ℕ) : ℝ) * H ≤ L
  neutral : ∀ v, P.diagram.arity v = 0 → ∀ t, Transcript.sample (P.diagram.table v) t = 1
  loopless : ∀ i, P.diagram.source i ≠ P.diagram.target i
  plan : p.Plan B.ha 5 H T

namespace Trial
variable {B p} (t : B.Trial p L)

private theorem five : 0 < 5 := by decide
abbrev cells := t.plan.cells five B.pos B.hT t.ready t.slack
abbrev bin := t.plan.bin five B.pos B.hT t.ready t.slack

theorem sep : (Cells.before P).Separated (t.cells.seat t.bin) :=
  t.plan.separated five B.pos B.hT t.ready t.slack t.loopless
theorem room : t.plan.Room B.depth := t.plan.room five B.pos B.hT t.ready t.slack B.floor

abbrev layout := t.plan.manifest B.pos five B.hT t.ready t.slack t.room
abbrev input := t.plan.input five B.pos B.hT t.ready t.slack B.hH B.hR B.hRT t.ext
abbrev post : B.target.Presentation (B.data r) t.input.diagram :=
  t.layout.padded t.sep t.neutral p.directed R

theorem directed : t.post.Directed := t.layout.padded_directed t.sep t.neutral p.directed R

def chart : t.input.HostChart B.target (B.data r) where
  host := Child.host p.host (D.scheme.h - a)
  block := (cellIndex a).toEmbedding
  adjacent _ _ hij _ := ⟨_, Presents.Plan.reach (p := p) (ha := B.ha) five hij⟩
  reciprocal := (Presents.Plan.childPresent p B.ha).reciprocal five P.sym _ _

def mobile (B : D.Binning a H T R θ) (v : B.target.Vtx) := decide (v.2.2 ≠ 0)

theorem location (v : t.input.diagram.V) :
    ((t.post.vertex v).1, (t.post.vertex v).2.1) = t.chart.coord (t.input.grid.cell v) := rfl

theorem flag (v : t.input.diagram.V) : decide (t.input.mobile v) = mobile B (t.post.vertex v) := by
  unfold mobile
  apply decide_eq_decide.mpr
  change v.val.2 ≠ none ↔ Sheet.number H v.val.2 ≠ 0
  rw [← Sheet.number_none H, (Sheet.number H).injective.ne_iff]

abbrev normal (q : ℕ) := t.chart.normalized t.post t.directed q
abbrev order := t.post.toOrdered t.directed
abbrev atlas (q : ℕ) := t.chart.next t.post t.directed q

theorem placed (q : ℕ) : (t.normal q).Placed t.order (t.atlas q).coord
    (fun i => ((t.atlas q).tone q i).val) (mobile B) :=
  t.chart.normalized_placed t.post t.directed q (mobile B) t.location t.flag

theorem ranks (q : ℕ) (h : 2 ≤ q) : (t.normal q).LocalRanks :=
  t.chart.normalized_ranks t.post t.directed q h (mobile B) t.location t.flag

theorem eval (q : ℕ) : (t.normal q).diagram.eval = P.diagram.eval :=
  (t.input.normalize_eval _ _ _).trans
    (t.plan.input_eval five B.pos B.hT t.ready t.slack t.loopless B.hH B.hR B.hRT t.ext t.neutral)

theorem seats (q : ℕ) : Fintype.card (t.normal q).V * 2 ^ a ≤ 2 * P.seats := t.cells.seats

end Trial
end Binning
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! # Size of the grouped station records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)

theorem fields :
    b.target.ℓ = 2 ^ b.depth * (Sheet.slots H + (D.scheme.ℓ + 2 ^ D.scheme.e * (b.target.d + (Sheet.slots H + b.depth)))) :=
  Parcel.width D.scheme _ _ _

theorem shape : b.target.m = D.scheme.m + (D.scheme.h - a + 1) ∧ b.target.h = a ∧
    b.target.d = D.childD a 5 ∧ b.target.k = Sheet.slots H ∧ b.target.e = b.depth + D.scheme.e + 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem capacity : 2 ^ b.target.m * 2 ^ b.target.h = 2 * (2 ^ D.scheme.m * 2 ^ D.scheme.h) := by
  rw [b.shape.1, b.shape.2.1, ← pow_add, ← pow_add, ← pow_succ']
  have := b.ha
  congr 1; omega

private theorem clog_bound (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2 * (n + 1) := by
  cases h : Nat.clog 2 n with
  | zero => rw [pow_zero]; omega
  | succ i =>
    have he : ¬ n ≤ 2 ^ i := by
      intro hn
      have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hn
      omega
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (by omega)

private theorem large (n : ℕ) (h : 2 ≤ n) : 64 ≤ (4 * 5 : ℕ) ^ n :=
  (by decide : 64 ≤ (4 * 5 : ℕ) ^ 2).trans (Nat.pow_le_pow_right (by decide) h)

private theorem bounded_slots {N K : ℕ} (n : ℕ) (h : N < K) :
    2 ^ min n (Nat.clog 2 N) ≤ 2 * K :=
  (Nat.pow_le_pow_right (by decide) (min_le_right ..)).trans
    ((clog_bound N).trans (Nat.mul_le_mul_left 2 h))

theorem nav_bound (hd : D.scheme.d ≤ 4) : 2 ^ (b.target.d + 1) ≤ H ^ 10 := by
  have hH : 64 ≤ H := (large 300 (by decide)).trans b.hH.le
  have hw : 2 ^ Child.width (D.scheme.h - a) 5 ≤ 2 * H := bounded_slots _ b.hH
  have hs : 2 ^ (D.scheme.d + Child.width (D.scheme.h - a) 5 + 1) ≤ H ^ 2 := calc
    _ = (2 ^ D.scheme.d * 2 ^ Child.width (D.scheme.h - a) 5) * 2 := by rw [pow_succ, pow_add]
    _ ≤ (2 ^ 4 * (2 * H)) * 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd) hw)
    _ = 64 * H := by ring
    _ ≤ H ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right H hH
  change 2 ^ ((D.scheme.d + Child.width (D.scheme.h - a) 5 + 1) * 3 + 1) ≤ _
  rw [pow_succ, pow_mul]
  calc
    _ ≤ (H ^ 2) ^ 3 * H := Nat.mul_le_mul (Nat.pow_le_pow_left hs _) (by omega)
    _ = H ^ 7 := by rw [← pow_mul, ← pow_succ]
    _ ≤ _ := Nat.pow_le_pow_right b.pos (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

/-!
# Recovering the predecessor of an exterior span

The new host address includes the old host as a prefix. Within
that host the active-row rank determines the old suffix and the
span number retains the old stub.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring Packing Rounds BatchDescent
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F} {a H T R : ℕ} {θ L : ℝ}
    (b : D.Binning a H T R θ)

local notation "n" => D.scheme.h - a
local notation "parent" => Match.rowIndex D.scheme.m (n + 1)

def pointer (q : (D.Sheet n).obj) (z : B (n + 1)) (l : B a) (e : B b.target.e) : Option (B 0 × Trail.Stub D.scheme) :=
  let u := (Parcel.index b.depth D.scheme.e).symm ((Pattern.tag b.raw.e).symm e).2
  (Sheet.find D q b.depth z u.2.1).map (fun j => (0, D.position a b.ha.le l j, 0, u.2.2))

def marked (q : (D.Sheet n).obj) (z : B (n + 1)) (l : B a) (s : B b.target.ℓ)
    (v : B b.target.k) (e : B b.target.e) :=
  if 0 < (b.target.decode s).width v e ∧ (b.target.decode s).peer v e = none
  then b.pointer q z l e else none

def move (r : D.format.obj) : Trail.Move D.scheme b.target 0 where
  nav i _ := (parent i).1
  read q :=
    let i := parent q.1.1
    b.marked (D.sheet a b.ha 5 H T r i.1 q.1.2.1) i.2 q.1.2.1 ((b.data r q.1.1).2 q.1.2.1)
      q.1.2.2 q.2

theorem read_eq (r : D.format.obj) (q : b.target.Span) :
    (b.move r).read q =
      if 0 < b.target.width (b.data r) q ∧ b.target.peer (b.data r) q = none then
        b.pointer (D.sheet a b.ha 5 H T r (parent q.1.1).1 q.1.2.1) (parent q.1.1).2 q.1.2.1 q.2
      else none := by
  simp only [move, marked, Scheme.width, Scheme.peer, Scheme.pattern, Option.map_eq_none_iff]

namespace Trial
variable {b} {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} {p : D.Presents r P}
  (t : b.Trial p L)

private theorem outer_eq {S : Scheme F} {r : S.format.obj} {G : Diagram F x y} (p : S.Presentation r G)
    (i : slots x ⊕ slots y) : (p.boundary i).val = p.toSeating.ends (boundaryEnd G i) := by cases i <;> rfl

theorem outer (i : slots x ⊕ slots y) :
    (t.order.boundary i).val = b.raw.liftPad (b.data r) R false (t.layout.route (Parcel.copy P.diagram false i)) := by
  rw [outer_eq, order, Scheme.Presentation.ordered_ends]
  exact t.layout.padded_end t.sep t.neutral p.directed R i

def dest (v : P.diagram.V) (s : B D.scheme.e) :=
  b.raw.seatPad R false (t.layout.span (some false) v s)

theorem outer_span (i : slots x ⊕ slots y) :
    (t.order.boundary i).val.1 = t.dest (portEnd P.diagram i) (p.pres.boundary i).val.1.2 := by
  rw [t.outer, outer_eq]
  exact congrArg (b.raw.seatPad R false) (t.layout.copy_span false i)

private theorem dest_eq (v : P.diagram.V) (s : B D.scheme.e) :
    t.dest v s = (((t.plan.addr v).1, (t.plan.addr v).2, 0),
      Pattern.tag b.raw.e (false, Parcel.index b.depth D.scheme.e (false, t.plan.rank b.depth v, s))) := rfl

private theorem pointer_eq (v : P.diagram.V) (hv : 0 < P.diagram.arity v) (s : B D.scheme.e) :
    let q := t.dest v s
    b.pointer (D.sheet a b.ha 5 H T r (parent q.1.1).1 q.1.2.1) (parent q.1.1).2 q.1.2.1 q.2 =
      some (0, (p.pres.vertex v).2.1, 0, s) := by
  simp only [dest_eq, Presents.Plan.addr, Presents.Plan.cell_parts, Equiv.apply_symm_apply, pointer, Equiv.symm_apply_apply]
  rw [t.plan.found t.room v hv, Option.map_some, Presents.Plan.given (ha := b.ha)]

theorem follows : (b.move r).Agrees p.pres t.order where
  mapped i := by
    let v := portEnd P.diagram i
    let s := (p.pres.boundary i).val.1.2
    have he : (p.pres.boundary i).val.1 = (p.pres.vertex v, s) := by
      refine Prod.ext ?_ rfl
      rw [outer_eq, p.pres.end_station, station_boundary]
    have hp : 0 < P.diagram.arity v := Parcel.Manifest.positive (he ▸ (p.pres.boundary i).val.2.pos)
    have hz := (t.order.boundary i).property
    have hw := (t.order.boundary i).val.2.pos
    refine ⟨?_, ?_, ?_⟩
    · rw [Trail.Move.previous, read_eq, if_pos ⟨hw, hz⟩, t.outer_span, t.pointer_eq v hp, Option.map_some, he]
      simp only [move, dest_eq, Presents.Plan.addr, Presents.Plan.cell_parts, Equiv.apply_symm_apply, Trail.locate]
      rw [p.vertex]
    · rw [t.outer_span, dest, Scheme.width_pad, he]
      exact t.layout.width_eq hp s (some false) (fun _ => he ▸ (p.pres.boundary i).property)
    · rw [t.outer, outer_eq]
      exact (t.layout.offset _).trans (by rw [Parcel.axis_copy])
  active s hs := by
    rw [read_eq] at hs
    split at hs
    · rename_i ht
      obtain ⟨q, hq⟩ := t.order.boundary.surjective ⟨⟨s, ⟨0, ht.1⟩⟩, ht.2⟩
      exact ⟨q, congrArg (fun x => x.val.1) hq⟩
    · contradiction

end Trial
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

/-! # Grouping and padding do not increase the set of origins at a host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring Packing Rounds BatchDescent
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F} {a H T R : ℕ} {θ L : ℝ}
    (b : D.Binning a H T R θ)

abbrev parent (i : B b.target.m) := (Match.rowIndex D.scheme.m (D.scheme.h - a + 1) i).1

namespace Trial
variable {b} {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} {p : D.Presents r P}
  (t : b.Trial p L)

theorem ancestor_owner (i : slots x ⊕ slots y) :
    b.parent (t.order.boundary i).val.1.1.1 = (p.pres.boundary i).val.1.1.1 := by
  have h := (t.follows.mapped i).1
  obtain ⟨s, _, he⟩ := Option.map_eq_some_iff.mp h
  exact congrArg (fun v : D.scheme.Span => v.1.1) he

include t in
theorem load_le (i : B b.target.m) :
    b.target.load (b.data r) i ≤ D.scheme.load r.1 (b.parent i) := by
  let f := t.order.boundary.symm.trans p.pres.boundary
  have he (j : b.target.exposed (b.data r)) :
      D.scheme.owner r.1 (f j) = b.parent (b.target.owner (b.data r) j) := by
    obtain ⟨s, rfl⟩ := t.order.boundary.surjective j
    rw [show f (t.order.boundary s) = p.pres.boundary s by simp only [f, Equiv.trans_apply, Equiv.symm_apply_apply]]
    exact (t.ancestor_owner s).symm
  let g (x : b.target.fiber (b.data r) i) : D.scheme.fiber r.1 (b.parent i) :=
    ⟨f x.val, by rw [he, x.property]⟩
  exact Fintype.card_le_of_injective g fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h))

include t in
theorem fits {k v : ℕ} (h : D.scheme.Fits r.1 v k) :
    b.target.Fits (b.data r) (2 ^ b.target.m + wd x + wd y) k :=
  t.order.fits le_rfl (fun i => (t.load_le i).trans (h.2 _))

variable {h u : ℕ} {Q : Rounds.Board F (copies x (2 ^ h * u)) (copies y (2 ^ h * u)) D.scheme.h}
  {q : D.Presents r Q} (s : b.Trial q L)

theorem origins_le (i : B b.target.m) :
    Trail.origins s.order i ⊆ Trail.origins q.pres (b.parent i) := by
  intro j hj
  obtain ⟨_, u, v, he⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, v, (s.ancestor_owner _).symm.trans (congrArg b.parent he)⟩

theorem tracks {d e : ℕ} {name : Stack.Outer x y ↪ (Fin e → Bool)}
    {z : Trail.Record D.scheme h d e} (hu : 0 < u) (hd : 0 < d)
    (cap : ∀ i, (Trail.origins q.pres i).card ≤ d) (hT : Trail.Tracks q.pres name z) :
    Trail.Tracks s.order name ((b.move r).update d z) :=
  hT.update s.follows hu hd fun i => (Finset.card_le_card (s.origins_le i)).trans (cap _)

end Trial
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

/-!
# Host status and the exact one-step graph

Routing uses the third neighborhood. The shorter list of actual
neighbors is marked in this list by a Boolean column per host.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring Packing Rounds
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)
local notation "n" => D.scheme.h - a
local notation "m" => b.target.m
local notation "d" => b.target.d

abbrev Flags := Format.vec m (.pair .bit (.vec d .bit))

abbrev step (r : D.format.obj) := Child.step n 5 (D.childInput a b.ha r)
def status (r : D.format.obj) : b.Flags.obj := fun v =>
  (D.childLive a r v, Child.coreFlags (D.binNav a b.ha 5 r) (b.step r) v)

namespace Trial
variable {b} {x y : Wire} {L : ℝ} {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h}
    {p : D.Presents r P} (t : b.Trial p L) (q : ℕ)

local notation "host" => (Input.HostChart.host (t.atlas q))
local notation "nav" => (Input.HostChart.graph (t.atlas q))

theorem nonempty (h : Nonempty P.V) : Nonempty (t.normal q).V :=
  ⟨(h.some, ⟨0, 0⟩)⟩

theorem live_status (i : B m) : (b.status r i).1 = true ↔ i ∈ Set.range host := by
  change D.childLive a r i = true ↔ i ∈ Set.range (Child.host p.host n)
  simp only [childLive, Bool.and_eq_true, decide_eq_true_eq, p.live]
  constructor
  · rintro ⟨⟨v, hv⟩, ⟨s, hs⟩⟩
    refine ⟨(v, s), (Match.rowIndex D.scheme.m (n + 1)).injective ?_⟩
    rw [Child.host_parts]
    exact Prod.ext hv hs
  · rintro ⟨v, rfl⟩
    rw [Child.host_parts]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem closed (v : (t.normal q).V) (k : B d) : nav (host v) k ∈ Set.range host := by
  obtain ⟨u, _, hu⟩ := ((Presents.Plan.childPresent p b.ha).mem (by decide : 0 < 5) v _).mp ⟨k, rfl⟩
  exact ⟨u, hu⟩

theorem edge_status (v w : (t.normal q).V) (hne : v ≠ w) :
    w ∈ (t.normal q).adj v ↔ ∃ k, nav (host v) k = host w ∧ (b.status r (host v)).2 k = true := by
  have h := (Presents.Plan.childPresent p b.ha).step_mem (by decide : 0 < 5) v (host w)
  constructor
  · intro hw
    obtain ⟨k, hk⟩ := (t.atlas q).adjacent v w hw hne
    refine ⟨k, hk, ?_⟩
    unfold status Child.coreFlags; dsimp only
    apply decide_eq_true
    obtain ⟨j, hj⟩ := (h.mpr ⟨w, hw, rfl⟩).resolve_left ((host).injective.ne hne.symm)
    exact ⟨j, hj.trans hk.symm⟩
  · rintro ⟨k, hk, hf⟩
    unfold status Child.coreFlags at hf; dsimp only at hf
    obtain ⟨j, hj⟩ := of_decide_eq_true hf
    obtain ⟨u, hu, he⟩ := h.mp (.inr ⟨j, hj.trans hk⟩)
    exact (host).injective he ▸ hu

end Trial
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Access -/

/-! # Retaining station identities when reducing a raw diagram -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Finset Packing
open scoped Classical

/-- Data and size bounds for a diagram that may have loops or scalar stations. -/
structure Raw (F : Type) (x y : Wire) (h D T g : ℕ) (W : ℝ) where
  V : Type
  [fv : Fintype V]
  diagram : Diagram F x y
  place : diagram.V → V × Cell h
  adj : V → Finset V
  sym : ∀ v z, z ∈ adj v → v ∈ adj z
  degree : ∀ v, (adj v).card ≤ g
  edge : ∀ e, let q := place (diagram.source e)
    let p := place (diagram.target e)
    p.2 = q.2 ∧ (p.1 = q.1 ∨ p.1 ∈ adj q.1)
  mobile : diagram.V → Prop
  ext : ∀ q, ¬mobile (portEnd diagram q)
  occupied : (univ.image place).card * D * T ≤ W
  immobile : Fintype.card {v // ¬mobile v} * D * T ≤ W
  count : ∀ p, Fintype.card {v // place v = p} ≤ 100 * D
  mass : ∀ p, push place (fun v => (diagram.arity v : ℝ)) p ≤ 100 * (D : ℝ) * T
  squares : (∑ v, (diagram.arity v : ℝ) ^ 2) ≤ W * T

attribute [instance] Raw.fv

namespace Raw

variable {F : Type} {x y : Wire} {h D T g : ℕ} {W : ℝ}
    (Q : Raw F x y h D T g W)

theorem arity (v : Q.diagram.V) : Q.diagram.arity v ≤ 100 * D * T := by
  have hb : (Q.diagram.arity v : ℝ) ≤ 100 * D * T := by
    refine le_trans ?_ (Q.mass (Q.place v))
    unfold Packing.push
    simpa using single_le_sum (s := univ)
      (f := fun w => if Q.place w = Q.place v then (Q.diagram.arity w : ℝ) else 0)
      (fun _ _ => by positivity) (mem_univ v)
  exact_mod_cast hb

private theorem sum_subtype_bound {V : Type} [Fintype V] {p : V → Prop} [DecidablePred p]
    (f : Subtype p → ℝ) (g : V → ℝ) (h : ∀ i, f i ≤ g i.val) (hn : ∀ i, 0 ≤ g i) :
    ∑ i, f i ≤ ∑ i, g i := calc
  _ ≤ ∑ i : Subtype p, g i.val := sum_le_sum fun i _ => h i
  _ = ∑ i ∈ univ.filter p, g i := (sum_subtype _ (fun _ => mem_filter_univ _) _).symm
  _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => hn i

variable [Field F]

/-- Contract loops and discard scalar stations. A surviving station is indexed
by its original name together with a proof of positive residual arity. -/
def reduced : Input F x y h D T 1 g W where
  V := Q.V
  diagram := Q.diagram.removeLoops.prune
  place v := Q.place v.val
  adj := Q.adj
  sym := Q.sym
  degree := Q.degree
  edge e := Q.edge e.val
  loopless e he := Q.diagram.removeLoops_loopless e (congrArg Subtype.val he)
  positive v := v.property
  width _ _ := one_dvd _
  mobile v := Q.mobile v.val
  ext i := by
    have hi := Q.ext i
    cases i <;> exact hi
  occupied := by
    refine le_trans ?_ Q.occupied
    gcongr
    intro p hp
    obtain ⟨v, _, rfl⟩ := mem_image.mp hp
    exact mem_image_of_mem _ (mem_univ v.val)
  immobile := by
    refine le_trans ?_ Q.immobile
    gcongr
    apply Fintype.card_le_of_injective
      (fun v : {v : Q.diagram.removeLoops.prune.V // ¬Q.mobile v.val} =>
        (⟨v.val.val, v.property⟩ : {v // ¬Q.mobile v}))
    intro v w hw
    exact Subtype.ext (Subtype.ext (congrArg (fun z : {v // ¬Q.mobile v} => z.val) hw))
  count p := by
    refine le_trans ?_ (Q.count p)
    apply Fintype.card_le_of_injective
      (fun v : {v : Q.diagram.removeLoops.prune.V // Q.place v.val = p} =>
        (⟨v.val.val, v.property⟩ : {v // Q.place v = p}))
    intro v w hw
    exact Subtype.ext (Subtype.ext (congrArg (fun z : {v // Q.place v = p} => z.val) hw))
  mass p := by
    refine le_trans ?_ (Q.mass p)
    unfold push
    apply @sum_subtype_bound Q.diagram.V _ (fun v => 0 < Q.diagram.removeLoops.arity v)
      (fun v => Nat.decLt 0 (Q.diagram.removeLoops.arity v))
    · intro v
      by_cases hv : Q.place v.val = p
      · simp only [if_pos hv]
        exact Nat.cast_le.mpr (Q.diagram.arity_removeLoops v.val)
      · simp only [if_neg hv, le_refl]
    · intro v
      split_ifs <;> positivity
  squares := by
    refine le_trans ?_ Q.squares
    apply @sum_subtype_bound Q.diagram.V _ (fun v => 0 < Q.diagram.removeLoops.arity v)
      (fun v => Nat.decLt 0 (Q.diagram.removeLoops.arity v))
    · intro v
      exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Q.diagram.arity_removeLoops v.val)) _
    · intro v
      positivity

theorem portEnd_reduced (i : slots x ⊕ slots y) :
    (portEnd Q.reduced.diagram i).val = portEnd Q.diagram i := by
  cases i <;> rfl

/-- The discarded scalar factor is allowed to vanish. -/
theorem eval_reduced : ∃ c : F, ∀ a b,
    c * Q.reduced.diagram.eval a b = Q.diagram.eval a b := by
  obtain ⟨c, hc⟩ := Q.diagram.removeLoops.eval_prune
  exact ⟨c, fun a b => (hc a b).trans (congrFun (congrFun Q.diagram.eval_removeLoops a) b)⟩

end Raw

variable {F : Type} [Field F] {x y : Wire} {V : Type} [Fintype V]
  {h D T g : ℕ} {W : ℝ}

/-- Prepare an input without adding stations. Self-loops contribute
to their own tables, and all scalar-only stations contribute one
common factor. Every exposed wire stays in its original cell. -/
theorem input_of_diagram (G : Diagram F x y) (place : G.V → V × Cell h)
    (adj : V → Finset V) (sym : ∀ v w, w ∈ adj v → v ∈ adj w)
    (degree : ∀ v, (adj v).card ≤ g)
    (edge : ∀ e, let q := place (G.source e); let p := place (G.target e)
      p.2 = q.2 ∧ (p.1 = q.1 ∨ p.1 ∈ adj q.1))
    (mobile : G.V → Prop) (ext : ∀ q, ¬mobile (portEnd G q))
    (occupied : ((univ.image place).card : ℝ) * D * T ≤ W)
    (immobile : (Fintype.card {v // ¬mobile v} : ℝ) * D * T ≤ W)
    (count : ∀ p, Fintype.card {v // place v = p} ≤ 100 * D)
    (mass : ∀ p, push place (fun v => (G.arity v : ℝ)) p ≤ 100 * (D : ℝ) * T)
    (squares : (∑ v, (G.arity v : ℝ) ^ 2) ≤ W * T) :
    ∃ (P : Input F x y h D T 1 g W) (name : P.V ≃ V) (scalar : F),
      (∀ a b, scalar * P.diagram.eval a b = G.eval a b) ∧
      (∀ q, let r := P.place (portEnd P.diagram q)
        (name r.1, r.2) = place (portEnd G q)) := by
  let Q : Raw F x y h D T g W :=
    ⟨V, G, place, adj, sym, degree, edge, mobile, ext, occupied, immobile, count, mass, squares⟩
  obtain ⟨c, hc⟩ := Q.eval_reduced
  refine ⟨Q.reduced, Equiv.refl _, c, hc, ?_⟩
  intro i
  exact congrArg Q.place (Q.portEnd_reduced i)

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # Preparing the parallel bundles for local concentration -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Packing
open scoped Classical

variable {F : Type} {x y : Wire} {h D T R g : ℕ} {W : ℝ}

private def residents (P : Input F x y h D T R g W) (p : P.V × Cell h) : Finset P.diagram.V :=
  univ.filter fun v => P.place v = p

private theorem resident_count (P : Input F x y h D T R g W) (p : P.V × Cell h) :
    (P.residents p).card ≤ 100 * D := by
  simpa only [residents, Fintype.card_subtype] using P.count p

private theorem station_count (P : Input F x y h D T R g W) :
    Fintype.card P.diagram.V ≤ (univ.image P.place).card * (100 * D) := by
  classical
  let cells := univ.image P.place
  have sub : (univ : Finset P.diagram.V) ⊆ cells.biUnion P.residents := fun v _ =>
    mem_biUnion.mpr ⟨P.place v, mem_image_of_mem _ (mem_univ _), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  calc
    _ = (univ : Finset P.diagram.V).card := (card_univ).symm
    _ ≤ (cells.biUnion P.residents).card := card_le_card sub
    _ ≤ ∑ p ∈ cells, (P.residents p).card := card_biUnion_le
    _ ≤ ∑ _ ∈ cells, 100 * D := sum_le_sum fun p _ => P.resident_count p
    _ = _ := by simp [cells]

private theorem neighbors (P : Input F x y h D T R g W) (v : P.diagram.V) :
    Fintype.card {w // 0 < P.diagram.width v w ∨ 0 < P.diagram.width w v} ≤ (g + 1) * (100 * D) := by
  classical
  let sites := insert (P.place v).1 (P.adj (P.place v).1)
  let cells := sites.image (fun s => (s, (P.place v).2))
  let N := univ.filter fun w => 0 < P.diagram.width v w ∨ 0 < P.diagram.width w v
  have live (w) (hw : w ∈ N) : (P.place w).2 = (P.place v).2 ∧ (P.place w).1 ∈ sites := by
    rcases (mem_filter.mp hw).2 with hv | hv
    · obtain ⟨e⟩ := Fintype.card_pos_iff.mp hv
      have he := P.edge e.val
      dsimp only at he
      rw [e.2.1, e.2.2] at he
      exact ⟨he.1, mem_insert.mpr he.2⟩
    · obtain ⟨e⟩ := Fintype.card_pos_iff.mp hv
      have he := P.edge e.val
      dsimp only at he
      rw [e.2.1, e.2.2] at he
      exact ⟨he.1.symm, mem_insert.mpr (he.2.imp Eq.symm (fun hh => P.sym _ _ hh))⟩
  have sub : N ⊆ cells.biUnion P.residents := by
    intro w hw
    obtain ⟨h₁, h₂⟩ := live w hw
    refine mem_biUnion.mpr ⟨P.place w, ?_, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    exact mem_image.mpr ⟨(P.place w).1, h₂, Prod.ext rfl h₁.symm⟩
  have cnt : cells.card ≤ g + 1 :=
    card_image_le.trans ((card_insert_le _ _).trans (Nat.add_le_add_right (P.degree _) _))
  calc
    _ = N.card := Fintype.card_subtype _
    _ ≤ (cells.biUnion P.residents).card := card_le_card sub
    _ ≤ ∑ p ∈ cells, (P.residents p).card := card_biUnion_le
    _ ≤ ∑ _ ∈ cells, 100 * D := sum_le_sum fun p _ => P.resident_count p
    _ = cells.card * (100 * D) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ cnt

variable [Field F]

private theorem packet_arity (P : Input F x y h D T R g W) (r : ℕ)
    (hD : 400 * (g + 1) ≤ D) (hr : r * D ^ 2 ≤ 2 * T) (v : P.diagram.V) :
    (P.diagram.pad r).arity v ≤ P.diagram.arity v + T := by
  have addBound : 2 * r * ((g + 1) * (100 * D)) ≤ T := by
    have hb : 2 * (2 * r * ((g + 1) * (100 * D))) ≤ 2 * T := calc
      _ = (400 * (g + 1)) * (r * D) := by ring
      _ ≤ D * (r * D) := Nat.mul_le_mul_right _ hD
      _ = r * D ^ 2 := by ring
      _ ≤ _ := hr
    exact Nat.le_of_mul_le_mul_left hb (by decide)
  exact (P.diagram.arity_pad r v).trans
    (Nat.add_le_add_left ((Nat.mul_le_mul_left _ (P.neighbors v)).trans addBound) _)

/-- Pad each nonempty ordered bundle by zero bits. This retains the
original stations and exterior ports. Doubling the width scale and
multiplying the mass budget by 101 pays for the extra bits. -/
def packetize (P : Input F x y h D T R g W) (r : ℕ) (hr₀ : 0 < r)
    (hD : 400 * (g + 1) ≤ D) (hr : r * D ^ 2 ≤ 2 * T) :
    Input F x y h D (2 * T) r g (101 * W) := by
  classical
  have hW : 0 ≤ W := (by positivity : (0 : ℝ) ≤ (univ.image P.place).card * D * T).trans P.occupied
  have arity (v : P.diagram.V) : ((P.diagram.pad r).arity v : ℝ) ≤ (P.diagram.arity v : ℝ) + T := by
    exact_mod_cast P.packet_arity r hD hr v
  refine ⟨P.V, P.diagram.pad r, P.place, P.adj, P.sym, P.degree, ?_, ?_, ?_, ?_, P.mobile,
    ?_, ?_, ?_, P.count, ?_, ?_, P.ranks⟩
  · intro e
    obtain ⟨e', hs, ht⟩ := P.diagram.contact_pad r e
    simpa only [hs, ht] using P.edge e'
  · intro e
    obtain ⟨e', hs, ht⟩ := P.diagram.contact_pad r e
    simpa only [hs, ht] using P.loopless e'
  · intro v
    exact (P.positive v).trans_le (P.diagram.arity_le_pad r v)
  · exact fun v w => P.diagram.divisible_pad hr₀ v w
  · rintro (q|q)
    · exact P.ext (.inl q)
    · exact P.ext (.inr q)
  · push_cast
    nlinarith only [P.occupied, hW]
  · push_cast
    nlinarith only [P.immobile, hW]
  · intro p
    have hcount : ((P.residents p).card : ℝ) ≤ 100 * (D : ℝ) := by exact_mod_cast P.resident_count p
    calc
      _ ≤ push P.place (fun v => (P.diagram.arity v : ℝ) + T) p := push_le_push P.place arity _
      _ = push P.place (fun v => P.diagram.arity v) p + (P.residents p).card * (T : ℝ) := by
        simp only [push, residents, ← sum_filter, sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ 100 * (D : ℝ) * T + 100 * (D : ℝ) * T :=
        add_le_add (P.mass p) (mul_le_mul_of_nonneg_right hcount (by positivity))
      _ = _ := by push_cast; ring
  · have hn : (Fintype.card P.diagram.V : ℝ) * T ≤ 100 * W := calc
      _ ≤ (((univ.image P.place).card : ℝ) * (100 * D)) * T :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast P.station_count) (by positivity)
      _ = 100 * ((univ.image P.place).card * (D : ℝ) * T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left P.occupied (by norm_num)
    have hs (v : P.diagram.V) :
        ((P.diagram.pad r).arity v : ℝ) ^ 2 ≤ 2 * (P.diagram.arity v : ℝ) ^ 2 + 2 * (T : ℝ) ^ 2 := calc
      _ ≤ ((P.diagram.arity v : ℝ) + T) ^ 2 := pow_le_pow_left₀ (by positivity) (arity v) _
      _ ≤ _ := by nlinarith only [sq_nonneg ((P.diagram.arity v : ℝ) - T)]
    have hw := sum_le_sum (s:=univ) fun v _ => hs v
    calc
      _ ≤ 2 * (∑ v, (P.diagram.arity v : ℝ) ^ 2)+
          (Fintype.card P.diagram.V : ℝ) * (2 * (T : ℝ) ^ 2) := by
        have hsums : (∑ v, ((P.diagram.pad r).arity v : ℝ) ^ 2) ≤
            2 * (∑ v, (P.diagram.arity v : ℝ) ^ 2) + 2 * ((Fintype.card P.diagram.V : ℝ) * (T : ℝ) ^ 2) := by
          simpa only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] using hw
        exact hsums.trans_eq (by ring)
      _ ≤ (101 * W) * ((2 * T : ℕ) : ℝ) := by
        push_cast
        nlinarith only [P.squares, mul_le_mul_of_nonneg_right hn (show (0 : ℝ) ≤ T by positivity)]

theorem packetize_eval (P : Input F x y h D T R g W) (r : ℕ) (hr₀ : 0 < r)
    (hD : 400 * (g + 1) ≤ D) (hr : r * D ^ 2 ≤ 2 * T) :
    (P.packetize r hr₀ hD hr).diagram.eval = P.diagram.eval :=
  P.diagram.eval_pad r

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Extending the geometric concentration estimates to arbitrary scales -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Finset Filter Packing
open scoped Classical

variable {F : Type} {x y : Wire} {h D T R g u C ℓ : ℕ} {W : ℝ}

private theorem pad_bounds (hD : 0 < D) :
    D ≤ 2 ^ Nat.clog 2 D ∧ 2 ^ Nat.clog 2 D ≤ 2 * D :=
  ⟨Nat.le_pow_clog (by decide) D, Transcript.pow_clog_le_twice hD⟩

private theorem pad_power (hD : 2 ≤ D) (j : ℕ) :
    ((2 : ℕ) ^ Nat.clog 2 D) ^ j ≤ D ^ (2 * j) := by
  have hd : (2 : ℕ) ^ Nat.clog 2 D ≤ D ^ 2 := (pad_bounds (by omega : 0 < D)).2.trans
    (by rw [pow_two]; exact Nat.mul_le_mul_right _ hD)
  exact (Nat.pow_le_pow_left hd _).trans_eq (pow_mul ..).symm

def Input.round_up (P : Input F x y h D T R g W) (hD : 0 < D) :
    Input F x y h (2 ^ Nat.clog 2 D) T R g (2 * W) := by
  have low := (pad_bounds hD).1
  have high := (pad_bounds hD).2
  have low' : (D : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 D := by exact_mod_cast low
  have high' : (2 : ℝ) ^ Nat.clog 2 D ≤ 2 * (D : ℝ) := by exact_mod_cast high
  have hW : 0 ≤ W := (by positivity : (0 : ℝ) ≤ (univ.image P.place).card * D * T).trans P.occupied
  refine ⟨P.V, P.diagram, P.place, P.adj, P.sym, P.degree, P.edge, P.loopless, P.positive, P.width,
    P.mobile, P.ext, ?_, ?_, ?_, ?_, ?_, P.ranks⟩
  · have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left high'
      (by positivity : (0 : ℝ) ≤ (univ.image P.place).card)) (show (0 : ℝ) ≤ T by positivity)
    calc
      _ ≤ ((univ.image P.place).card : ℝ) * (2 * D) * T := by exact_mod_cast hx
      _ = 2 * ((univ.image P.place).card * D * T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left P.occupied (by norm_num)
  · have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left high'
      (by positivity : (0 : ℝ) ≤ Fintype.card {v // ¬P.mobile v})) (show (0 : ℝ) ≤ T by positivity)
    calc
      _ ≤ (Fintype.card {v // ¬P.mobile v} : ℝ) * (2 * D) * T := by exact_mod_cast hx
      _ = 2 * (Fintype.card {v // ¬P.mobile v} * D * T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left P.immobile (by norm_num)
  · exact fun p => (P.count p).trans (Nat.mul_le_mul_left _ low)
  · intro p
    refine (P.mass p).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low' (by norm_num)) (by positivity)
  · refine P.squares.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem Concentrated.of_round_up (P : Input F x y h D T R g W) {Q : LocalTerm F x y h u}
    (hD : 2 ≤ D) (hc : Concentrated (P.round_up (by omega)) Q C (Nat.clog 2 D) ℓ) :
    Concentrated P Q (2 * C) (Nat.clog 2 D) ℓ := by
  obtain ⟨low, high⟩ := pad_bounds (by omega : 0 < D)
  have low' : (D : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 D := by exact_mod_cast low
  have high' : (2 : ℝ) ^ Nat.clog 2 D ≤ 2 * (D : ℝ) := by exact_mod_cast high
  have powD := pad_power hD C
  refine ⟨hc.cells.trans (Nat.mul_le_mul_right _ powD), ?_, fun v => (hc.fullDegree v).trans powD,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun v => (hc.coreDegree v).trans (by omega)
  · calc
      _ ≤ (Fintype.card Q.freeze.Fixed : ℝ) * (2 : ℝ) ^ Nat.clog 2 D * T := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low' (by positivity)) (by positivity)
      _ ≤ C * (2 * W) := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hc.frozenCount
      _ = _ := by push_cast; ring
  · intro v
    have hv := hc.frozenMax v
    push_cast at hv ⊢
    exact hv.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left high'
      (by positivity)) (by positivity)).trans_eq (by ring))
  · exact hc.frozenSquare.trans_eq (by push_cast; ring)
  · intro v
    have nonneg : 0 ≤ Q.charge v.val := (Nat.cast_nonneg _).trans (Q.cover v.val)
    have hx : (D : ℝ) ^ ℓ ≤ ((2 : ℝ) ^ Nat.clog 2 D) ^ ℓ := pow_le_pow_left₀ (by positivity) low' _
    exact (mul_le_mul_of_nonneg_left hx nonneg).trans (by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hc.coreMax v)
  · exact hc.coreSum.trans_eq (by push_cast; ring)

theorem LocalExpansion.of_round_up [Field F] (P : Input F x y h D T R g W) {A : ℕ}
    (hD : 2 ≤ D) (hc : LocalExpansion (P.round_up (by omega)) u C (Nat.clog 2 D) ℓ A) :
    LocalExpansion P u (2 * C) (Nat.clog 2 D) ℓ A := by
  obtain ⟨I, _, Q, c, size, eval, geo⟩ := hc
  exact ⟨I, inferInstance, Q, c, size, eval, fun i => Concentrated.of_round_up P hD (geo i)⟩

/-- Taking an integral quotient loses at most a factor of two. -/
theorem floor_units {B T : ℕ} (hB : 0 < B) (ht : B ≤ T) :
    let u := T / B
    0 < u ∧ u * B ≤ T ∧ T ≤ 2 * u * B := by
  let u := T / B
  have hu : 0 < u := by
    change 1 ≤ T / B
    exact (Nat.le_div_iff_mul_le hB).mpr (by simpa using ht)
  have hupper : T ≤ (u + 1) * B := calc
    _ = T % B + B * u := (Nat.mod_add_div ..).symm
    _ ≤ B + B * u := Nat.add_le_add_right (Nat.mod_lt _ hB).le _
    _ = _ := by ring
  refine ⟨hu, Nat.div_mul_le_self .., hupper.trans (Nat.mul_le_mul_right _ (by omega))⟩

private theorem unit_bound {D T C : ℕ} (hD : 2 ≤ D)
    (ht : ((2 : ℕ) ^ Nat.clog 2 D) ^ C ≤ T) :
    ∃ u : ℕ, 0 < u ∧ u * ((2 : ℕ) ^ Nat.clog 2 D) ^ C ≤ T ∧ T ≤ u * D ^ (2 * C + 1) := by
  let B := ((2 : ℕ) ^ Nat.clog 2 D) ^ C
  let u := T / B
  obtain ⟨hu, lower, upper⟩ := floor_units (B:=B) (by unfold B; positivity) ht
  have last : 2 * B ≤ D ^ (2 * C + 1) := by
    rw [pow_succ]
    exact (Nat.mul_le_mul hD (pad_power hD C)).trans_eq (mul_comm ..)
  refine ⟨u, hu, lower, upper.trans ?_⟩
  calc
    _ = u * (2 * B) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ last

/-- The geometric expansion for all sufficiently large integral D.
The positive bundle floor is at least `T / D^(2*C+1)`. -/
theorem LocalLaw.arbitrary {k : Type} [Field k] {ℓ : ℕ} (law : LocalLaw k ℓ) (g : ℕ) (hg : 0 < g) :
    ∃ C : ℕ, ∀ᶠ D : ℕ in atTop, ∃ (A : ℕ) (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra k L),
      ∀ᶠ T : ℕ in atTop, ∃ R u : ℕ, 0 < R ∧ R * D ^ 2 ≤ T ∧ 0 < u ∧ T ≤ u * D ^ (2 * C + 1) ∧
        ∀ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra L K),
          A * (1 + T) ^ A ≤ Fintype.card K →
          ∀ (x y : Wire) (h : ℕ) (W : ℝ) (P : Input K x y h D T R g W),
            LocalExpansion P u (2 * C) (Nat.clog 2 D) ℓ A := by
  obtain ⟨C, hC⟩ := law g hg
  obtain ⟨j, hj⟩ := eventually_atTop.mp hC
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ((2 : ℕ) ^ j)] with D hD hd
  have hpos : 0 < D := by omega
  have hlog : j ≤ Nat.clog 2 D :=
    (Nat.pow_le_pow_iff_right (by decide)).mp (hd.trans (pad_bounds hpos).1)
  obtain ⟨A, L, _, _, _, hT⟩ := hj _ hlog
  refine ⟨A, L, inferInstance, inferInstance, inferInstance, ?_⟩
  filter_upwards [hT, eventually_ge_atTop (((2 : ℕ) ^ Nat.clog 2 D) ^ C)] with T choose ht
  obtain ⟨R, hR, hbudget, run⟩ := choose
  obtain ⟨u, hu, hw, low⟩ := unit_bound hD ht
  have hh : R * D ^ 2 ≤ T := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pad_bounds hpos).1 _)).trans hbudget
  refine ⟨R, u, hR, hh, hu, low, ?_⟩
  intro K _ _ _ hcard x y h W P
  exact LocalExpansion.of_round_up P hD (run K inferInstance inferInstance inferInstance hcard
    u hu hw x y h (2 * W) (P.round_up hpos))

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # Returning to the arity scale before bundle padding -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h D T R r g u C d ℓ A : ℕ} {W : ℝ}
  (P : Input F x y h D T R g W)
  (hr₀ : 0 < r) (hD : 400 * (g + 1) ≤ D) (hr : r * D ^ 2 ≤ 2 * T)

theorem Concentrated.of_packetize {Q : LocalTerm F x y h u}
    (hc : Concentrated (P.packetize r hr₀ hD hr) Q C d (ℓ + 1)) :
    Concentrated P Q (202 * C) d ℓ := by
  have hD₂ : 2 ≤ D := by omega
  have hD₀ : 0 < D := by omega
  have hd : (2 : ℝ) ≤ D := by exact_mod_cast hD₂
  have Wnonneg : 0 ≤ W := (by positivity : 0 ≤ ((univ.image P.place).card : ℝ) * D * T).trans P.occupied
  have hCW : 0 ≤ (C : ℝ) * W := by positivity
  have hPow : D ^ C ≤ D ^ (202 * C) := Nat.pow_le_pow_right hD₀ (by omega)
  refine ⟨hc.cells.trans (Nat.mul_le_mul_right _ hPow), fun v => (hc.coreDegree v).trans (by omega),
    fun v => (hc.fullDegree v).trans hPow, ?_, ?_, ?_, ?_, ?_⟩
  · have h₁ := hc.frozenCount
    have h₂ : 0 ≤ (Fintype.card Q.freeze.Fixed : ℝ) * D * T := by positivity
    push_cast at h₁ ⊢
    nlinarith only [h₁, h₂, hCW]
  · intro v
    have h₁ := hc.frozenMax v
    have h₂ : 0 ≤ (C : ℝ) * D * T := by positivity
    push_cast at h₁ ⊢
    nlinarith only [h₁, h₂]
  · exact hc.frozenSquare.trans_eq (by push_cast; ring)
  · intro v
    have h₁ := hc.coreMax v
    have h₂ : 0 ≤ Q.charge v.val := (Nat.cast_nonneg _).trans (Q.cover v.val)
    have h₃ := mul_le_mul_of_nonneg_left hd (show 0 ≤ Q.charge v.val * (D : ℝ) ^ ℓ by positivity)
    rw [pow_succ] at h₁
    push_cast at h₁
    linarith only [h₁, h₃]
  · refine hc.coreSum.trans ?_
    push_cast
    have h : (C : ℝ) * (101 * W) ≤ 202 * C * W := by nlinarith only [hCW]
    exact mul_le_mul_of_nonneg_right h (by positivity)

theorem LocalExpansion.of_packetize
    (hc : LocalExpansion (P.packetize r hr₀ hD hr) u C d (ℓ + 1) A) :
    LocalExpansion P u (202 * C) d ℓ (2 * A) := by
  obtain ⟨I, _, Q, c, hN, hEval, hGeo⟩ := hc
  refine ⟨I, inferInstance, Q, c, ?_, ?_, fun i => Concentrated.of_packetize P hr₀ hD hr (hGeo i)⟩
  · have hL : Nat.clog 2 (2 * T + 1) ≤ Nat.clog 2 (T + 1) + 1 := by
      apply Nat.clog_le_of_le_pow
      rw [pow_succ]
      have h := Nat.le_pow_clog (by decide : 1 < 2) (T + 1)
      omega
    have hA : A * (1 + Nat.clog 2 (2 * T + 1)) ≤ (2 * A) * (1 + Nat.clog 2 (T + 1)) := calc
      _ ≤ A * (2 * (1 + Nat.clog 2 (T + 1))) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
    exact hN.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hA))
  · intro a b
    exact (hEval a b).trans (congrFun (congrFun (P.packetize_eval r hr₀ hD hr) a) b)

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # The total frozen arity in a concentration summand -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Finset
open scoped Classical

variable {F : Type} {x y : Wire} {h D T R g u C d ℓ : ℕ} {W : ℝ}
  {P : Input F x y h D T R g W} {Q : LocalTerm F x y h u}

theorem Concentrated.frozen_total (hc : Concentrated P Q C d ℓ)
    (hD : 0 < D) (hT : 0 < T) :
    (∑ v : Q.freeze.Fixed, Q.charge v.val) ≤ (C : ℝ) * W / Real.sqrt D := by
  let r : ℝ := (C : ℝ) * W
  let a : Q.freeze.Fixed → ℝ := fun v => Q.charge v.val
  let n : ℝ := Fintype.card Q.freeze.Fixed
  let S := ∑ v, (a v) ^ 2
  have hW := (show (0 : ℝ) ≤ (univ.image P.place).card * D * T by positivity).trans P.occupied
  have hr : 0 ≤ r := by unfold r; positivity
  have hd : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have ht : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hc₁ : n ≤ r / ((D : ℝ) * T) := by
    apply (le_div_iff₀ (mul_pos hd ht)).mpr
    rw [← mul_assoc]
    exact hc.frozenCount
  have hc₂ : S ≤ r * T := hc.frozenSquare
  have hs : 0 ≤ S := by unfold S; positivity
  have hs' : 0 ≤ ∑ v, a v :=
    sum_nonneg fun v _ => (Nat.cast_nonneg _).trans (Q.cover v.val)
  apply (sq_le_sq₀ hs' (div_nonneg hr (Real.sqrt_nonneg _))).mp
  change (∑ v, a v) ^ 2 ≤ (r / Real.sqrt D) ^ 2
  calc
    _ ≤ n * S := by
      simpa only [card_univ] using (sq_sum_le_card_mul_sum_sq (s := univ) (f := a))
    _ ≤ (r / ((D : ℝ) * T)) * (r * T) :=
      mul_le_mul hc₁ hc₂ hs (by positivity)
    _ = r ^ 2 / (D : ℝ) := by
      field_simp [ne_of_gt hd, ne_of_gt ht]
    _ = _ := by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-!
# Common record format for a family of round states

Different states may have different diagrams. A stage acts on their
encodings, allowing the controller to inspect the short records and
carry the exposed bits independently.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Assembly Coloring

structure Layer (F : Type) [Field F] (x y : Wire) where
  template : Template F
  volume : ℕ
  height : ℕ
  State : Type 1
  board : State → Board F x y template.scheme.h
  data : State → template.format.obj
  presents : ∀ i, template.Presents (data i) (board i)
  fits : ∀ i, template.scheme.Fits (data i).1 volume height

namespace Layer
variable {F : Type} [Field F] {x y : Wire} (P : Layer F x y)

abbrev graph (i : P.State) := (P.board i).diagram

abbrev encoding : Encoding P.graph where
  scheme := P.template.scheme
  volume := P.volume
  height := P.height
  extra := .vec P.template.scheme.m P.template.header
  data i := (P.data i).2
  rows i := (P.data i).1
  presents i := (P.presents i).pres
  fits := P.fits

abbrev snapshot := P.encoding.snapshot

theorem width : P.snapshot.port.width ≤ P.template.format.width + (P.height + 1) * (2 * P.volume) := by
  change (P.template.format.pair (Fmt.payload _ P.volume P.height)).width ≤ _
  rw [Format.width_pair]
  exact Nat.add_le_add_left (Fmt.width_payload _ _ _) _

/-- Scalar-only stations have had their entries pulled into the branch
weight. This permits discarding them when packing live atoms. -/
def Neutral : Prop :=
  ∀ i v, (P.graph i).arity v = 0 → ∀ z, Transcript.sample ((P.graph i).table v) z = 1

def Loopless : Prop :=
  ∀ i (e : (P.graph i).E), (P.graph i).source e ≠ (P.graph i).target e

def Ready (D T : ℕ) (L θ : ℝ) : Prop :=
  P.template.scheme.k = 0 ∧ P.Neutral ∧ ∀ i, (P.board i).Ready 5 D T L θ

theorem installation {k : Val x → Val y → F} {d u n m : ℕ} {L : Finset (Table F)}
    (R Q : Layer F (copies x d) (copies y d)) (i : R.State)
    (z : F) (h : (fun x y => z * (R.graph i).eval x y) = power k d) (hu : 3 ≤ u)
    (run : Transforms F u L R.snapshot Q.snapshot n)
    (stop : Finishes F u L Q.snapshot m) :
    ∃ I : Installation k d, I.labels = L ∧ I.u = u ∧
      I.cost ≤ 140 * (R.snapshot.port.width + d * (wd x + wd y)) + n + m + 1 := by
  let v := 4 * (wd (copies x d) + wd (copies y d) + 34 * R.encoding.port.width)
  let A : Installation k d :=
    ⟨u, hu, L, R.snapshot, Q.snapshot, i, z, h, v, n, m, R.encoding.start hu i, run, stop⟩
  refine ⟨A, rfl, rfl, ?_⟩
  change v + (n + m) + 4 * (d * wd y) + 1 ≤ 140 * (R.encoding.port.width + d * (wd x + wd y)) + n + m + 1
  simp only [v, wd_copies, mul_add]
  omega

end Layer
end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-!
# An encoded contraction with a frozen border

Physical load and the exponent on the full degree are fixed before
choosing the degree of the input graph. Circuit exponents may depend
on this degree. The dependence of the new label width on the old
width is linear, so successive rounds can reuse the labels.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly Packing

variable {F : Type} [Field F] {T : Template F} {x y : Wire}

structure Bound where
  load : ℝ
  width : ℝ
  mass : ℝ

structure Prices (F : Type) [Field F] where
  w : ℕ
  power : ℕ
  W : ℕ
  tag : ∀ j v, 1 ≤ j → j ≤ w → w ^ power ≤ v → ∃ s ≤ W * (2 ^ j * v), Radix.Tag F j v s

structure BorderLimit (F : Type) (x y : Wire) where
  denom : ℕ
  discount : ℕ
  cap : ℕ
  total : ℝ
  test : (C : Type) → [Fintype C] → (a b : Wire) → Fringe a b C → Border F C x y a b → Prop

variable {u v z : ℕ} (A : Attachment T) (L : BorderLimit F x y)

structure Ready (z Δ C : ℕ) (P : Bound) (s : Attachment.Data A x y u) : Prop where
  neutral : s.Neutral
  live : Nonempty s.G.V
  simple : Δ ≤ 3 → ∀ e, s.G.src e ≠ s.G.dst e
  span : ∀ j, u ≤ s.q.core.post.toPresentation.borderWidth j
  parallel : ∀ i, z ≤ s.G.parallelBits i
  scale : s.L.scale = 1 / (L.denom : ℝ)
  discount : s.L.discount = L.discount
  cap : s.L.cap = L.cap
  total : s.L.Z ≤ L.total
  charge : ∀ i, ∃ n : ℕ, z ≤ n ∧ s.L.charge i = n
  test : L.test s.T s.a s.b s.L s.Z
  bounded : s.G.Bounded Δ C P.load
  width : (s.G.X : ℝ) ≤ P.width
  mass : (s.G.mass : ℝ) ≤ P.mass

abbrev frame (u z payload Δ C : ℕ) (P : Bound) :=
  A.frame x y u payload (Ready A L z Δ C P)

def base (r z payload : ℕ) :=
  100 + 2 ^ r + T.scheme.h + Nat.clog 2 (1 + z) + 2 ^ A.k + 2 ^ A.e + 2 ^ T.scheme.e + payload +
    Nat.clog 2 (1 + T.scheme.ℓ + A.ℓ)

def short (r z payload : ℕ) := base A r z payload + T.scheme.ℓ + A.ℓ + T.count

def size (p : Prices F) (r z payload H : ℕ) :=
  let R := short A r z payload
  2 ^ T.scheme.m * (100 + p.w + p.w ^ p.power + p.W + R) ^ H +
    2 ^ (T.scheme.m + T.scheme.h) * (R + p.W) ^ H + (wd x + wd y) * (100 + payload + p.W) ^ H

def after (P : Bound) (K : ℕ) (ρ c σ : ℝ) : Bound :=
  ⟨K * P.load, ρ * P.width + c * (L.total + σ), P.mass + 2 * P.width⟩

structure Input (P : Bound) (p : Prices F) (r b u v z payload d B K H : ℕ)
    (σ : ℝ) : Prop where
  units : u = b * v
  zpos : 0 < z
  vpos : z ≤ v
  load : (u : ℝ) ≤ P.load
  ceiling : P.load ≤ B * z
  denom : 0 < L.denom
  scale : L.denom ≤ B
  discount : 2 ^ L.discount ≤ B
  total : 0 ≤ L.total
  group : r ≤ T.scheme.h
  room : K ≤ 2 ^ r
  degree : T.scheme.d ≤ d
  full : T.full = true
  single : T.scheme.k = 0
  positive : 0 < H
  alphabet : Nat.clog 2 (Nat.card F) ≤ 2 ^ r
  four : 4 * T.scheme.h ≤ T.scheme.m
  small : (short A r z payload) ^ H ≤ T.scheme.m
  upper : 2 * T.scheme.m ≤ p.w
  width : 0 ≤ P.width
  mass : 0 ≤ P.mass
  history : P.mass + 2 * P.width ≤ L.cap
  slack : (K : ℝ) * P.load * (2 ^ (T.scheme.m + T.scheme.h) : ℕ) ≤ σ * (2 : ℝ) ^ r

structure Output (P : Bound) (p : Prices F) (r u v z payload Δ Δ' C C' K H : ℕ)
    (ρ c σ : ℝ) where
  next : Template F
  pack : Attachment next
  height : next.scheme.h + r = T.scheme.h
  lower : T.scheme.m ≤ next.scheme.m
  upper : next.scheme.m ≤ T.scheme.m + r + K
  degree : next.scheme.d ≤ H
  full : next.full = true
  single : next.scheme.k = 0
  spans : 2 ^ next.scheme.e ≤ H
  stations : pack.k ≤ A.k + r + K
  outer : 2 ^ pack.e ≤ 2 ^ A.e + H
  counters : next.count ≤ (base A r z payload) ^ H
  labels : next.scheme.ℓ + pack.ℓ ≤ H * (T.scheme.ℓ + A.ℓ) + (base A r z payload) ^ H
  keys : Finset (Table F)
  few : keys.card ≤ (short A r z payload) ^ H
  transfer : Transforms F ((short A r z payload) ^ H) keys
    (frame A L u z payload Δ C P) (frame pack L v z payload Δ' C' (after L P K ρ c σ))
    (size (x := x) (y := y) A p r z payload H)

def Phase (k : Type) [Field k] (Δ Δ' b e K : ℕ) (ρ c : ℝ) : Prop :=
  ∀ C d B, Δ ≤ C → ∃ H, 0 < H ∧ ∀ (F : Type) [Field F] [Fintype F] [Algebra k F]
    {x y : Wire} {T : Template F} (A : Attachment T) (L : BorderLimit F x y)
    (P : Bound) (p : Prices F) (r u v z payload : ℕ) (σ : ℝ),
    Input A L P p r b u v z payload d B K H σ →
    Nonempty (Output A L P p r u v z payload Δ Δ' C (C ^ e) K H ρ c σ)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-! # Shorter payloads may use a padded tag above the price threshold -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Prices
open Coloring Assembly

variable {F : Type} [Field F] (p : Prices F)

def fee (j v : ℕ) := 1000 * (1 + p.W) * 2 ^ j * (v + 1 + p.w ^ p.power)

theorem access {u j : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) (hj : 1 ≤ j) (hw : j ≤ p.w) (v : ℕ) :
    Access F u L j v (p.fee j v) := by
  let x := v + p.w ^ p.power
  obtain ⟨s, hs, tag⟩ := p.tag j x hj hw (Nat.le_add_left ..)
  intro A ha
  have h := Access.tag (L := L) hu tag A (ha.trans (Nat.le_add_right ..))
  refine h.mono (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hs) _) ?_)
  have h' (x W j a v : ℕ) :
      4 * (W * (a * (v + x))) + 1000 * a * (j + (v + x) + 1) ≤
        4 * (1000 * (1 + W) * a * (v + 1 + x)) + 1000 * a * (j + v + 1) := by ring_nf; omega
  exact h' _ _ _ _ _

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Prices
end

/-! # The common grouping for a layer of boards -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Packing

variable {F : Type} [Field F] {x y : Wire} {a H T R : ℕ} {θ L : ℝ}
    (P : Layer F x y) (b : P.template.Binning a H T R θ)

def trial (hp : P.Ready H T L θ) (hn : P.Loopless)
    (hs : ∀ i, ((P.board i).seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (P.template.scheme.h - a))
    (he : ((wd x + wd y : ℕ) : ℝ) * H ≤ L) (i : P.State) : b.Trial (P.presents i) L where
  ready := hp.2.2 i
  slack := hs i
  ext := he
  neutral := hp.2.1 i
  loopless := hn i
  plan := ((P.presents i).plan b.ha (by decide) b.pos b.hT (hp.2.2 i)).some

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

/-! # A snapshot of the local inputs after grouping a layer -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Packing

variable {F : Type} [Field F] {x y : Wire} {a H T R : ℕ} {θ L : ℝ}
    (P : Layer F x y) (b : P.template.Binning a H T R θ)
    (t : ∀ i, b.Trial (P.presents i) L)

abbrev groupedVolume := 2 ^ b.target.m + wd x + wd y

def grouped (q : ℕ) : Snapshot.{1} F x y where
  state := P.State
  eval i := ((t i).normal q).diagram.eval
  port := b.target.format.pair (Fmt.payload b.target.m (P.groupedVolume b) P.height)
  encode i a c := (b.data (P.data i), b.target.store _ ((t i).fits (P.fits i)) ((t i).order.exterior a c))

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

/-! # A grouped input with the original one-step host graph marked -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Packing

variable {F : Type} [Field F] {x y : Wire} {a H T R : ℕ} {θ L : ℝ}
    (P : Layer F x y) (b : P.template.Binning a H T R θ)
    (t : ∀ i, b.Trial (P.presents i) L)

def masked (q : ℕ) : Snapshot.{1} F x y where
  state := P.State
  eval i := ((t i).normal q).diagram.eval
  port := b.target.format.pair (b.Flags.pair (Fmt.payload b.target.m (P.groupedVolume b) P.height))
  encode i a c := (b.data (P.data i), b.status (P.data i), ((P.grouped b t q).encode i a c).2)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Assembly.Prepare.Rate.Network -/

/-!
# Transmitting the grouped sheets

The election reads short counters. One additional exchange carries
all block sheets as a single record per host.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)
local notation "n" => D.scheme.h - a
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "q" => ((d + 1) * n)
local notation "Bin" => D.Binning a H T R θ

abbrev Elected (_ : Bin) := Format.vec (m + a) (Group.Labels n)
abbrev stack (_ : Bin) := Format.vec a (D.Sheet n)
abbrev Bank := Fmt.bank m d b.stack
abbrev Remote := Format.vec m (.vec d b.stack)
abbrev cutoff (_ : Bin) := (H : ℝ) * T / 2

def tagKeys := Group.keys F q n D.count 5 5 (D.relative 1 b.cutoff)
abbrev tagArity (_ : Bin) := Group.arity q n D.count
abbrev tagCap (_ : Bin) := (Group.Parcel d a n D.count).width
abbrev tagDepth (_ : Bin) := m + q
abbrev sheetDepth (_ : Bin) := m + d

def preBank (s : (D.format.pair b.Elected).obj) : b.Bank.obj := fun i =>
  (D.nav s.1 i, fun l j =>
    let t := D.position a b.ha.le l j
    ((s.1.1 i).2 t, D.counter s.1 i t, s.2 ((Match.rowIndex m a).symm (i, l)) j))

private theorem preBank_net :
    Circuit F (D.format.pair b.Elected) b.Bank b.preBank ((D.format.pair b.Elected).width + 2 * b.Bank.width) := by
  let f : b.Bank.pins → (D.format.pair b.Elected).pins
    | (i, .inl h) => .inl (.inl (i, .inl h))
    | (i, .inr (l, j, .inl h)) => .inl (.inl (i, .inr (D.position a b.ha.le l j, h)))
    | (i, .inr (l, j, .inr (.inl h))) => .inl (.inr (i, .inr (.inr (D.position a b.ha.le l j, h))))
    | (i, .inr (l, j, .inr (.inr h))) => .inr ((Match.rowIndex m a).symm (i, l), j, h)
  apply Circuit.project f
  rintro x ⟨i, h|⟨l, j, h|h|h⟩⟩ <;> rfl

def bank (s : D.format.obj) : b.Bank.obj := fun i => (D.nav s i, D.sheet a b.ha 5 H T s i)
def banks (s : D.format.obj) : (b.Bank.pair b.Remote).obj := (b.bank s, Fmt.gather b.stack (b.bank s))

def bankCost (p t : ℕ) :=
  100 * (D.format.width + (D.groupInput a).width + b.Elected.width + b.Bank.width) +
  Group.patchCost m d a n D.count b.tagCap p + Group.cost (m + a) q n D.count +
    gatherCost m d b.stack.width t

variable {u p t : ℕ} {L : Set (Table F)} {I : Type*}

theorem banks_net (hu : 3 ≤ u) (hg : Access F u L b.tagDepth b.tagCap p)
    (hs : Access F u L b.sheetDepth b.stack.width t)
    (ha : b.tagArity ≤ u) (hk : (b.tagKeys : Set _) ⊆ L) (X : I → D.format.obj)
    (recip : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (X i).1) :
    Computes F u L D.format (b.Bank.pair b.Remote) X (b.banks ∘ X) (fun _ => 1) (b.bankCost p t) := by
  let Y := D.groups a b.ha.le ∘ X
  have prep := Computes.of_map (x := X) (y := Y) (Map.circuit (L := L) hu (D.groups_circuit a b.ha.le))
    (fun _ => rfl)
  have elect := prep.comp (Group.labels_net hu (Nat.sub_pos_of_lt b.ha) hg le_rfl Y recip ha hk)
  let Z := b.bank ∘ X
  have keep := Computes.of_map (x := X) (y := X) (Map.circuit (L := L) hu (Circuit.id F D.format)) (fun _ => rfl)
  have get := (keep.pair hu elect).comp
    (Computes.of_map (y := Z) (Map.circuit hu b.preBank_net) (fun _ => rfl))
  have back := Computes.of_map (x := Z) (y := Z) (Map.circuit (L := L) hu (Circuit.id F b.Bank)) (fun _ => rfl)
  have all := get.comp (back.pair hu (gather_neighbors b.stack hu hs le_rfl Z recip))
  simp only [one_mul] at all
  refine all.mono ?_
  unfold bankCost
  rw [Format.width_pair D.format b.Elected]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

/-! # Preparing common navigation data for short lookups -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)
local notation "n" => D.scheme.h - a
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "M" => D.childM a
local notation "e" => D.childD a 5
local notation "Bin" => D.Binning a H T R θ

abbrev Nav (_ : Bin) := Neighborhood.Rows M e
abbrev Prior (_ : Bin) := Neighborhood.Rows m (d + 1)
abbrev Mask (_ : Bin) := Neighborhood.Mask m ((d + 1) + (n + 1)) e

def prior (s : D.format.obj) : b.Prior.obj := fun v j =>
  let q := (Pattern.tag d).symm j
  if q.1 then v else D.nav s v q.2

omit [Field F] in
theorem prior_self (s : D.format.obj) (v : B m) : b.prior s v (Pattern.tag d (true, 0)) = v := by
  simp [prior]

omit [Field F] in
theorem prior_peer (s : D.format.obj) (v : B m) (j : B d) :
    b.prior s v (Pattern.tag d (false, j)) = D.nav s v j := by simp [prior]

def mask (s : D.format.obj) : b.Mask.obj := Child.mask (b.prior s) (D.binNav a b.ha 5 s)
def links (s : D.format.obj) : (b.Nav.pair b.Mask).obj := (D.binNav a b.ha 5 s, b.mask s)

private theorem prior_net : Circuit F D.format b.Prior b.prior (D.format.width + 34 * b.Prior.width) := by
  have hd : Install.Depends (b.Prior.code ∘ b.prior ∘ D.format.code.symm) 1 := by
    rintro ⟨v, j, i⟩
    obtain ⟨⟨f, k⟩, rfl⟩ := (Pattern.tag d).surjective j
    cases f
    · let t : D.format.pins := .inl (v, .inl (k, i))
      refine ⟨{t}, by simp, fun x y he => ?_⟩
      change (Format.addr m).code (b.prior (D.format.code.symm x) v (Pattern.tag d (false, k))) i =
        (Format.addr m).code (b.prior (D.format.code.symm y) v (Pattern.tag d (false, k))) i
      rw [prior_peer, prior_peer]
      exact (congrFun (D.format.code.apply_symm_apply x) t).trans
        ((he t (by simp)).trans (congrFun (D.format.code.apply_symm_apply y) t).symm)
    · refine ⟨∅, by simp, fun x y _ => ?_⟩
      change (Format.addr m).code (b.prior (D.format.code.symm x) v (Pattern.tag d (true, k))) i =
        (Format.addr m).code (b.prior (D.format.code.symm y) v (Pattern.tag d (true, k))) i
      simp only [prior, Equiv.symm_apply_apply, ite_true]
  exact hd.bnet F

abbrev precision (_ : Bin) := M + 2 ^ ((d + 1) + (n + 1)) + 2 ^ e
def linkCost := 12 * D.format.width + 34 * b.Prior.width + 2 * (D.navCost a e) + 2 ^ M * (100 + b.precision) ^ 40

theorem links_net : Circuit F D.format (b.Nav.pair b.Mask) b.links b.linkCost := by
  have nav : Circuit F D.format b.Nav (D.binNav a b.ha 5) (D.navCost a e) := D.nav_net a b.ha.le false 5
  have hm : M ≤ b.precision := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hp : 2 ^ ((d + 1) + (n + 1)) ≤ b.precision := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hq : 2 ^ e ≤ b.precision := Nat.le_add_left _ _
  obtain ⟨k, hk, hc⟩ := Child.cheap_mask F («m» := m) («e» := n + 1) hm hp hq
  have h : k ≤ 2 ^ M * (100 + b.precision) ^ 40 := (Nat.le_add_left _ _).trans hc
  refine (nav.pair ((b.prior_net.pair nav).comp hk)).mono ?_
  unfold linkCost
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

/-! # Cost of writing host status and direct adjacency flags -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)
local notation "n" => D.scheme.h - a
local notation "m" => b.target.m
local notation "d" => b.target.d
local notation "N" => D.scheme.d + Child.width n 5
local notation "t" => (m + 2 ^ d)
local notation "cost" => D.navCost a d

private theorem small : 2 ^ N ≤ 2 ^ d :=
  Nat.pow_le_pow_right (by decide) (by change N ≤ (N + 1) * 3; omega)

private theorem charge (x : ℕ) (hx : x ≤ (100 + t) ^ 201) : 2 ^ m * x ≤ cost :=
  (Nat.mul_le_mul_left _ hx).trans (Nat.le_add_left _ _)

theorem flags_bound : b.Flags.width ≤ cost := by
  rw [Flags, Format.width_vec, Format.width_pair, Format.width_vec, Format.width_bit, mul_one]
  refine b.charge _ ((show 1 + 2 ^ d ≤ 100 + t by omega).trans ?_)
  exact Nat.le_self_pow (by decide) _

private theorem step_bound : (Neighborhood.Rows m N).width ≤ cost := by
  rw [Neighborhood.Rows, Format.width_vec, Format.width_vec, Format.width_addr]
  have hp := Nat.zero_le (2 ^ d)
  refine b.charge _ (le_trans ?_ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 201)))
  rw [pow_two]
  exact Nat.mul_le_mul (b.small.trans (by omega)) (by omega)

private theorem step_net : Circuit F D.format (Neighborhood.Rows m N) b.step (100 * cost) := by
  have start := (D.groups_circuit a b.ha.le).comp (Child.fromGroup_circuit F false)
  have walk : Circuit F (Child.Input D.scheme.m D.scheme.d) (Neighborhood.Rows m N) (Child.step n 5)
      ((Child.Input D.scheme.m D.scheme.d).width + 68 * (Neighborhood.Rows m N).width) :=
    Child.step_depends.bnet F
  refine (start.comp walk).mono ?_
  have h := b.step_bound
  unfold Template.navCost Template.groupInput at h ⊢
  omega

private abbrev Adj := Format.vec m (.vec d .bit)
private abbrev Raw := (D.Status a).pair b.Adj
private def pair (x : b.Raw.obj) : b.Flags.obj := fun v => (x.1 v, x.2 v)

private theorem pair_net : Circuit F b.Raw b.Flags b.pair (3 * b.Flags.width) := by
  have h : Circuit F b.Raw b.Flags b.pair (b.Raw.width + 2 * b.Flags.width) := by
    apply Circuit.project (fun (j : b.Flags.pins) => Sum.map (fun i => (j.1, i)) (fun i => (j.1, i)) j.2)
    rintro x ⟨i, j|j⟩ <;> rfl
  have he : b.Raw.width = b.Flags.width := by
    change (Format.pair (.vec m .bit) (.vec m (.vec d .bit))).width = _
    simp only [Flags, Format.width_pair, Format.width_vec, mul_add]
  exact h.mono (by omega)

theorem status_net : Circuit F D.format b.Flags b.status (200 * cost) := by
  have hnav : Circuit F D.format (Neighborhood.Rows m d) (D.binNav a b.ha 5) cost :=
    D.nav_net a b.ha.le false 5
  obtain ⟨s, g, hg⟩ := Child.cheap_coreFlags F (Nat.le_add_right m (2 ^ d)) (Nat.le_add_left (2 ^ d) m)
    (b.small.trans (Nat.le_add_left _ _))
  have hb : s ≤ cost := (le_trans (Nat.le_add_left _ _) hg).trans
    (b.charge _ (Nat.pow_le_pow_right (by positivity) (by decide)))
  have ha := (hnav.pair b.step_net).comp (g.mono hb)
  have hh := ((D.status_net a).pair ha).comp b.pair_net
  have h₁ : (D.Status a).width ≤ b.Flags.width := by
    change (Format.vec m .bit).width ≤ _
    simp only [Flags, Format.width_pair, Format.width_vec]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  have h₂ := b.flags_bound
  have h₃ : D.format.width ≤ cost := by unfold navCost; omega
  have eq : b.pair ∘ (fun i => (D.childLive a i,
      Child.coreFlags (D.binNav a b.ha 5 i) (b.step i))) = b.status := by
    funext i v; simp only [Function.comp_apply, pair, status]
  rw [← eq]
  simp only [Function.comp_def] at hh ⊢
  refine hh.mono ?_
  unfold Template.statusCost
  have same : cost = D.navCost a (D.childD a 5) := rfl
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

/-! # One standardized local lookup per child occurrence -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring BatchDescent
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)
local notation "n" => D.scheme.h - a
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "M" => D.childM a
local notation "e" => D.childD a 5
local notation "Bin" => D.Binning a H T R θ
local notation "orig" => Match.rowIndex m (n + 1)
local notation "pre" => Equiv.symm (Match.rowIndex (d + 1) (n + 1))

abbrev View := (b.Bank.pair b.Remote).pair (b.Nav.pair b.Mask)
abbrev Tile (_ : Bin) :=
  Format.pair (.addr (n + 1)) (.pair (.addr a) (.pair (D.Sheet n)
    (.pair (.vec d (D.Sheet n)) (.vec d (.vec (n + 1) (.vec e .bit))))))
abbrev Fields := Format.pair (.addr b.target.ℓ) (.vec b.target.k (.vec b.target.e (Trail.pointer D.scheme 0)))
abbrev Rows (_ : Bin) := Fmt.rows M e a
abbrev Output := b.target.format.pair (Trail.controls D.scheme b.target 0)

def view (r : D.format.obj) : b.View.obj := (b.banks r, b.links r)

def tiles (v : b.View.obj) : (b.Rows b.Tile).obj := fun i =>
  (v.2.1 i, fun l =>
    let j := (orig i).1
    let z := (orig i).2
    (z, l, (v.1.1 j).2 l, fun s => v.1.2 j s l,
      fun s t k => v.2.2 j (pre (Pattern.tag d (true, 0), z)) k (pre (Pattern.tag d (false, s), t))))

def label (v : b.Tile.obj) : B b.target.ℓ :=
  (Parcel.record D.scheme e (Sheet.slots H) b.depth).serial
    (Sheet.record D v.2.2.1 H T b.pos b.depth e v.2.2.2.1
      (fun _ s t => Child.select (v.2.2.2.2 s t)) v.1)

def issue (v : b.Tile.obj) : b.Fields.obj :=
  (b.label v, fun i j => Trail.point D.scheme (b.marked v.2.2.1 v.1 v.2.1 (b.label v) i j))

def deliver (s : (b.Rows b.Fields).obj) : b.Output.obj :=
  (fun i => ((s i).1, fun l => ((s i).2 l).1), fun i l => ((s i).2 l).2)

def result (s : D.format.obj) : b.Output.obj := (b.data s, (b.move s).commands)

omit [Field F] in
private theorem record_congr {v k : ℕ} (sheet : (D.Sheet v).obj) (u : ℕ) (hH : 0 < H)
    (near : B D.scheme.d → (D.Sheet v).obj) (x y : B (v + 1) → B D.scheme.d → B (v + 1) → B k)
    (z : B (v + 1)) (he : ∀ s t, x z s t = y z s t) :
    Sheet.record D sheet H T hH u k near x z = Sheet.record D sheet H T hH u k near y z := by
  funext i
  unfold Sheet.record
  cases h : Sheet.find D sheet u z i with
  | none => rfl
  | some j =>
    have ht := (Sheet.find_spec _ _ _ _ _ _ h).2.1
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change Sheet.target D sheet H T hH u k near x j = Sheet.target D sheet H T hH u k near y j
    funext s
    unfold Sheet.target
    cases (D.scheme.decode (sheet j).1).peer 0 s with
    | none => rfl
    | some t => simp only [ht, he]

private theorem label_eq (r : D.format.obj) (i : B M) (l : B a) :
    b.label ((b.tiles (b.view r) i).2 l) = (b.data r i).2 l := by
  let y := orig i
  let page := D.sheet a b.ha 5 H T r
  let near := fun s => page (D.nav r y.1 s) l
  let nav := D.binNav a b.ha 5 r
  let raw := fun z s t => Child.index nav ((orig).symm (y.1, z)) ((orig).symm (D.nav r y.1 s, t))
  let short := fun (_ : B (n + 1)) s t => Child.select
    (fun k => b.mask r y.1 (pre (Pattern.tag d (true, 0), y.2)) k (pre (Pattern.tag d (false, s), t)))
  have he (s : B d) (t : B (n + 1)) : short y.2 s t = raw y.2 s t := by
    have h := Child.index_eq (b.prior r) nav y.1 (Pattern.tag d (true, 0)) (Pattern.tag d (false, s)) y.2 t
    rw [b.prior_self, b.prior_peer] at h
    exact h.symm
  let code := (Parcel.record D.scheme e (Sheet.slots H) b.depth).serial
  simp only [label, tiles, view, banks, links, bank, Fmt.gather, data, frame, Parcel.encode, childFrame]
  change code (Sheet.record D (page y.1 l) H T b.pos b.depth e near short y.2) =
    code (Sheet.record D (page y.1 l) H T b.pos b.depth e near raw y.2)
  exact congrArg code (record_congr _ _ b.pos _ _ _ _ he)

theorem issued (r : D.format.obj) :
    b.deliver (Fmt.update b.issue (b.tiles (b.view r))) = b.result r := by
  simp only [deliver, Fmt.update, issue, result]
  apply Prod.ext
  · funext i
    exact Prod.ext rfl (funext fun j => b.label_eq r i j)
  · funext i l j s
    let t := (b.tiles (b.view r) i).2 l
    change Trail.point _ (b.marked t.2.2.1 t.1 t.2.1 (b.label t) j s) = _
    rw [show b.label t = _ from b.label_eq r i l]
    simp only [move, Trail.Move.commands, t, tiles, view, banks, bank]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

/-! # The network computing grouped labels and exterior predecessors -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring BatchDescent
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)
local notation "n" => D.scheme.h - a
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "M" => D.childM a
local notation "e" => D.childD a 5
local notation "Bin" => D.Binning a H T R θ
local notation "orig" => Match.rowIndex m (n + 1)
local notation "pre" => Equiv.symm (Match.rowIndex (d + 1) (n + 1))

private theorem tiles_net :
    Circuit F b.View (b.Rows b.Tile) b.tiles (b.View.width + 34 * (b.Rows b.Tile).width) := by
  let X := b.View
  let Y := b.Rows b.Tile
  have h : Install.Depends (Y.code ∘ b.tiles ∘ X.code.symm) 1 := by
    have pin (i : Y.pins) (j : X.pins) (he : ∀ t, Y.code (b.tiles t) i = X.code t j) :
        ∃ s : Finset X.pins, s.card ≤ 1 ∧ ∀ x y, (∀ l ∈ s, x l = y l) →
          (Y.code ∘ b.tiles ∘ X.code.symm) x i = (Y.code ∘ b.tiles ∘ X.code.symm) y i := by
      refine ⟨{j}, by simp, fun x y h => ?_⟩
      simp only [Function.comp_apply, he, Equiv.apply_symm_apply]
      exact h j (by simp)
    rintro ⟨v, h|⟨l, i|j|k|⟨s, t⟩|⟨s, r, k, t⟩⟩⟩
    · exact pin _ (.inr (.inl (v, h))) fun _ => rfl
    · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
    · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
    · exact pin _ (.inl (.inl ((orig v).1, .inr (l, k)))) fun _ => rfl
    · exact pin _ (.inl (.inr ((orig v).1, s, l, t))) fun _ => rfl
    · exact pin _ (.inr (.inr ((orig v).1, pre (Pattern.tag d (true, 0), (orig v).2),
        k, pre (Pattern.tag d (false, s), r), t))) fun _ => rfl
  exact h.bnet F

private theorem deliver_net : Circuit F (b.Rows b.Fields) b.Output b.deliver
    ((b.Rows b.Fields).width + 2 * b.Output.width) := by
  let f : b.Output.pins → (b.Rows b.Fields).pins
    | .inl (v, .inl i) => (v, .inl i)
    | .inl (v, .inr (l, j)) => (v, .inr (l, .inl j))
    | .inr (v, l, j) => (v, .inr (l, .inr j))
  apply Circuit.project f
  rintro x (⟨_, _|_⟩|_) <;> rfl

def gate : Table F := weightTable b.issue (fun _ => 1)
def keys := insert b.gate b.tagKeys
def arity := b.tagArity + b.Tile.width + b.Fields.width

theorem card_keys : b.keys.card ≤ 3 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Group.card_keys F))

def cost (p t : ℕ) :=
  20 * D.format.width + b.bankCost p t + 4 * b.linkCost + 4 * (b.View.width + 34 * (b.Rows b.Tile).width)
    + updateCost M e a b.Tile b.Fields + 4 * ((b.Rows b.Fields).width + 2 * b.Output.width)

variable {u p t : ℕ} {L : Set (Table F)} {I : Type*}

theorem computes (hu : 3 ≤ u) (hg : Access F u L b.tagDepth b.tagCap p)
    (hs : Access F u L b.sheetDepth b.stack.width t)
    (ha : b.arity ≤ u) (hk : (b.keys : Set _) ⊆ L) (X : I → D.format.obj)
    (recip : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (X i).1) :
    Computes F u L D.format b.Output X (b.result ∘ X) (fun _ => 1) (b.cost p t) := by
  unfold arity at ha
  have hb := b.banks_net hu hg hs (by omega) (fun _ h => hk (Finset.mem_insert_of_mem h)) X recip
  have ht := Computes.of_map (L := L) (x := X) (y := b.links ∘ X) (Map.circuit hu b.links_net) (fun _ => rfl)
  let Y := b.tiles ∘ b.view ∘ X
  have hi := (hb.pair hu ht).comp
    (Computes.of_map (y := Y) (Map.circuit hu b.tiles_net) (fun _ => rfl))
  have update := computes_update b.issue (fun _ => (1 : F)) hu (by omega)
    (hk (Finset.mem_insert_self _ _)) Y
  have h := (hi.comp update).comp (Computes.of_map (y := b.result ∘ X) (Map.circuit hu b.deliver_net)
    (fun i => b.issued (X i)))
  simp only [Fmt.weight, Function.comp_apply, Finset.prod_const_one, one_mul] at h
  refine h.mono ?_
  unfold cost
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

/-!
# Uniform bounds for preparing a contraction

The index includes the coefficient field. Charges repeated in each
cell only use the short base. Host addresses and the minimum payload
charged by a routing price are included in the long base.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
open BatchDescent.Phase

structure Case where
  F : Type
  [field : Field F]
  D : Template F
  a : ℕ
  H : ℕ
  T : ℕ
  R : ℕ
  θ : ℝ
  b : D.Binning a H T R θ
  p : Rounds.Contraction.Prices F
  t : ℕ
  hd : D.scheme.d ≤ 4
  hk : D.scheme.k = 0

attribute [instance] Case.field

namespace Case
variable (i : Case)
abbrev m := i.D.scheme.m
abbrev h := i.D.scheme.h
abbrev n := i.h - i.a
abbrev d := i.D.scheme.d
abbrev q := (i.d + 1) * i.n
abbrev short := 1000000 + i.H + 2 ^ i.b.depth + i.D.scheme.ℓ + i.D.count +
  2 ^ i.D.scheme.e + i.h + 2 ^ i.n + i.p.W + i.t
abbrev long := i.short + i.m + i.p.w + i.p.w ^ i.p.power

theorem parts : 2 ≤ i.short ∧ i.H ≤ i.short ∧ 2 ^ i.b.depth ≤ i.short ∧
    i.D.scheme.ℓ ≤ i.short ∧ i.D.count ≤ i.short ∧ 2 ^ i.D.scheme.e ≤ i.short ∧
    i.h ≤ i.short ∧ 2 ^ i.n ≤ i.short ∧ i.p.W ≤ i.short ∧ i.t ≤ i.short := by
  unfold short
  generalize 2 ^ i.b.depth = x, 2 ^ i.D.scheme.e = y, 2 ^ i.n = z
  omega

theorem short_two : 2 ≤ i.short := i.parts.1
theorem short_long : i.short ≤ i.long := by unfold long; omega
theorem long_two : 2 ≤ i.long := i.short_two.trans i.short_long
end Case

abbrev Short := Poly Case.short
abbrev Long := Poly Case.long

def Mixed (j f : Case → ℕ) : Prop :=
  ∃ k : ℕ, ∀ i, f i ≤ 2 ^ (j i) * i.long ^ k + 2 ^ (j i + i.h) * i.short ^ k

abbrev Cost := Mixed Case.m
abbrev Row := Mixed (fun _ => 0)

variable {j f g n : Case → ℕ}

theorem Short.long (h : Short f) : Long f := h.grow Case.short_long
theorem short_const (k : ℕ) : Short (fun _ => k) := BatchDescent.Phase.Poly.const Case.short_two k
theorem long_const (k : ℕ) : Long (fun _ => k) := BatchDescent.Phase.Poly.const Case.long_two k

namespace Mixed
theorem mono (h : Mixed j f) (hg : ∀ i, g i ≤ f i) : Mixed j g :=
  let ⟨k, hk⟩ := h
  ⟨k, fun i => (hg i).trans (hk i)⟩

theorem add (h : Mixed j f) (h' : Mixed j g) : Mixed j (fun i => f i + g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'
  refine ⟨max l k + 1, fun i => (Nat.add_le_add (hl i) (hk i)).trans ?_⟩
  rw [add_add_add_comm, ← mul_add, ← mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Poly.pow_sum i.long_two ..))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.short_two ..))

theorem mul (h : Mixed j f) (h' : Short g) : Mixed j (fun i => f i * g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'.bound
  refine ⟨l + k, fun i => (Nat.mul_le_mul (hl i) (hk i)).trans ?_⟩
  simp only [add_mul, mul_assoc, pow_add]
  gcongr
  exact i.short_long

theorem left (h : Mixed j f) (h' : Short g) : Mixed j (fun i => g i * f i) :=
  (h.mul h').mono fun _ => le_of_eq (mul_comm ..)

theorem scale (h : Mixed j f) (k : ℕ) : Mixed j (fun i => k * f i) := h.left (short_const k)

theorem long (j : Case → ℕ) (h : Long f) : Mixed j (fun i => 2 ^ (j i) * f i) :=
  let ⟨k, hk⟩ := h.bound
  ⟨k, fun i => (Nat.mul_le_mul_left _ (hk i)).trans (Nat.le_add_right ..)⟩

theorem short (j : Case → ℕ) (h : Short f) : Mixed j (fun i => 2 ^ (j i + i.h) * f i) :=
  let ⟨k, hk⟩ := h.bound
  ⟨k, fun i => (Nat.mul_le_mul_left _ (hk i)).trans (Nat.le_add_left ..)⟩
end Mixed

theorem Long.row (h : Long f) : Row f := by
  simpa only [pow_zero, one_mul] using Mixed.long (fun _ => 0) h

theorem Short.blocks (h : Short f) : Row (fun i => 2 ^ i.h * f i) := by
  simpa only [zero_add] using Mixed.short (fun _ => 0) h

theorem Short.groups (h : Short f) : Row (fun i => 2 ^ i.a * f i) :=
  h.blocks.mono (fun i => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) i.b.ha.le))

theorem Row.hosts (h : Row f) : Cost (fun i => 2 ^ i.m * f i) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun i => ?_⟩
  simpa only [pow_zero, one_mul, zero_add, mul_add, ← mul_assoc, ← pow_add] using Nat.mul_le_mul_left (2 ^ i.m) (hk i)

theorem Row.expand (h : Row f) (h' : Short (fun i => 2 ^ n i)) :
    Cost (fun i => 2 ^ (i.m + n i) * f i) := by
  simpa only [pow_add, mul_assoc] using Row.hosts (h.left h')

theorem Row.cost (h : Row f) : Cost f :=
  h.hosts.mono fun _ => Nat.le_mul_of_pos_left _ (by positivity)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
end

/-! # The short numerical parameters of a grouped step -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
open BatchDescent.Phase

theorem bins : Short (fun i => i.H) :=
  Poly.of_le Case.short_two fun i => i.parts.2.1

theorem depths : Short (fun i => 2 ^ i.b.depth) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.1

theorem labels : Short (fun i => i.D.scheme.ℓ) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.2.1

theorem counters : Short (fun i => i.D.count) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.2.2.1

theorem spans : Short (fun i => 2 ^ i.D.scheme.e) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.2.2.2.1

theorem height : Short (fun i => i.h) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.2.2.2.2.1

theorem tiles : Short (fun i => 2 ^ i.n) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.2.2.2.2.2.1

theorem weights : Short (fun i => i.p.W) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.2.2.2.2.2.2.1

theorem payload : Short (fun i => i.t) :=
  Poly.of_le Case.short_two fun i => i.parts.2.2.2.2.2.2.2.2.2

theorem hosts : Long Case.m := Poly.of_le Case.long_two fun i => by unfold Case.long; omega

theorem threshold : Long (fun i => i.p.w ^ i.p.power) :=
  Poly.of_le Case.long_two fun _ => Nat.le_add_left ..

theorem groupHeight : Short Case.a := height.mono fun i => i.b.ha.le

theorem slots : Short (fun i => 2 ^ i.d) :=
  (short_const (2 ^ 4)).mono fun i => Nat.pow_le_pow_right (by decide) i.hd

theorem stations : Short (fun i => 2 ^ i.D.scheme.k) := by
  refine (short_const 1).mono fun i => ?_
  simp only [i.hk, pow_zero, le_refl]

theorem suffix : Short (fun i => 2 ^ (i.n + 1)) :=
  Poly.exp_add tiles (short_const 2)

theorem path : Short (fun i => 2 ^ i.q) := by
  refine (tiles.pow 5).mono fun i => ?_
  rw [← pow_mul, mul_comm i.n]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.succ_le_succ i.hd))

theorem childSlots : Short (fun i => 2 ^ i.b.target.d) := by
  have hw : Short (fun i => 2 ^ Child.width i.n 5) :=
    suffix.mono (fun i => Nat.pow_le_pow_right (by decide) (min_le_left ..))
  refine (((slots.exp_add hw).exp_add (g := fun _ => 1) (short_const 2)).pow 3).mono fun i => ?_
  rw [← pow_mul]

theorem childHosts : Long (fun i => i.b.target.m) := hosts.add (Short.long suffix.of_exp)

theorem childStations : Short (fun i => 2 ^ i.b.target.k) :=
  (bins.add (short_const 1)).exp_clog

theorem childSpans : Short (fun i => 2 ^ i.b.target.e) :=
  ((depths.exp_add spans).exp_add (short_const 2)).exp_add (short_const 2)

theorem childLabels : Short (fun i => i.b.target.ℓ) := by
  have hk := childStations.of_exp
  have hd := childSlots.of_exp
  have hu := depths.of_exp
  refine (depths.mul (hk.add (labels.add (spans.mul (hd.add (hk.add hu)))))).mono fun i => ?_
  change (Parcel.record i.D.scheme (i.D.childD i.a 5) (Sheet.slots i.H) i.b.depth).width ≤ _
  rw [Parcel.width]

variable {f : Case → ℕ}
theorem Row.children (h : Row f) : Cost (fun i => 2 ^ i.b.target.m * f i) :=
  h.expand suffix

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
end

/-! # Local arities and replicated row widths -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
open BatchDescent Coloring

theorem sheet : Short (fun i => (i.D.Sheet i.n).width) := by
  refine (tiles.mul (labels.add (counters.add suffix.of_exp))).mono fun i => ?_
  rw [Template.sheet_width]

theorem stack : Row (fun i => i.b.stack.width) :=
  sheet.groups.mono fun i => by rw [Binning.stack, Format.width_vec]

theorem parcel : Row (fun i => i.b.tagCap) := by
  have h := Short.groups (tiles.mul counters)
  refine ((long_const 1).row.add ((Long.row (slots.long.mul (long_const 2))).add h)).mono fun i => ?_
  simp only [Binning.tagCap, Group.Parcel, Group.Flags, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit]

theorem patch : Short (fun i => (Group.Patch i.q i.n i.D.count).width) := by
  refine ((short_const 1).add (path.mul ((path.mul (short_const 2)).add (tiles.mul counters)))).mono fun i => ?_
  rw [Group.width_patch]

theorem groupLabels : Short (fun i => (Group.Labels i.n).width) := by
  refine (tiles.mul suffix.of_exp).mono fun i => ?_
  rw [Group.Labels, Format.width_vec, Format.width_addr]

theorem tagArity : Short (fun i => i.b.tagArity) := by
  have hs : Short (fun i => (Group.Summary i.n).width) :=
    (tiles.mul (tiles.of_exp.add (tiles.mul suffix.of_exp))).mono fun i => by rw [Group.width_summary]
  exact ((patch.add hs).add tiles.of_exp).add groupLabels

theorem pointer : Short (fun i => (Trail.pointer i.D.scheme 0).width) := by
  refine ((short_const 1).add ((short_const 0).add (height.add
    (stations.of_exp.add spans.of_exp)))).mono fun i => ?_
  simp only [Trail.pointer, Format.width_pair, Format.width_addr]
  rfl

theorem fields : Short (fun i => i.b.Fields.width) := by
  refine (childLabels.add (childStations.mul (childSpans.mul pointer))).mono fun i => ?_
  rw [Fields, Format.width_pair, Format.width_addr, Format.width_vec, Format.width_vec]

theorem tile : Short (fun i => i.b.Tile.width) := by
  have hf := slots.mul (suffix.mul (childSlots.mul (short_const 1)))
  refine (suffix.of_exp.add (groupHeight.add (sheet.add ((slots.mul sheet).add hf)))).mono fun i => ?_
  simp only [Tile, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_addr (i.D.scheme.h - i.a + 1), Format.width_bit]

theorem arity : Short (fun i => i.b.arity) := (tagArity.add tile).add fields

variable {A B : Case → Format} {f : Case → ℕ}

theorem pair_cost (h : Cost (fun i => (A i).width)) (h' : Cost (fun i => (B i).width)) :
    Cost (fun i => ((A i).pair (B i)).width) :=
  (h.add h').mono fun _ => (Format.width_pair _ _).le

theorem rows (h : Short (fun i => (A i).width)) : Cost (fun i => (i.b.Rows (A i)).width) :=
  (Row.children ((Long.row (childSlots.long.mul childHosts)).add h.groups)).mono
    fun _ => (Fmt.width_rows ..).le

theorem targetFormat : Cost (fun i => i.b.target.format.width) :=
  rows (A := fun i => .addr i.b.target.ℓ) (childLabels.mono fun _ => (Format.width_addr _).le)

theorem format : Cost (fun i => i.D.format.width) := by
  have h : Cost (fun i => i.D.scheme.format.width) := by
    refine (Row.hosts ((Long.row (slots.long.mul hosts)).add labels.blocks)).mono fun i => ?_
    rw [Scheme.format, Fmt.width_rows, Format.width_addr]
  apply pair_cost h
  have flags := Long.row (slots.long.mul (long_const 2))
  refine (Row.hosts ((long_const 2).row.add (flags.add counters.blocks))).mono fun i => ?_
  simp only [Template.header, Group.Flags, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit]

theorem bankFmt (h : Row (fun i => (A i).width)) :
    Cost (fun i => (Fmt.bank i.m i.d (A i)).width) := by
  refine (Row.hosts ((Long.row (slots.long.mul hosts)).add h)).mono fun i => ?_
  rw [Fmt.bank, Format.width_vec, Format.width_pair, Format.width_vec, Format.width_addr]

theorem bank : Cost (fun i => i.b.Bank.width) := bankFmt stack

theorem groupInput : Cost (fun i => (i.D.groupInput i.a).width) := bankFmt parcel

theorem remote : Cost (fun i => i.b.Remote.width) :=
  (Row.hosts (stack.left slots)).mono fun i => by rw [Remote, Format.width_vec, Format.width_vec]

theorem output : Cost (fun i => i.b.Output.width) := by
  apply pair_cost targetFormat
  refine (Short.groups (childStations.mul (childSpans.mul pointer))).children.mono fun i => ?_
  rw [Trail.controls, Format.width_vec, Trail.localCommands, Format.width_vec, Format.width_vec, Format.width_vec]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
end

/-! # Access, patch, and election costs -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
open Coloring

abbrev Case.tagFee (i : Case) := i.p.fee i.b.tagDepth i.b.tagCap
abbrev Case.sheetFee (i : Case) := i.p.fee i.b.sheetDepth i.b.stack.width

variable {j v : Case → ℕ}

theorem fee (hj : Short (fun i => 2 ^ j i)) (hv : Row v) :
    Cost (fun i => i.p.fee (i.m + j i) (v i)) := by
  have h := (Row.expand ((hv.add (long_const 1).row).add threshold.row) hj).left
    ((short_const 1000).mul ((short_const 1).add weights))
  exact h.mono fun i => by rw [Rounds.Contraction.Prices.fee, mul_assoc]

theorem gather (hj : Short (fun i => 2 ^ j i)) (hv : Row v) :
    Cost (fun i => gatherCost i.m (j i) (v i) (i.p.fee (i.m + j i) (v i))) := by
  have hm : Long (fun i => i.m + j i) := hosts.add (Short.long hj.of_exp)
  have hc := ((long_const 100).add ((hm.add ((long_const 3).mul hosts)).add (long_const 1))).pow 200
  have hw := Row.expand ((hm.row.add hv).add (long_const 1).row) hj
  refine ((((fee hj hv).scale 4).add ((Long.row hc).expand hj |>.scale 4)).add
    (hw.scale 1100)).mono fun i => ?_
  rw [gatherCost, mul_assoc 1100]

theorem Short.hostGroups {f : Case → ℕ} (h : Short f) : Cost (fun i => 2 ^ (i.m + i.a) * f i) :=
  h.groups.hosts.mono fun i => by rw [pow_add, mul_assoc]

private theorem patchCost :
    Cost (fun i => Group.patchCost i.m i.d i.a i.n i.D.count i.b.tagCap i.tagFee) := by
  have patches : Cost (fun i => (Group.Patches i.m i.d i.a i.n i.D.count).width) :=
    patch.hostGroups.mono fun i => by rw [Group.Patches, Format.width_vec]
  have loads : Cost (fun i => (Format.vec i.m (.vec i.q (Group.Parcel i.d i.a i.n i.D.count))).width) :=
    (Row.hosts (parcel.left path)).mono fun i => by rw [Format.width_vec, Format.width_vec]
  have cost := Mixed.long Case.m (((long_const 100).add (hosts.add path.long)).pow 220)
  exact (((((groupInput.add patches).add loads).add cost).scale 1000).add (gather path parcel))

private theorem election : Cost (fun i => Group.electionCost (i.m + i.a) i.n) := by
  have hr := Short.hostGroups (((short_const 100).add tiles.of_exp).pow 5)
  have hl : Long Case.n := Short.long tiles.of_exp
  have hc := ((long_const 100).add (hl.add (hl.add (hosts.add groupHeight.long)))).pow 42
  exact (hr.add (Long.row hc).cost).left tiles

private theorem groupCost : Cost (fun i => Group.cost (i.m + i.a) i.q i.n i.D.count) :=
  ((Short.hostGroups ((short_const 1).add tagArity)).scale 100).add (election.scale 4)

theorem bankCost : Cost (fun i => i.b.bankCost i.tagFee i.sheetFee) := by
  have he : Cost (fun i => i.b.Elected.width) :=
    groupLabels.hostGroups.mono fun i => by rw [Elected, Format.width_vec]
  exact ((((((format.add groupInput).add he).add bank).scale 100).add patchCost).add
    groupCost).add (gather slots stack)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
end

/-! # Host navigation and the grouped-label network -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
open Coloring

private theorem priorSlots : Short (fun i => 2 ^ (i.d + 1)) := slots.exp_add (short_const 2)

private theorem maskSlots : Short (fun i => 2 ^ ((i.d + 1) + (i.n + 1))) := priorSlots.exp_add suffix

theorem prior : Cost (fun i => i.b.Prior.width) :=
  (Mixed.long Case.m (priorSlots.long.mul hosts)).mono (fun i => by
    rw [Prior, Neighborhood.Rows, Format.width_vec, Format.width_vec, Format.width_addr])

theorem nav : Cost (fun i => i.b.Nav.width) :=
  (Long.row (childSlots.long.mul childHosts)).children.mono (fun i => by
    rw [Nav, Neighborhood.Rows, Format.width_vec, Format.width_vec, Format.width_addr])

theorem mask : Cost (fun i => i.b.Mask.width) := by
  have h := maskSlots.mul (childSlots.mul (maskSlots.mul (short_const 1)))
  refine (Mixed.long Case.m (Short.long h)).mono fun i => ?_
  rw [Mask, Neighborhood.Mask, Format.width_vec, Format.width_vec, Format.width_vec,
    Format.width_vec, Format.width_bit]

theorem view : Cost (fun i => i.b.View.width) :=
  pair_cost (pair_cost bank remote) (pair_cost nav mask)

private theorem childInput : Cost (fun i => (Child.Input i.m i.d).width) := by
  refine (Mixed.long Case.m (slots.long.mul ((long_const 1).add hosts))).mono fun i => ?_
  rw [Child.Input, Format.width_vec, Format.width_vec, Format.width_pair, Format.width_bit, Format.width_addr]

private theorem navCost : Cost (fun i => i.D.navCost i.a i.b.target.d) := by
  have h := ((long_const 100).add (childHosts.add childSlots.long)).pow 201
  exact ((format.add (groupInput.scale 3)).add (childInput.scale 68)).add (Long.row h).children

theorem linkCost : Cost (fun i => i.b.linkCost) := by
  have h := ((long_const 100).add ((childHosts.add maskSlots.long).add childSlots.long)).pow 40
  exact (((format.scale 12).add (prior.scale 34)).add (navCost.scale 2)).add (Long.row h).children

private theorem update : Cost (fun i => updateCost i.b.target.m i.b.target.d i.a i.b.Tile i.b.Fields) :=
  Row.children (((Long.row (childSlots.long.mul childHosts)).scale 4).add
    (Short.groups (((short_const 1).add tile).add fields)))

theorem charge : Cost (fun i => i.b.cost i.tagFee i.sheetFee) := by
  have send := (view.add ((rows tile).scale 34)).scale 4
  have recv := ((rows fields).add (output.scale 2)).scale 4
  exact (((((format.scale 20).add bankCost).add (linkCost.scale 4)).add send).add update).add recv

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat.Fanout -/

/-! # The dyadic banks and their child channels fit the sorting range -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
open Assembly
variable {F : Type} [Field F] {x y : Wire} {T : Template F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r b u v z payload d B K H : ℕ} {σ : ℝ}

private theorem bank_size (m n h w : ℕ) (hm : 2 * n + h + 4 ≤ m) (hw : 2 * m ≤ w) :
    2 ^ (n + 1) * ((h + 1) * (2 ^ m + 2 ^ (m + (n + 1)))) < 2 ^ w := by
  have hx : 2 ^ m + 2 ^ (m + (n + 1)) ≤ 2 ^ (m + (n + 1) + 1) := by
    rw [pow_succ, Nat.mul_two]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)) _
  calc
    _ ≤ 2 ^ (n + 1) * (2 ^ h * 2 ^ (m + (n + 1) + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul Nat.lt_two_pow_self hx)
    _ = 2 ^ ((n + 1) + (h + (m + (n + 1) + 1))) := by rw [← pow_add, ← pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem fanout (h : Input A L P p r b u v z payload d B K H σ) :
    2 ^ (r + 1) * ((payload + 1) * (2 ^ T.scheme.m + 2 ^ (T.scheme.m + (r + 1)))) < 2 ^ p.w := by
  apply bank_size _ _ _ _ _ h.upper
  have hs : short A r z payload ≤ T.scheme.m :=
    (Nat.le_self_pow h.positive.ne' _).trans h.small
  have hj := h.group
  have ha := Nat.two_pow_pos A.k
  have hb := Nat.two_pow_pos A.e
  have hc := Nat.two_pow_pos T.scheme.e
  have hr : r < 2 ^ r := Nat.lt_two_pow_self
  unfold short base at hs
  omega

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
end

/-! # Common bounds on the widths and counters in both phases -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Packing Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r b u v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r b u v z payload d B K H σ)
  (q : (frame A L u z payload Δ C P).state)

include h in
theorem size_bound (j : q.val.q.core.post.toPresentation.BorderSpan) :
    q.val.q.core.post.toPresentation.borderWidth j ≤ B * z := by
  let s := q.val.q.core.post
  let t := q.val.G.units.place j.val.1
  have hu : (s.atBlock t).peer 0 j.val.2 = none := by
    have he := j.property.2
    rw [s.vertex_eq] at he
    exact Option.map_eq_none_iff.mp he
  have hh : s.toPresentation.borderWidth j = (s.atBlock t).width 0 j.val.2 := by
    rw [Scheme.Presentation.borderWidth, s.vertex_eq]
    rfl
  have hs : s.toPresentation.borderWidth j ≤ q.val.G.tetherLoad t := by
    rw [hh, ← s.exterior_volume]
    unfold Pattern.volume
    apply le_trans _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j.val.2))
    simp [hu]
  refine hs.trans ?_
  have hl := (q.val.G.core_le_load t.1 t.2).trans ((q.property.1.bounded.2.2 t.1 t.2).trans h.ceiling)
  have he : (q.val.G.tetherLoad t : ℝ) ≤ B * (z : ℝ) := (le_add_of_nonneg_right (by positivity)).trans hl
  exact_mod_cast he

def precision (z B g : ℕ) := Nat.clog 2 (B * g * B * z + 1)

variable (g : ℕ)

include h in
theorem count_bound {m : ℕ} (hb' : m ≤ B) :
    (m : ℝ) * (g * P.load) < 2 ^ (precision z B g) := by
  have hn : (B * g * B) * z < 2 ^ (precision z B g) := Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)
  have hm : (m : ℝ) ≤ B := Nat.cast_le.mpr hb'
  calc
    _ ≤ (B : ℝ) * ((g : ℝ) * (B * z)) :=
      mul_le_mul hm (mul_le_mul_of_nonneg_left h.ceiling (Nat.cast_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h.load)) (Nat.cast_nonneg _)
    _ = ((B * g * B) * z : ℕ) := by simp only [Nat.cast_mul, mul_assoc]
    _ < _ := by exact_mod_cast hn

variable {a z' : ℕ} (G : HostNet F q.val.L a z')

include h in
theorem valid_of_charge (hmass : G.mass ≤ q.val.L.cap) (bound : ∀ v i, G.load v i ≤ g * P.load) :
    (Template.Meter.bounded (precision z B g) (1 / (L.denom : ℝ)) (1 / (2 : ℝ) ^ L.discount)).Valid G := by
  have he := q.property.1
  have hscale : g * P.load < q.val.L.scale * (2 : ℝ) ^ (precision z B g) := by
    rw [he.scale, one_div_mul_eq_div, lt_div_iff₀ (Nat.cast_pos.mpr h.denom)]
    exact (mul_comm _ _).trans_lt (count_bound h g h.scale)
  have hrate : (2 : ℝ) ^ q.val.L.discount * (g * P.load) < 2 ^ (precision z B g) := by
    simpa only [he.discount, Nat.cast_pow, Nat.cast_ofNat] using count_bound h g h.discount
  have hm := Template.Meter.valid_of_charge (G) (precision z B g) _ hmass bound hscale hrate (by
      intro j
      obtain ⟨u, _, hu⟩ := he.charge j
      exact ⟨u, hu⟩)
  change (Template.Meter.bounded _ q.val.L.scale (1 / (2 : ℝ) ^ q.val.L.discount)).Valid G at hm
  rw [he.scale, he.discount] at hm
  exact hm

include h in
theorem charges (bound : ∀ v i, G.load v i ≤ g * P.load) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ t, δ ≤ q.val.L.scale * q.val.L.charge t) ∧
      ∀ v i, G.load v i ≤ (B * g * B : ℕ) * δ := by
  have hd : (0 : ℝ) < L.denom := Nat.cast_pos.mpr h.denom
  refine ⟨(z : ℝ) / L.denom, div_pos (Nat.cast_pos.mpr h.zpos) hd, ?_, ?_⟩
  · intro t
    obtain ⟨n, hn, hq⟩ := q.property.1.charge t
    rw [hq, q.property.1.scale, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) hd.le
  · intro v i
    refine ((bound v i).trans (mul_le_mul_of_nonneg_left h.ceiling (Nat.cast_nonneg _))).trans ?_
    rw [← mul_div_assoc, le_div_iff₀ hd, Nat.cast_mul, Nat.cast_mul]
    have hpos : 0 ≤ (g : ℝ) * (B * z) := by positivity
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.scale) hpos).trans_eq (by ring)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-! # Parameters for uniform bounds during contractions with a fixed border -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly Packing
export BatchDescent.Phase (Poly)
namespace Poly
export MatrixExponent.BatchDescent.Phase.Poly (const of_le pow_sum)
end Poly

structure Case (k : Type) [Field k] (b d B : ℕ) where
  F : Type
  [field : Field F]
  [finite : Fintype F]
  [alg : Algebra k F]
  x : Wire
  y : Wire
  T : Template F
  A : Attachment T
  L : BorderLimit F x y
  P : Bound
  p : Prices F
  r : ℕ
  u : ℕ
  v : ℕ
  z : ℕ
  payload : ℕ
  K : ℕ
  H : ℕ
  σ : ℝ
  h : Input A L P p r b u v z payload d B K H σ

attribute [instance] Case.field Case.finite Case.alg

namespace Case
variable {k : Type} [Field k] {b d B : ℕ} (i : Case k b d B)
local notation "I" => Case k b d B

abbrev m := i.T.scheme.m
abbrev height := i.T.scheme.h
abbrev a := i.height - i.r
abbrev n := i.height - i.a
abbrev base := Contraction.base i.A i.r i.z i.payload
abbrev short := Contraction.short i.A i.r i.z i.payload
abbrev block := i.short + i.p.W
abbrev outer := 100 + i.payload + i.p.W
abbrev long := 100 + i.p.w + i.p.w ^ i.p.power + i.p.W + i.short

theorem n_eq : i.n = i.r := Nat.sub_sub_self i.h.group
theorem positive : 0 < i.v := i.h.zpos.trans_le i.h.vpos

private theorem nonneg : 0 ≤ 2 ^ i.r ∧ 0 ≤ 2 ^ i.A.k ∧ 0 ≤ 2 ^ i.A.e ∧ 0 ≤ 2 ^ i.T.scheme.e :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem base_two : 2 ≤ i.base := by unfold base Contraction.base; have := i.nonneg; omega
theorem base_short : i.base ≤ i.short := by unfold short Contraction.short base; omega
theorem short_block : i.short ≤ i.block := Nat.le_add_right ..
theorem outer_block : i.outer ≤ i.block := by
  unfold outer block short Contraction.short Contraction.base
  have := i.nonneg
  omega
theorem block_long : i.block ≤ i.long := by unfold block long; have := Nat.zero_le (i.p.w ^ i.p.power); omega
theorem short_two : 2 ≤ i.short := i.base_two.trans i.base_short
theorem block_two : 2 ≤ i.block := i.short_two.trans i.short_block
theorem outer_two : 2 ≤ i.outer := by unfold outer; omega
theorem long_two : 2 ≤ i.long := i.block_two.trans i.block_long

abbrev Base (f : I → ℕ) := Poly base f
abbrev Short (f : I → ℕ) := Poly short f
abbrev Block (f : I → ℕ) := Poly block f
abbrev Outer (f : I → ℕ) := Poly outer f
abbrev Long (f : I → ℕ) := Poly long f

variable {f : Case k b d B → ℕ}

theorem Base.short (h : Base f) : Short f := h.grow base_short
theorem Short.block (h : Short f) : Block f := h.grow short_block
theorem Outer.block (h : Outer f) : Block f := h.grow outer_block
theorem Block.long (h : Block f) : Long f := h.grow block_long
theorem Short.long (h : Short f) : Long f := h.block.long

theorem base_const (c : ℕ) : Base (fun _ : I => c) := Poly.const base_two c
theorem short_const (c : ℕ) : Short (fun _ : I => c) := Poly.const short_two c
theorem block_const (c : ℕ) : Block (fun _ : I => c) := Poly.const block_two c
theorem outer_const (c : ℕ) : Outer (fun _ : I => c) := Poly.const outer_two c
theorem long_const (c : ℕ) : Long (fun _ : I => c) := Poly.const long_two c

theorem blocks : Base (fun i : I => 2 ^ i.r) :=
  Poly.of_le base_two (fun i => by unfold base Contraction.base; have := i.nonneg; omega)
theorem levels : Base (fun i : I => i.height) :=
  Poly.of_le base_two (fun i => by unfold base Contraction.base height; have := i.nonneg; omega)
theorem units : Base (fun i : I => Nat.clog 2 (1 + i.z)) :=
  Poly.of_le base_two (fun i => by unfold base Contraction.base; have := i.nonneg; omega)
theorem stations : Base (fun i : I => 2 ^ i.A.k) :=
  Poly.of_le base_two (fun i => by unfold base Contraction.base; have := i.nonneg; omega)
theorem ports : Base (fun i : I => 2 ^ i.A.e) :=
  Poly.of_le base_two (fun i => by unfold base Contraction.base; have := i.nonneg; omega)
theorem spans : Base (fun i : I => 2 ^ i.T.scheme.e) :=
  Poly.of_le base_two (fun i => by unfold base Contraction.base; have := i.nonneg; omega)
theorem lengths : Base (fun i : I => Nat.clog 2 (1 + i.T.scheme.ℓ + i.A.ℓ)) :=
  Poly.of_le base_two (fun i => by unfold base Contraction.base; have := i.nonneg; omega)
theorem counters : Short (fun i : I => i.T.count) :=
  Poly.of_le short_two (fun i => by unfold short Contraction.short; omega)
theorem bits : Short (fun i : I => i.T.scheme.ℓ) :=
  Poly.of_le short_two (fun i => by unfold short Contraction.short; omega)
theorem labels : Short (fun i : I => i.A.ℓ) :=
  Poly.of_le short_two (fun i => by unfold short Contraction.short; omega)
theorem price : Outer (fun i : I => i.p.W) := Poly.of_le outer_two (fun _ => Nat.le_add_left ..)
theorem loads : Outer (fun i : I => i.payload) := Poly.of_le outer_two (fun i => by unfold outer; omega)
theorem world : Long (fun i : I => i.p.w) :=
  Poly.of_le long_two (fun i => by unfold long; have := Nat.zero_le (i.p.w ^ i.p.power); omega)
theorem power : Long (fun i : I => i.p.w ^ i.p.power) := Poly.of_le long_two (fun i => by unfold long; omega)
theorem hosts : Long (fun i : I => i.m) := world.mono fun i => (Nat.le_mul_of_pos_left _ (by decide)).trans i.h.upper
theorem groups : Base (fun i : I => i.a) := levels.mono fun _ => Nat.sub_le ..
theorem tiles : Base (fun i : I => 2 ^ i.n) := by simpa only [n_eq] using (blocks : Base (fun i : I => _))
theorem slots : Base (fun i : I => 2 ^ i.T.scheme.d) :=
  (base_const (2 ^ d)).mono fun i => Nat.pow_le_pow_right (by decide) i.h.degree

end Case
end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-!
# Charges on host addresses and short block records

Multiplication by a short quantity is allowed in both terms of the
budget. Multiplication by the world size is confined to the first.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case
variable {κ : Type} [Field κ] {b d B : ℕ}
local notation "I" => Case κ b d B

def Mixed (j f : I → ℕ) : Prop :=
  ∃ k : ℕ, ∀ i, f i ≤ 2 ^ (j i) * i.long ^ k + 2 ^ (j i + i.height) * i.block ^ k

abbrev Cost (f : I → ℕ) := Mixed m f
abbrev Row (f : I → ℕ) := Mixed (fun _ => 0) f

variable {j f g n : Case κ b d B → ℕ}

namespace Mixed

theorem mono (h : Mixed j f) (hg : ∀ i, g i ≤ f i) : Mixed j g :=
  let ⟨k, hk⟩ := h
  ⟨k, fun i => (hg i).trans (hk i)⟩

theorem add (h : Mixed j f) (h' : Mixed j g) : Mixed j (fun i => f i + g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'
  refine ⟨max l k + 1, fun i => (Nat.add_le_add (hl i) (hk i)).trans ?_⟩
  rw [add_add_add_comm, ← mul_add, ← mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Poly.pow_sum i.long_two ..))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.block_two ..))

theorem mul (h : Mixed j f) (h' : Block g) : Mixed j (fun i => f i * g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'.bound
  refine ⟨l + k, fun i => (Nat.mul_le_mul (hl i) (hk i)).trans ?_⟩
  simp only [add_mul, mul_assoc, pow_add]
  gcongr
  exact i.block_long

theorem left (h : Mixed j f) (h' : Block g) : Mixed j (fun i => g i * f i) :=
  (h.mul h').mono fun _ => le_of_eq (mul_comm ..)

theorem scale (h : Mixed j f) (k : ℕ) : Mixed j (fun i => k * f i) := h.left (block_const k)

theorem long (j : I → ℕ) (h : Long f) : Mixed j (fun i => 2 ^ (j i) * f i) :=
  let ⟨k, hk⟩ := h.bound
  ⟨k, fun i => (Nat.mul_le_mul_left _ (hk i)).trans (Nat.le_add_right ..)⟩

theorem short (j : I → ℕ) (h : Block f) : Mixed j (fun i => 2 ^ (j i + i.height) * f i) :=
  let ⟨k, hk⟩ := h.bound
  ⟨k, fun i => (Nat.mul_le_mul_left _ (hk i)).trans (Nat.le_add_left ..)⟩

end Mixed

theorem Long.row (h : Long f) : Row f := by
  simpa only [pow_zero, one_mul] using Mixed.long (fun _ => 0) h

theorem Block.blocks (h : Block f) : Row (fun i => 2 ^ i.height * f i) := by
  simpa only [zero_add] using Mixed.short (fun _ => 0) h

theorem Block.groups (h : Block f) : Row (fun i => 2 ^ i.a * f i) :=
  h.blocks.mono (fun i => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))

theorem Row.hosts (h : Row f) : Cost (fun i => 2 ^ i.m * f i) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun i => ?_⟩
  simpa only [pow_zero, one_mul, zero_add, mul_add, ← mul_assoc, ← pow_add] using Nat.mul_le_mul_left (2 ^ i.m) (hk i)

theorem Row.expand (h : Row f) (h' : Block (fun i => 2 ^ n i)) :
    Cost (fun i => 2 ^ (i.m + n i) * f i) := by
  simpa only [pow_add, mul_assoc] using Row.hosts (h.left h')

theorem Row.cost (h : Row f) : Cost f :=
  h.hosts.mono fun _ => Nat.le_mul_of_pos_left _ (by positivity)

/-- Payload transfer can pay a separate charge per exterior bit. -/
def Total (f : I → ℕ) : Prop :=
  ∃ k : ℕ, ∀ i, f i ≤ size (x := i.x) (y := i.y) i.A i.p i.r i.z i.payload k

theorem Cost.total (h : Cost f) : Total f :=
  let ⟨k, hk⟩ := h
  ⟨k, fun i => (hk i).trans (Nat.le_add_right ..)⟩

theorem Outer.total (h : Outer f) : Total (fun i => (wd i.x + wd i.y) * f i) :=
  let ⟨k, hk⟩ := h.bound
  ⟨k, fun i => (Nat.mul_le_mul_left _ (hk i)).trans (Nat.le_add_left ..)⟩

theorem Total.mono (h : Total f) (hg : ∀ i, g i ≤ f i) : Total g :=
  let ⟨k, hk⟩ := h
  ⟨k, fun i => (hg i).trans (hk i)⟩

theorem Total.add (h : Total f) (h' : Total g) : Total (fun i => f i + g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'
  refine ⟨max l k + 1, fun i => (Nat.add_le_add (hl i) (hk i)).trans ?_⟩
  have aux (s a : ℕ) (hs : 2 ≤ s) := Nat.mul_le_mul_left a (Poly.pow_sum hs l k)
  have h₁ := aux _ (2 ^ i.m) i.long_two
  have h₂ := aux _ (2 ^ (i.m + i.height)) i.block_two
  have h₃ := aux _ (wd i.x + wd i.y) i.outer_two
  simp only [mul_add] at h₁ h₂ h₃
  change (2 ^ i.m * i.long ^ l + 2 ^ (i.m + i.height) * i.block ^ l + (wd i.x + wd i.y) * i.outer ^ l) +
    (2 ^ i.m * i.long ^ k + 2 ^ (i.m + i.height) * i.block ^ k + (wd i.x + wd i.y) * i.outer ^ k) ≤
    2 ^ i.m * i.long ^ _ + 2 ^ (i.m + i.height) * i.block ^ _ + (wd i.x + wd i.y) * i.outer ^ _
  omega

theorem Total.mul (h : Total f) (h' : Outer g) : Total (fun i => f i * g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'.bound
  refine ⟨l + k, fun i => (Nat.mul_le_mul (hl i) (hk i)).trans ?_⟩
  change (2 ^ i.m * i.long ^ l + 2 ^ (i.m + i.height) * i.block ^ l + (wd i.x + wd i.y) * i.outer ^ l) * i.outer ^ k ≤
    2 ^ i.m * i.long ^ (l + k) + 2 ^ (i.m + i.height) * i.block ^ (l + k) + (wd i.x + wd i.y) * i.outer ^ (l + k)
  rw [add_mul, add_mul]
  simp only [pow_add, mul_assoc]
  gcongr
  · exact i.outer_block.trans i.block_long
  · exact i.outer_block

theorem Total.left (h : Total f) (h' : Outer g) : Total (fun i => g i * f i) :=
  (h.mul h').mono fun _ => le_of_eq (mul_comm ..)

theorem Total.scale (h : Total f) (k : ℕ) : Total (fun i => k * f i) := h.left (outer_const k)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case
end

/-! # Controlling widths after an expansion of hosts -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case
open Assembly Coloring
variable {κ : Type} [Field κ] {b d B : ℕ}
local notation "I" => Case κ b d B

structure Child (N : (i : I) → Template i.F) (δ : I → ℕ) : Prop where
  extent : ∀ i, (N i).scheme.h ≤ i.height
  allocation : ∀ i, (N i).scheme.m ≤ i.m + δ i
  growth : Short (fun i : I => 2 ^ δ i)
  single : ∀ i, (N i).scheme.k = 0
  spans : Short (fun i : I => 2 ^ (N i).scheme.e)
  neighbors : Short (fun i : I => 2 ^ (N i).scheme.d)
  bits : Short (fun i : I => (N i).scheme.ℓ)
  count : Short (fun i : I => (N i).count)

namespace Child

theorem parent : Child (fun i : I => i.T) (fun _ => 0) :=
  ⟨fun _ => le_rfl, fun _ => le_rfl, short_const 1, fun i : I => i.h.single,
    Case.spans.short, Case.slots.short, Case.bits, counters⟩

variable {N : (i : Case κ b d B) → Template i.F} {δ f : Case κ b d B → ℕ} (H : Child N δ)
include H

theorem layer (h : Block f) : Row (fun i : I => 2 ^ (N i).scheme.h * f i) :=
  h.blocks.mono (fun i : I => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (H.extent i)))

theorem cost (h : Row f) : Cost (fun i : I => 2 ^ (N i).scheme.m * f i) :=
  (h.expand H.growth.block).mono
    (fun i : I => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (H.allocation i)))

theorem address : Long (fun i : I => (N i).scheme.m) :=
  (hosts.add H.growth.long.of_exp).mono H.allocation

theorem format : Cost (fun i : I => (N i).format.width) := by
  have top := Long.row (((H.neighbors.long.mul (H.address.add (long_const 2))).add (long_const 2)))
  have body := H.layer (H.bits.block.add H.count.block)
  refine (H.cost (top.add body)).mono fun i : I => ?_
  rw [Template.width]

theorem scheme : Cost (fun i : I => (N i).scheme.format.width) := by
  refine H.format.mono fun i : I => ?_
  rw [Format.width_pair]
  exact Nat.le_add_right ..

variable {j v : Case κ b d B → ℕ} (hj : Short (fun i => 2 ^ j i)) (hv : Row v)

include hj hv

theorem expand : Cost (fun i : I => 2 ^ ((N i).scheme.m + j i) * v i) := by
  simpa only [pow_add, mul_assoc] using H.cost (hv.left hj.block)

theorem access : Cost (fun i : I => i.p.fee ((N i).scheme.m + j i) (v i)) := by
  have p : Block (fun i : I => 1000 * (1 + i.p.W)) := (block_const 1000).mul ((block_const 1).add price.block)
  have w : Row (fun i : I => v i + 1 + i.p.w ^ i.p.power) := (hv.add (long_const 1).row).add Case.power.row
  refine ((H.expand hj w).left p).mono fun i => ?_
  rw [Prices.fee, mul_assoc]

theorem gather : Cost (fun i : I =>
    gatherCost ((N i).scheme.m) (j i) (v i) (i.p.fee ((N i).scheme.m + j i) (v i))) := by
  have m := H.address
  have q := m.add hj.long.of_exp
  have hi := ((long_const 100).add ((q.add ((long_const 3).mul m)).add (long_const 1))).pow 200
  have w := ((Long.row q).add hv).add (long_const 1).row
  refine ((((H.access hj hv).scale 4).add ((H.expand hj (Long.row hi)).scale 4)).add
    ((H.expand hj w).scale 1100)).mono fun i => ?_
  rw [gatherCost, mul_assoc 1100]

theorem read : Cost (fun i : I =>
    Window.readCost ((N i).scheme.m) (j i) (v i) (i.p.fee ((N i).scheme.m + j i) (v i))) :=
  (H.gather hj hv).add ((H.cost (((H.address.row.add hv).left hj.block).add hv)).scale 1000)

end Child
end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case
end

/-! # Budgets for common headers and per-block fields -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case
open Coloring Assembly

variable {κ : Type} [Field κ] {b d B : ℕ}
local notation "I" => Case κ b d B

namespace Width
variable {A E : Case κ b d B → Format} {t f g : Case κ b d B → ℕ}

theorem expMax (h : Poly t (fun i => 2 ^ f i)) (k : Poly t (fun i => 2 ^ g i)) :
    Poly t (fun i => 2 ^ max (f i) (g i)) := by
  refine (h.add k).mono fun i => ?_
  rcases le_total (f i) (g i) with h|h
  · rw [max_eq_right h]; exact Nat.le_add_left ..
  · rw [max_eq_left h]; exact Nat.le_add_right ..

theorem bit : Short (fun _ : I => Format.bit.width) := short_const _
theorem addr (h : Poly t f) : Poly t (fun i => (Format.addr (f i)).width) :=
  h.mono (fun _ => (Format.width_addr _).le)
theorem pair (h : Poly t (fun i => (A i).width)) (k : Poly t (fun i => (E i).width)) :
    Poly t (fun i => ((A i).pair (E i)).width) :=
  (h.add k).mono (fun _ => (Format.width_pair ..).le)
theorem vec (h : Poly t (fun i => 2 ^ f i)) (k : Poly t (fun i => (A i).width)) :
    Poly t (fun i => (Format.vec (f i) (A i)).width) :=
  (h.mul k).mono (fun _ => (Format.width_vec ..).le)
theorem pack {n : I → ℕ} (h : Mixed n (fun i => (A i).width)) (k : Mixed n (fun i => (E i).width)) :
    Mixed n (fun i => ((A i).pair (E i)).width) :=
  (h.add k).mono (fun _ => (Format.width_pair ..).le)
theorem many (h : Short (fun i => 2 ^ f i)) (k : Row (fun i => (A i).width)) :
    Row (fun i => (Format.vec (f i) (A i)).width) :=
  (k.left h.block).mono (fun _ => (Format.width_vec ..).le)
end Width

namespace Child
variable {N : (i : Case κ b d B) → Template i.F} {δ : Case κ b d B → ℕ}
  {A : Case κ b d B → Format} (h : Child N δ)
include h

theorem vector (a : Row (fun i => (A i).width)) :
    Cost (fun i => (Format.vec (N i).scheme.m (A i)).width) :=
  (h.cost a).mono (fun _ => (Format.width_vec ..).le)

theorem stack (a : Short (fun i => (A i).width)) :
    Row (fun i => (Format.vec (N i).scheme.h (A i)).width) :=
  (h.layer a.block).mono (fun _ => (Format.width_vec ..).le)

theorem bank (a : Row (fun i => (A i).width)) :
    Cost (fun i => (Fmt.bank (N i).scheme.m (N i).scheme.d (A i)).width) :=
  h.vector (Width.pack (Long.row (Width.vec h.neighbors.long (Width.addr h.address))) a)

theorem attached {Z : (i : I) → Attachment (N i)} (a : Short (fun i => (Z i).ℓ)) :
    Cost (fun i => (Z i).format.width) :=
  Width.pack h.format (h.vector (h.stack (Width.addr a)))

end Child
end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case
end

/-!
# Uniform sorting prices over extensions of the ground field

Choose the exponent of the width threshold before the extension
field is chosen. Mapping a permutation tensor to the extension
preserves its cost and all its zero-one entries.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Prices
open Filter

variable {F : Type} [Field F]

def extend (p : Prices F) (K : Type) [Field K] [Algebra F K] : Prices K where
  w := p.w
  power := p.power
  W := p.W
  tag j v hj hw hv := by
    obtain ⟨m, hm, ht⟩ := p.tag j v hj hw hv
    exact ⟨m, hm, Assembly.tag_map ht⟩

private theorem pad (h A : ℕ) (hh : 16 ≤ h) :
    16 * h + (16 * h) ^ A ≤ h ^ (2 * (A + 1) + 1) := by
  have ha : 16 * h ≤ h ^ 2 := by rw [pow_two]; gcongr
  have hb : h ^ 2 ≤ h ^ (2 * (A + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  have hc : (16 * h) ^ A ≤ h ^ (2 * (A + 1)) := calc
    _ ≤ (h ^ 2) ^ A := Nat.pow_le_pow_left ha _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ ≤ h ^ (2 * (A + 1)) + h ^ (2 * (A + 1)) := Nat.add_le_add (ha.trans hb) hc
    _ ≤ _ := by rw [pow_succ, ← mul_two]; gcongr; omega

theorem eventual (wide : Radix.WideTag F) {τ : ℝ} (hτ : 0 < τ) :
    ∃ R : ℕ, ∀ᶠ n : ℕ in atTop,
      let h := Nat.clog 2 n
      ∀ (K : Type) [Field K] [Algebra F K], ∃ p : Prices K,
        p.w = 16 * h ∧ p.w + p.w ^ p.power ≤ h ^ R ∧ (p.W : ℝ) ≤ (h : ℝ) ^ τ := by
  obtain ⟨A, C, hC, h⟩ := Assembly.wide_cost wide (half_pos hτ)
  refine ⟨2 * (A + 1) + 1, ?_⟩
  have grows := (tendsto_rpow_atTop (half_pos hτ)).comp Shaving.tendsto_height
  filter_upwards [Shaving.tendsto_height.eventually_ge_atTop 16,
    grows.eventually_ge_atTop (C * (16 : ℝ) ^ (τ / 2) + 1)] with n hn hg
  intro t K _ _
  let p : Prices F := ⟨16 * t, A, ⌈C * ((16 * t : ℕ) : ℝ) ^ (τ / 2)⌉₊, h (16 * t)⟩
  have ht : 16 ≤ t := by exact_mod_cast hn
  refine ⟨p.extend K, rfl, pad t A ht, ?_⟩
  have hn' : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  calc
    _ ≤ C * ((16 * t : ℕ) : ℝ) ^ (τ / 2) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ (C * (16 : ℝ) ^ (τ / 2) + 1) * (t : ℝ) ^ (τ / 2) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity),
        add_mul, one_mul, mul_assoc]
      exact add_le_add_right (Real.one_le_rpow hn' (half_pos hτ).le) _
    _ ≤ (t : ℝ) ^ (τ / 2) * (t : ℝ) ^ (τ / 2) := mul_le_mul_of_nonneg_right hg (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity), add_halves]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Prices
end

/-! # The two elementary operations on an attached core -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Packing

def SubroundRule (k : Type) [Field k] : Prop :=
  ∀ (P : Gadget k) Δ, 3 ≤ Δ → ∃ K, 0 < K ∧ Phase k Δ (Δ ^ degreePower) P.b degreePower K P.ratio 1

def ResetRule (k : Type) [Field k] : Prop :=
  ∀ (y w Δ : ℕ) (R : Rotor k (2 ^ y) w) (c : ℝ), 0 < w → 3 ≤ Δ → 4 * coreBins Δ ≤ 2 ^ y →
    1 ≤ c → (Fintype.card R.E : ℝ) ≤ c * (2 : ℝ) ^ y * w →
    ∃ K, 0 < K ∧ Phase k Δ 3 1 (900 + 2 ^ y + 1) K (2 * resetWidth c w) (2 * resetWidth c w)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-! # Interface to a fixed number of reductions on an attached core -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction

open Assembly
variable {F : Type} [Field F] {x y : Wire} {T Y : Template F}

structure Growth (A : Attachment T) (A' : Attachment Y) (r z payload n K H : ℕ) : Prop where
  height : Y.scheme.h + n * r = T.scheme.h
  lower : T.scheme.m ≤ Y.scheme.m
  upper : Y.scheme.m ≤ T.scheme.m + n * r + K
  degree : Y.scheme.d ≤ H
  full : Y.full = true
  single : Y.scheme.k = 0
  spans : 2 ^ Y.scheme.e ≤ H
  stations : A'.k ≤ A.k + n * r + K
  outer : 2 ^ A'.e ≤ 2 ^ A.e + H
  counters : Y.count ≤ (base A r z payload) ^ H
  labels : Y.scheme.ℓ + A'.ℓ ≤ H * (T.scheme.ℓ + A.ℓ) + (base A r z payload) ^ H

variable (A : Attachment T) (L : BorderLimit F x y)

def limit (P : Bound) (K : ℕ) (ρ c σ : ℝ) : Bound :=
  {after L P K ρ c σ with mass := P.mass + 2 * K * (P.width + (L.total + σ))}

structure Start (P : Bound) (p : Prices F) (r b u v z payload d B n K H : ℕ) (σ : ℝ) : Prop
    extends Input A L P p r b u v z payload d B K H σ where
  nonneg : 0 ≤ σ
  height : n * r ≤ T.scheme.h
  space : 2 * (T.scheme.m + n * r + K) ≤ p.w
  reserve : P.mass + 2 * K * (P.width + (L.total + σ)) ≤ L.cap

structure Stop (P : Bound) (p : Prices F) (r u v z payload Δ Δ' C C' n K H : ℕ)
    (ρ c σ : ℝ) where
  next : Template F
  pack : Attachment next
  growth : Growth A pack r z payload n K H
  keys : Finset (Table F)
  few : keys.card ≤ (short A r z payload) ^ H
  transfer : Transforms F ((short A r z payload) ^ H) keys
    (frame A L u z payload Δ C P) (frame pack L v z payload Δ' C' (limit L P K ρ c σ))
    (size (x := x) (y := y) A p r z payload H)

structure Block (k : Type) [Field k] (Δ Δ' b n e K : ℕ) (ρ c : ℝ) : Prop where
  unit : 0 < b
  steps : 0 < n
  overhead : 0 < K
  degree : ∀ C, Δ ≤ C → Δ' ≤ C ^ e
  factor : 0 ≤ ρ
  loss : 0 ≤ c
  run : ∀ C d B, Δ ≤ C → ∃ H, 0 < H ∧ ∀ (F : Type) [Field F] [Fintype F] [Algebra k F]
    {x y : Wire} {T : Template F} (A : Attachment T) (L : BorderLimit F x y)
    (P : Bound) (p : Prices F) (r u v z payload : ℕ) (σ : ℝ),
    Start A L P p r b u v z payload d B n K H σ →
    Nonempty (Stop A L P p r u v z payload Δ Δ' C (C ^ e) n K H ρ c σ)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

section
/-! # Growth of the control parameters in one contraction -/

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Growth
open Assembly

def rate (n K H : ℕ) := n + K + 2 * H + 100

variable {F : Type} {T Y : Template F} {A : Attachment T} {A' : Attachment Y}
  {r z payload n K H : ℕ} (g : Growth A A' r z payload n K H)

private theorem height_le_pow {X : ℕ} (h : 2 ≤ X) (k : ℕ) : k ≤ X ^ k :=
  (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left h _)

include g in
private theorem base_bound :
    base A' r z payload ≤ 8 * (base A r z payload) ^ (n + K + H + 1) := by
  let X := base A r z payload
  let C := X ^ (n + K + H + 1)
  have hx : X = 100 + 2 ^ r + T.scheme.h + Nat.clog 2 (1 + z) + 2 ^ A.k + 2 ^ A.e +
      2 ^ T.scheme.e + payload + Nat.clog 2 (1 + T.scheme.ℓ + A.ℓ) := rfl
  have := Nat.two_pow_pos r
  have := Nat.two_pow_pos A.k
  have := Nat.two_pow_pos A.e
  have := Nat.two_pow_pos T.scheme.e
  have h2 : 2 ≤ X := by omega
  have hX : X ≤ C := Nat.le_pow (by omega)
  have hc : X ^ H ≤ C := Nat.pow_le_pow_right (by omega) (by omega)
  have hH := (height_le_pow h2 H).trans hc
  have hl : 1 + Y.scheme.ℓ + A'.ℓ ≤ (1 + T.scheme.ℓ + A.ℓ) * (C + 1) := by
    have h := g.labels
    change _ ≤ _ + X ^ H at h
    have ht := Nat.mul_le_mul_right (T.scheme.ℓ + A.ℓ) hH
    nlinarith only [h, ht, hc]
  have hlog : Nat.clog 2 (1 + Y.scheme.ℓ + A'.ℓ) ≤ X + C := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    apply hl.trans
    apply Nat.mul_le_mul
    · exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · exact Nat.lt_two_pow_self
  have hs : 2 ^ A'.k ≤ C := calc
    _ ≤ 2 ^ (A.k + n * r + K) := Nat.pow_le_pow_right (by decide) g.stations
    _ = 2 ^ A.k * (2 ^ r) ^ n * 2 ^ K := by rw [pow_add, pow_add, mul_comm n, pow_mul]
    _ ≤ X * X ^ n * X ^ K := by gcongr <;> omega
    _ ≤ _ := by rw [← pow_succ', ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have := g.height
  have := g.outer
  have := g.spans
  change base A' r z payload ≤ 8 * C
  unfold base
  omega

include g in
theorem base_le : base A' r z payload ≤ (base A r z payload) ^ (rate n K H) := by
  let X := base A r z payload
  have hx : 100 ≤ X := by unfold X base; grind
  apply g.base_bound.trans
  calc
    _ ≤ X * X ^ (n + K + H + 1) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by unfold rate; omega)

include g in
theorem short_le : short A' r z payload ≤ (short A r z payload) ^ (rate n K H) := by
  let X := short A r z payload
  let C := X ^ (n + K + H + 1)
  have hx : 100 ≤ X := by unfold X short base; grind
  have hB : base A r z payload ≤ X := by unfold X short; omega
  have hL : T.scheme.ℓ + A.ℓ ≤ X := by unfold X short; omega
  have hc : X ^ H ≤ C := Nat.pow_le_pow_right (by omega) (by omega)
  have hp := (Nat.pow_le_pow_left hB H).trans hc
  have hH := (height_le_pow (by omega : 2 ≤ X) H).trans hc
  have ht : base A' r z payload ≤ 8 * C :=
    g.base_bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB _))
  have hl := g.labels.trans (Nat.add_le_add (Nat.mul_le_mul hH hL) hp)
  have hcnt := g.counters.trans hp
  calc
    _ ≤ 10 * C + C * X := by unfold short; omega
    _ ≤ C * X ^ 2 := by
      rw [mul_comm 10, ← mul_add]
      exact Nat.mul_le_mul_left _ (by nlinarith only [hx])
    _ ≤ _ := by unfold C; rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by unfold rate; omega)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Growth
end

/-!
# Composing quantitative bounds for attached contractions

Growth of the host count is controlled by the number of block
coordinates consumed in the phase. For local work the bound stays
polynomial in the short records without the global address length.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Growth
open Assembly

variable {F : Type} {x y : Wire} {T Y Z : Template F}
  {A : Attachment T} {A' : Attachment Y} {A'' : Attachment Z}
  {r z payload n K H n' K' H' : ℕ}

def join (n K H J : ℕ) := rate n K H * (J + 1) + J + H + 2

theorem add_le (n K H J : ℕ) : H + J ≤ join n K H J := by unfold join; omega

private theorem absorb {X u v k : ℕ} (h : 2 ≤ X) (hu : u < k) (hv : v < k) :
    X ^ u + X ^ v ≤ X ^ k := by
  have hp : 0 < X := by omega
  calc
    _ ≤ X ^ (k - 1) + X ^ (k - 1) := Nat.add_le_add
      (Nat.pow_le_pow_right hp (by omega)) (Nat.pow_le_pow_right hp (by omega))
    _ = X ^ (k - 1) * 2 := by omega
    _ ≤ X ^ (k - 1) * X := Nat.mul_le_mul_left _ h
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]

private theorem first (n K H J : ℕ) : H < join n K H J := by unfold join; omega

private theorem second (n K H J : ℕ) :
    rate n K H + (rate n K H + 1) * J < join n K H J := by
  simp only [join, add_mul, mul_add, mul_one, one_mul]
  omega

private theorem raised {X k : ℕ} (h : 2 ≤ X) : k ≤ X ^ k :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h k)

private theorem base_room (A : Attachment T) (r z payload : ℕ) :
    2 ≤ base A r z payload ∧ 2 ^ r ≤ base A r z payload := by
  unfold base
  have hk := Nat.two_pow_pos A.k
  have hr := Nat.two_pow_pos r
  have he := Nat.two_pow_pos A.e
  have hd := Nat.two_pow_pos T.scheme.e
  omega

private theorem short_room (A : Attachment T) (r z payload : ℕ) :
    2 ≤ short A r z payload ∧ 2 ^ r ≤ short A r z payload := by
  have := base_room A r z payload
  unfold short
  omega

theorem keys (g : Growth A A' r z payload n K H) (J : ℕ) :
    (short A r z payload) ^ H + (short A' r z payload) ^ J ≤ (short A r z payload) ^ (join n K H J) := by
  refine (Nat.add_le_add_left (Nat.pow_le_pow_left g.short_le J) _).trans ?_
  rw [← pow_mul]
  apply absorb (short_room A r z payload).1 (first ..)
  unfold join
  rw [mul_add]
  omega

theorem comp (g : Growth A A' r z payload n K H) (g' : Growth A' A'' r z payload n' K' H') :
    Growth A A'' r z payload (n + n') (K + K') (join n K H H') := by
  let X := base A r z payload
  let j := join n K H H'
  let p := rate n K H
  have hp : 2 ≤ X := (base_room A r z payload).1
  have ht : H + H' < j := by unfold j join; omega
  have hu : p * H' < j := by unfold j join p; rw [mul_add]; omega
  have hv : H' * H ≤ j := by
    have : H ≤ p := by unfold p rate; omega
    exact (Nat.mul_le_mul_left H' this).trans ((mul_comm H' p).trans_le hu.le)
  have hm : (base A' r z payload) ^ H' ≤ X ^ (p * H') := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left g.base_le H'
  refine ⟨?_, g.lower.trans g'.lower, ?_, g'.degree.trans (by omega), g'.full, g'.single,
    g'.spans.trans (by omega), ?_, ?_, g'.counters.trans
      (hm.trans (Nat.pow_le_pow_right (by omega) hu.le)), ?_⟩
  · have := g.height; have := g'.height; rw [add_mul]; omega
  · have := g.upper; have := g'.upper; rw [add_mul]; omega
  · have := g.stations; have := g'.stations; rw [add_mul]; omega
  · have := g.outer; have := g'.outer; omega
  · calc
      _ ≤ H' * (H * (T.scheme.ℓ + A.ℓ) + X ^ H) + X ^ (p * H') :=
        g'.labels.trans (Nat.add_le_add (Nat.mul_le_mul_left _ g.labels) hm)
      _ = (H' * H) * (T.scheme.ℓ + A.ℓ) + (H' * X ^ H + X ^ (p * H')) := by ring
      _ ≤ j * (T.scheme.ℓ + A.ℓ) + (X ^ (H + H') + X ^ (p * H')) := by
        rw [pow_add, mul_comm (X ^ H)]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hv)
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ (raised hp)) _)
      _ ≤ _ := Nat.add_le_add_left (absorb hp ht hu) _

private theorem sum_pow {X C j : ℕ} (hX : 2 ≤ X) (hj : 0 < j) :
    X ^ j + C ≤ (X + C) ^ (j + 1) :=
  (Nat.add_le_add (Nat.pow_le_pow_left (by omega) _) (show C ≤ (X + C) ^ 1 by simp)).trans
    (absorb (by omega) (by omega) (by omega))

private theorem site_count {a b X : ℕ} (h : b ≤ a + n * r + K) (hX : 2 ≤ X) (hr : 2 ^ r ≤ X) :
    2 ^ b ≤ 2 ^ a * X ^ (rate n K H) := by
  calc
    _ ≤ 2 ^ (a + n * r + K) := Nat.pow_le_pow_right (by decide) h
    _ = 2 ^ a * ((2 ^ r) ^ n * 2 ^ K) := by rw [pow_add, pow_add, mul_comm n, pow_mul, mul_assoc]
    _ ≤ 2 ^ a * (X ^ n * X ^ K) := by gcongr
    _ ≤ _ := by rw [← pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by unfold rate; omega))

private theorem pair_cost (g : Growth A A' r z payload n K H) (C J : ℕ) {a b : ℕ}
    (hab : b ≤ a + n * r + K) :
    2 ^ a * (short A r z payload + C) ^ H + 2 ^ b * (short A' r z payload + C) ^ J ≤
      2 ^ a * (short A r z payload + C) ^ (join n K H J) := by
  let X := short A r z payload + C
  let p := rate n K H
  obtain ⟨hh, ht⟩ := short_room A r z payload
  have hu : 2 ≤ X := by omega
  have hb : 2 ^ b ≤ 2 ^ a * X ^ p := site_count hab hu (by omega)
  have hs : short A' r z payload + C ≤ X ^ (p + 1) :=
    (Nat.add_le_add_right g.short_le _).trans (sum_pow hh (by unfold rate; omega))
  calc
    _ ≤ 2 ^ a * X ^ H + (2 ^ a * X ^ p) * (X ^ (p + 1)) ^ J :=
      Nat.add_le_add_left (Nat.mul_le_mul hb (Nat.pow_le_pow_left hs J)) _
    _ = 2 ^ a * (X ^ H + X ^ (p + (p + 1) * J)) := by rw [mul_add, pow_add X p ((p + 1) * J), pow_mul, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (absorb hu (first ..) (second ..))

theorem cost [Field F] (g : Growth A A' r z payload n K H) (J : ℕ) (p : Prices F) :
    size (x := x) (y := y) A p r z payload H + size (x := x) (y := y) A' p r z payload J ≤
      size (x := x) (y := y) A p r z payload (join n K H J) := by
  let C := 100 + p.w + p.w ^ p.power + p.W
  let X := 100 + payload + p.W
  have ha := pair_cost g C J g.upper
  have hb := pair_cost g p.W J (a := T.scheme.m + T.scheme.h) (b := Y.scheme.m + Y.scheme.h)
    (by have := g.height; have := g.upper; omega)
  have ht := absorb (show 2 ≤ X by omega) (first n K H J) (show J < join n K H J by unfold join; omega)
  have hc := Nat.mul_le_mul_left (wd x + wd y) ht
  rw [mul_add] at hc
  rw [add_comm (short A r z payload) C, add_comm (short A' r z payload) C] at ha
  dsimp only [X, C] at hc ha
  dsimp only [size]
  omega

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Growth
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Shipment -/

/-! # Relaxing the degree and resource allowances after a contraction -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction

open Assembly
variable {F k : Type} [Field F] [Field k] {x y : Wire} {T Y : Template F}
  {A : Attachment T} {A' : Attachment Y} {L : BorderLimit F x y}
  {r b u v z payload d B n e K K' H H' Δ Δ' Δ'' C C' : ℕ}
  {ρ c ρ' c' σ : ℝ} {P P' : Bound} {p : Prices F}

theorem relax_frame {X : Snapshot.{1} F x y} {G : Set (Table F)}
    (f : Transforms F H G X (frame A L u z payload Δ C P) n)
    (hd : Δ ≤ Δ') (hc : C ≤ C') (hb : P.load ≤ P'.load)
    (hw : P.width ≤ P'.width) (hm : P.mass ≤ P'.mass) :
    Transforms F H G X (frame A L u z payload Δ' C' P') n := by
  obtain ⟨q, hq, he⟩ := f
  refine ⟨q, hq, fun s => ?_⟩
  obtain ⟨I, _, a, l, ha, hl⟩ := he s
  have h (i : I) : Ready A L z Δ' C' P' (a i).val :=
    { (a i).property.1 with
      simple := fun h => (a i).property.1.simple (hd.trans h)
      bounded := (a i).property.1.bounded.mono hd hc hb
      width := (a i).property.1.width.trans hw
      mass := (a i).property.1.mass.trans hm }
  exact ⟨I, inferInstance, fun i => ⟨(a i).val, h i, (a i).property.2⟩, l, ha, hl⟩

omit [Field F] in
theorem Growth.overhead (g : Growth A A' r z payload n K H) (hk : K ≤ K') :
    Growth A A' r z payload n K' H :=
  { g with upper := g.upper.trans (Nat.add_le_add_left hk _)
           stations := g.stations.trans (Nat.add_le_add_left hk _) }

theorem Phase.block (q : Phase k Δ Δ' b e K ρ c) (hu : 0 < b) (hk : 0 < K)
    (hd : ∀ C, Δ ≤ C → Δ' ≤ C ^ e) (hf : 0 ≤ ρ) (hl : 0 ≤ c) :
    Block k Δ Δ' b 1 e K ρ c := by
  refine ⟨hu, by decide, hk, hd, hf, hl, fun C d B hC => ?_⟩
  obtain ⟨H, hH, run⟩ := q C d B hC
  refine ⟨H, hH, ?_⟩
  intro F _ _ _ x y T A L P p r u v z payload σ h
  obtain ⟨s⟩ := run F A L P p r u v z payload σ h.toInput
  have g : Growth A s.pack r z payload 1 K H :=
    ⟨by simpa only [one_mul] using s.height, s.lower, by simpa only [one_mul] using s.upper,
      s.degree, s.full, s.single, s.spans, by simpa only [one_mul] using s.stations, s.outer, s.counters, s.labels⟩
  refine ⟨⟨s.next, s.pack, g, s.keys, s.few, relax_frame s.transfer le_rfl le_rfl le_rfl le_rfl ?_⟩⟩
  have hx := h.width
  have hs := add_nonneg h.total h.nonneg
  change P.mass + 2 * P.width ≤ P.mass + 2 * K * (P.width + (L.total + σ))
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hk
  nlinarith only [mul_nonneg (sub_nonneg.mpr hK) hx, mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hs]

theorem Start.shrink (h : Start A L P p r b u v z payload d B n K H σ) (hk : K' ≤ K)
    (hh : 0 < H') (hH : H' ≤ H) : Start A L P p r b u v z payload d B n K' H' σ := by
  have hw := h.width
  have hZ := add_nonneg h.total h.nonneg
  have hB := (Nat.cast_nonneg u).trans h.load
  have hs : 0 < short A r z payload := by unfold short base; positivity
  refine { h with
    room := hk.trans h.room
    positive := hh
    small := (Nat.pow_le_pow_right hs hH).trans h.small
    space := (by have := h.space; omega)
    slack := le_trans ?_ h.slack
    reserve := le_trans ?_ h.reserve } <;> gcongr

theorem Block.relax (q : Block k Δ Δ' b n e K ρ c) (hk : K ≤ K') (hρ : ρ ≤ ρ') (hc : c ≤ c') :
    Block k Δ Δ' b n e K' ρ' c' := by
  refine ⟨q.unit, q.steps, q.overhead.trans_le hk, q.degree, q.factor.trans hρ, q.loss.trans hc, fun C d B hC => ?_⟩
  obtain ⟨H, hH, run⟩ := q.run C d B hC
  refine ⟨H, hH, ?_⟩
  intro F _ _ _ x y T A L P p r u v z payload σ h
  obtain ⟨s⟩ := run F A L P p r u v z payload σ (h.shrink hk hH le_rfl)
  have hw := h.width
  have hZ := add_nonneg h.total h.nonneg
  have hb := (Nat.cast_nonneg u).trans h.load
  refine ⟨⟨s.next, s.pack, s.growth.overhead hk, s.keys, s.few,
    relax_frame s.transfer le_rfl le_rfl ?_ ?_ ?_⟩⟩ <;> dsimp only [limit, after] <;> gcongr

theorem Block.degree_mono (q : Block k Δ Δ' b n e K ρ c) (hd : Δ' ≤ Δ'')
    (hf : ∀ C, Δ ≤ C → Δ'' ≤ C ^ e) : Block k Δ Δ'' b n e K ρ c := by
  refine ⟨q.unit, q.steps, q.overhead, hf, q.factor, q.loss, fun C d B hC => ?_⟩
  obtain ⟨H, hH, run⟩ := q.run C d B hC
  refine ⟨H, hH, ?_⟩
  intro F _ _ _ x y T A L P p r u v z payload σ h
  obtain ⟨s⟩ := run F A L P p r u v z payload σ h
  exact ⟨⟨s.next, s.pack, s.growth, s.keys, s.few, relax_frame s.transfer hd le_rfl le_rfl le_rfl le_rfl⟩⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-! # Physical costs of two consecutive blocks -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Block

open Assembly
variable {F : Type} {x y : Wire} {T Y : Template F}
  {A : Attachment T} {A' : Attachment Y} {L : BorderLimit F x y}
  {r z payload n K J H : ℕ} {ρ c τ b σ : ℝ} {P : Bound}

/-- The host address can grow by `K` extra bits. Only the charge
for the *first* block is exponentiated. -/
def fee (K : ℕ) (ρ c : ℝ) := K + K * 2 ^ K + ⌈ρ + c + 1⌉₊ + 1

theorem add_fee (hj : 0 < J) : K + J ≤ fee K ρ c * J := calc
  _ ≤ K * J + J := Nat.add_le_add_right (Nat.le_mul_of_pos_right K hj) J
  _ = (K + 1) * J := by ring
  _ ≤ _ := Nat.mul_le_mul_right _ (by unfold fee; omega)

private theorem load_fee : J * K ≤ fee K ρ c * J := by
  rw [mul_comm J]
  exact Nat.mul_le_mul_right _ (by unfold fee; omega)

theorem chain_load (hl : 0 ≤ P.load) :
    (limit L (limit L P K ρ c σ) J τ b σ).load ≤
      (limit L P (fee K ρ c * J) (τ * ρ) (τ * c + b) σ).load := by
  dsimp only [limit, after]
  rw [← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr load_fee) hl

theorem chain_width :
    (limit L (limit L P K ρ c σ) J τ b σ).width =
      (limit L P (fee K ρ c * J) (τ * ρ) (τ * c + b) σ).width := by
  dsimp only [limit, after]
  ring

theorem chain_mass (hj : 0 < J) (hw : 0 ≤ P.width) (ht : 0 ≤ L.total + σ) (hr : 0 ≤ ρ) (hc : 0 ≤ c) :
    (limit L (limit L P K ρ c σ) J τ b σ).mass ≤
      (limit L P (fee K ρ c * J) (τ * ρ) (τ * c + b) σ).mass := by
  let a := ⌈ρ + c + 1⌉₊
  have hs : ρ * P.width + c * (L.total + σ) + (L.total + σ) ≤ a * (P.width + (L.total + σ)) := calc
    _ ≤ (ρ + c + 1) * (P.width + (L.total + σ)) := by nlinarith only [mul_nonneg hr ht, mul_nonneg hc hw, hw]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (add_nonneg hw ht)
  have hf : K + J * a ≤ fee K ρ c * J := calc
    _ ≤ K * J + J * a := Nat.add_le_add_right (Nat.le_mul_of_pos_right K hj) _
    _ = (K + a) * J := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold fee a; omega)
  dsimp only [limit, after]
  calc
    _ ≤ (P.mass + 2 * K * (P.width + (L.total + σ))) + 2 * J * ((a : ℝ) * (P.width + (L.total + σ))) := by gcongr
    _ = P.mass + 2 * (K + J * a : ℕ) * (P.width + (L.total + σ)) := by push_cast; ring
    _ ≤ _ := by gcongr

theorem chain_seats (g : Growth A A' r z payload n K H) (hl : 0 ≤ P.load) :
    (J : ℝ) * (limit L P K ρ c σ).load * (2 ^ (Y.scheme.m + Y.scheme.h) : ℕ) ≤
      (fee K ρ c * J : ℕ) * P.load * (2 ^ (T.scheme.m + T.scheme.h) : ℕ) := by
  have h : 2 ^ (Y.scheme.m + Y.scheme.h) ≤ (2 ^ K : ℕ) * 2 ^ (T.scheme.m + T.scheme.h) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := g.upper; have := g.height; omega)
  have hf : K * 2 ^ K * J ≤ fee K ρ c * J := Nat.mul_le_mul_right _ (by unfold fee; omega)
  change (J : ℝ) * (K * P.load) * _ ≤ _
  calc
    _ ≤ (J : ℝ) * (K * P.load) * (2 ^ K * 2 ^ (T.scheme.m + T.scheme.h) : ℕ) := by gcongr
    _ = (K * 2 ^ K * J : ℕ) * P.load * (2 ^ (T.scheme.m + T.scheme.h) : ℕ) := by push_cast; ring
    _ ≤ _ := by gcongr

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Block
end

/-! # Reserving wire histories within the frozen-charge bound -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing

namespace Contraction

private def allowance (s : Plan) := 2 * s.K * (s.A * (1 + s.d) ^ 2 + s.A + 1)

def reserve (s : Plan) (L : ℝ) : ℕ := ⌈(allowance s : ℝ) * L⌉₊

/-- One extra unit in the coefficient covers rounding the cap when `1 ≤ L`. -/
def discount (s : Plan) := Nat.clog 2 ((allowance s + 1) * s.D)

variable {s : Plan} {L : ℝ}

theorem le_reserve (hs : s.Fits) (hL : 1 ≤ L) :
    2 * s.K * (s.A * (1 + (s.d : ℝ)) ^ 2 * L + (s.A / Real.sqrt s.D * L + L / s.D)) ≤ reserve s L := by
  have hd : (1 : ℝ) ≤ s.D := Nat.one_le_cast.mpr (le_trans (by decide) (s.two hs))
  calc
    _ ≤ 2 * s.K * (s.A * (1 + (s.d : ℝ)) ^ 2 * L + (s.A * L + L)) := by
      gcongr
      · exact div_le_self (Nat.cast_nonneg _) (Real.one_le_sqrt.mpr hd)
      · exact div_le_self (by linarith) hd
    _ = (allowance s : ℝ) * L := by unfold allowance; push_cast; ring
    _ ≤ _ := Nat.le_ceil _

theorem discount_bound (hs : s.Fits) (hL : 1 ≤ L) :
    s.C * (10000 * L) / Real.sqrt s.D + (reserve s L : ℝ) / (2 : ℝ) ^ (discount s) ≤
      s.A / Real.sqrt s.D * L := by
  have hd : (1 : ℝ) ≤ s.D := Nat.one_le_cast.mpr (le_trans (by decide) (s.two hs))
  have hcap : (reserve s L : ℝ) ≤ (allowance s + 1) * L := calc
    _ ≤ (allowance s : ℝ) * L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ _ := by linarith
  have hsize : ((allowance s : ℝ) + 1) * s.D ≤ (2 : ℝ) ^ (discount s) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ((allowance s + 1) * s.D)
  have small : (reserve s L : ℝ) / (2 : ℝ) ^ (discount s) ≤ L / Real.sqrt s.D := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ ((allowance s : ℝ) + 1) * L * s.D :=
        mul_le_mul hcap (Real.sqrt_le_self_iff.mpr (.inr hd)) (by positivity) (by positivity)
      _ = L * (((allowance s : ℝ) + 1) * s.D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsize (by positivity)
  calc
    _ ≤ s.C * (10000 * L) / Real.sqrt s.D + L / Real.sqrt s.D := add_le_add_right small _
    _ = ((s.C : ℝ) * 10000 + 1) / Real.sqrt s.D * L := by ring
    _ ≤ _ := by gcongr; simp [Plan.A]; linarith

end Contraction

open scoped Classical

theorem Concentrated.reserve {F : Type} {x y : Wire} {h u : ℕ}
    {Q : LocalTerm F x y h u} {s : Plan} (hs : s.Fits) {L : ℝ} {T R g : ℕ}
    {P : Input F x y h s.D T R g (10000 * L)} (hq : Concentrated P Q s.C s.d 10)
    (hL : 1 ≤ L) (hT : 0 < T) (hu : 0 < u) :
    Fringe.Z { Q.fringe (s.two hs) with
      cap := Contraction.reserve s L, discount := Contraction.discount s } ≤ s.A / Real.sqrt s.D * L ∧
      ((Q.host (s.two hs) hu).X : ℝ) ≤ s.A * (1 + (s.d : ℝ)) ^ 2 * L := by
  refine ⟨?_, (hq.raw hs (by positivity) hT hu).2⟩
  refine le_trans ?_ (Contraction.discount_bound hs hL)
  apply add_le_add _ le_rfl
  exact (le_add_of_nonneg_right (Fringe.reserve_nonneg _)).trans (hq.frozen_mass (s.two hs) hT)

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # From a concentrated term to a restorable attached core -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly Packing Finset

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
    (A : Attachment D) (s : Plan) (T : ℕ) (L : ℝ) (z payload : ℕ)

structure Protected {I : Type} [Fintype I] {a b : Wire}
    (G : Fringe a b I) (Z : Border F I x y a b) : Prop where
  cover : ∀ i, (wd (Z.table i).1 + wd (Z.table i).2.1 : ℕ) ≤ G.charge i
  square : (∑ i, G.charge i ^ 2) ≤ (s.A : ℝ) * L * T
  maximum : ∀ i, G.charge i ≤ (s.A : ℝ) * s.D * T
  fixed : ∀ i, G.charge i ≤ (s.C : ℝ) * s.D * T

abbrev fringe : BorderLimit F x y where
  denom := s.D ^ 4
  discount := discount s
  cap := reserve s L
  total := s.A / Real.sqrt s.D * L
  test _ _ _ _ G Z := Protected s T L G Z

abbrev origin : Bound := ⟨T / s.D, s.A * (1 + (s.d : ℝ)) ^ 2 * L, 0⟩

abbrev destination : Bound :=
  ⟨T, (s.ρ * s.A * (1 + (s.d : ℝ)) ^ 2 + s.loss * ((s.A + 1) / Real.sqrt s.D)) * L, reserve s L⟩

abbrev initial := frame (x := x) (y := y) A (fringe s T L) (s.b * z) z payload s.c (s.D ^ s.c) (origin s T L)
abbrev final := frame (x := x) (y := y) A (fringe s T L) z z payload 3 s.full (destination s T L)

variable {A s T L z payload}

theorem allocation (hs : s.Fits) (hz : 0 < z) (hunit : T ≤ z * s.M)
    (X : (final (x := x) (y := y) A s T L z payload).state) :
    Nonempty (X.val.G.Restore s.full s.slots s.slots) := by
  have h := X.property.1
  have hd : (1 : ℝ) ≤ s.D := by exact_mod_cast (show 1 ≤ s.D by have := s.two hs; omega)
  have hcap := s.slots_cover hs T z hunit
  have lower (i : X.val.T) : (z : ℝ) ≤ X.val.L.charge i := by
    obtain ⟨n, hn, he⟩ := h.charge i
    rw [he]
    exact Nat.cast_le.mpr hn
  have upper (i : X.val.T) : X.val.L.charge i ≤ (s.slots : ℝ) * z := calc
    _ ≤ (s.C : ℝ) * s.D * T := h.test.fixed i
    _ ≤ (s.D : ℝ) ^ 2 * T := by
      rw [pow_two]
      gcongr
      exact s.small.trans hs.degree
    _ ≤ (s.D : ℝ) ^ 4 * T := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd (by decide)) (Nat.cast_nonneg _)
    _ ≤ _ := hcap
  have ha : (T : ℝ) ≤ X.val.L.scale * (s.slots * (z : ℝ)) := by
    rw [h.scale, show (fringe (F := F) (x := x) (y := y) s T L).denom = s.D ^ 4 from rfl,
      Nat.cast_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity), mul_comm (T : ℝ)]
    exact hcap
  exact X.val.G.restore s.full s.slots s.slots T z (Nat.cast_pos.mpr hz) h.bounded ha
    (fun i => ⟨lower i, upper i⟩) (fun i => Nat.cast_le.mpr (h.parallel i))

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-!
# Concentration bounds for a specified ordering of the core packets

The presentation fixes a packet order. Changing this order leaves the
initial charge, core width and parallel tether counts unchanged.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly Packing
open scoped Classical

variable {F : Type} {x y : Wire} {h u : ℕ} {s : Plan} (hs : s.Fits)
    (L : ℝ) (Q : LocalTerm F x y h u)

abbrev frozen : Fringe Q.freeze.x Q.freeze.y Q.freeze.Fixed :=
  { Q.fringe (s.two hs) with cap := reserve s L, discount := discount s }

variable (hu : 0 < u) (E : Packets Q.freeze.core u)

abbrev hosted := Q.frame.hostOf hu (frozen hs L Q) rfl E

local notation "G" => hosted hs L Q hu E
local notation "old" => Q.host (s.two hs) hu

theorem hosted_load (v : Q.V) (i : Cell h) : (G).load v i = (old).load v i := by
  have hae := HostNet.load_eq (G) (v, i)
  have hbe := HostNet.load_eq (old) (v, i)
  rw [show (G).past (v, i) = 0 from rfl, Nat.cast_zero, mul_zero, add_zero] at hae
  rw [show (old).past (v, i) = 0 from rfl, Nat.cast_zero, mul_zero, add_zero] at hbe
  exact hae.trans hbe.symm

theorem hosted_width : (G).X = (old).X := by
  have he := Fintype.card_congr ((G).units.bits.symm.trans (old).units.bits)
  simpa only [HostNet.X, Fintype.card_prod, Fintype.card_fin] using he

variable {L Q} {R T g : ℕ} {P : Rounds.Input F x y h s.D T R g (10000 * L)}
    (hc : Concentrated P Q s.C s.d 10)

include hc in
theorem protected_charge (hL : 0 ≤ L) : Protected s T L (frozen hs L Q) Q.freeze.border where
  cover i := Q.cover i.val
  square := hc.frozenSquare.trans (mul_le_mul_of_nonneg_right (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right s.cost_le hL) (Nat.cast_nonneg T))
  maximum i := by
    refine (hc.frozenMax i).trans ?_
    gcongr
    unfold Plan.A
    omega
  fixed := hc.frozenMax

include hc in
theorem hosted_bounded : (G).Bounded s.c (s.D ^ s.c) (origin s T L).load := by
  have hd := s.two hs
  have t := (hc.bounded hd hu (s.small.trans hs.degree)).mono s.small
    (Nat.pow_le_pow_right (by omega) s.small) le_rfl
  exact ⟨t.1, t.2.1, fun v i => (hosted_load hs L Q hu E v i).le.trans (t.2.2 v i)⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-! # Admitting a posted term of the concentration expansion -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Packing Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
    {A : Attachment D} {s : Plan} {z : ℕ} (hs : s.Fits) (L : ℝ)
    (Q : LocalTerm F x y D.scheme.h (s.b * z)) (hu : 0 < s.b * z) (E : Packets Q.freeze.core (s.b * z))
    {rows : A.format.obj} (q : A.Encloses rows (hosted hs L Q hu E) Q.freeze.border)

abbrev incoming : Attachment.Data A x y (s.b * z) where
  T := Q.freeze.Fixed
  a := Q.freeze.x
  b := Q.freeze.y
  L := frozen hs L Q
  G := hosted hs L Q hu E
  Z := Q.freeze.border
  raw := rows
  q := q

variable {L Q hu E} {T R g : ℕ} {P : Rounds.Input F x y D.scheme.h s.D T R g (10000 * L)}
local notation "X" => incoming hs L Q hu E q

theorem incoming_ready (hc : Concentrated P Q s.C s.d 10) (hL : 1 ≤ L) (hT : 0 < T)
    (hv : Nonempty Q.V) (hn : (X).Neutral)
    (hspan : ∀ j, s.b * z ≤ q.core.post.toPresentation.borderWidth j)
    (hi : ∀ i : Q.freeze.Fixed, ∃ n : ℕ, Q.charge i.val = n) :
    Ready A (fringe s T L) z s.c (s.D ^ s.c) (origin s T L) X := by
  have hz : z ≤ s.b * z := Nat.le_mul_of_pos_left z (Nat.pos_of_mul_pos_right hu)
  have hr := hc.reserve hs hL hT hu
  refine ⟨hn, hv, (by intro h; unfold Plan.c at h; omega), hspan, ?_, ?_, rfl, rfl, hr.1, ?_,
    protected_charge hs hc (by positivity), hosted_bounded hs hu E hc, ?_, ?_⟩
  · intro i
    exact hz.trans (Q.parallel (s.two hs) hu i)
  · change 1 / (s.D : ℝ) ^ 4 = 1 / (s.D ^ 4 : ℕ)
    rw [Nat.cast_pow]
  · intro i
    obtain ⟨n, he⟩ := hi i
    refine ⟨n, hz.trans ?_, he⟩
    exact Nat.cast_le.mp ((Q.floor i.val).trans_eq he)
  · change ((hosted hs L Q hu E).X : ℝ) ≤ _
    rw [hosted_width]
    exact hr.2
  · change (↑(∑ _ : Q.V × Cell D.scheme.h, (0 : ℕ)) : ℝ) ≤ 0
    rw [Finset.sum_const_zero, Nat.cast_zero]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-! # Running the core contractions at the scale of a complete round -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly

variable {F k : Type} [Field F] [Field k] {x y : Wire} {D : Template F}

/-- The output carries the same exterior records and frozen-charge bounds. -/
structure Result (A : Attachment D) (s : Plan) (T : ℕ) (L : ℝ) (z payload : ℕ)
    (p : Prices F) (r H : ℕ) where
  next : Template F
  pack : Attachment next
  growth : Growth A pack r z payload s.n s.K H
  keys : Finset (Table F)
  few : keys.card ≤ (short A r z payload) ^ H
  transfer : Transforms F ((short A r z payload) ^ H) keys (initial (x := x) (y := y) A s T L z payload)
    (final pack s T L z payload) (size (x := x) (y := y) A p r z payload H)

private def ceiling (s : Plan) := s.M + s.D ^ 4 + 2 ^ discount s

theorem reduce {s : Plan} (hs : s.Fits)
    (q : Block k s.c 3 s.b s.n s.e s.K s.ρ s.loss) (d : ℕ) :
    ∃ H, 0 < H ∧ ∀ (F : Type) [Field F] [Fintype F] [Algebra k F]
      {x y : Wire} {D : Template F} (A : Attachment D) (T : ℕ) (L : ℝ)
      (z payload : ℕ) (p : Prices F) (r : ℕ),
      1 ≤ L → 0 < z → (s.b * z) * s.D ^ s.c ≤ T → T ≤ z * s.M → s.n * r ≤ D.scheme.h → s.K ≤ 2 ^ r →
      (s.K : ℝ) * T * (2 ^ (D.scheme.m + D.scheme.h) : ℕ) ≤ L * (2 : ℝ) ^ r →
      D.scheme.d ≤ d → D.full = true → D.scheme.k = 0 →
      Nat.clog 2 (Nat.card F) ≤ 2 ^ r → 4 * D.scheme.h ≤ D.scheme.m →
      (short A r z payload) ^ H ≤ D.scheme.m → 2 * (D.scheme.m + s.n * r + s.K) ≤ p.w →
      Nonempty (Result (x := x) (y := y) A s T L z payload p r H) := by
  have hd : (1 : ℝ) ≤ s.D := by exact_mod_cast (show 1 ≤ s.D by have := s.two hs; omega)
  have hd₀ : (0 : ℝ) < s.D := zero_lt_one.trans_le hd
  have hdeg := Nat.le_self_pow (show s.c ≠ 0 by unfold Plan.c; omega) s.D
  obtain ⟨H, hH, run⟩ := q.run (s.D ^ s.c) d (ceiling s) (hs.degree.trans hdeg)
  refine ⟨H, hH, ?_⟩
  intro F _ _ _ x y D A T L z payload p r hL hz hunit hunit' hlen hroom slack hc hf hk hal hfour hsmall hspace
  let X : BorderLimit F x y := fringe s T L
  let P := origin s T L
  have hu : (s.b * z : ℕ) ≤ P.load := (le_div_iff₀ hd₀).mpr (by
    exact_mod_cast (Nat.mul_le_mul_left (s.b * z) hdeg).trans hunit)
  have hmax : P.load ≤ ceiling s * (z : ℝ) := calc
    _ ≤ (T : ℝ) := div_le_self (by positivity) hd
    _ ≤ (z : ℝ) * s.M := by exact_mod_cast hunit'
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (by unfold ceiling; have := Nat.zero_le (2 ^ discount s); omega)) (by positivity)
  have ht : 0 ≤ X.total := by unfold X fringe; positivity
  have hw : 0 ≤ P.width := by unfold P origin; positivity
  have hσ : 0 ≤ L / s.D := by positivity
  have hK : (1 : ℝ) ≤ s.K := by exact_mod_cast q.overhead
  have hres : P.mass + 2 * s.K * (P.width + (X.total + L / s.D)) ≤ X.cap := by
    simpa only [P, origin, zero_add, X, fringe] using le_reserve hs hL
  have hhist : P.mass + 2 * P.width ≤ X.cap := by
    refine le_trans ?_ hres
    nlinarith only [mul_nonneg (sub_nonneg.mpr hK) hw,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) s.K) (add_nonneg ht hσ)]
  have hsl : (s.K : ℝ) * P.load * (2 ^ (D.scheme.m + D.scheme.h) : ℕ) ≤ L / s.D * (2 : ℝ) ^ r := by
    change (s.K : ℝ) * (T / (s.D : ℝ)) * _ ≤ _
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right slack hd₀.le
  have pre : Start A X P p r s.b (s.b * z) z z payload d (ceiling s) s.n s.K H (L / s.D) :=
    ⟨⟨rfl, hz, le_rfl, hu, hmax, (by change 0 < s.D ^ 4; have := s.two hs; positivity),
      (Nat.le_add_left ..).trans (Nat.le_add_right ..), Nat.le_add_left .., ht,
      (Nat.le_mul_of_pos_left _ q.steps).trans hlen, hroom, hc, hf, hk, hH, hal, hfour,
      hsmall, (by omega), hw, le_rfl, hhist, hsl⟩, hσ, hlen, hspace, hres⟩
  obtain ⟨v⟩ := run F A X P p r (s.b * z) z z payload _ pre
  refine ⟨⟨v.next, v.pack, v.growth, v.keys, v.few, relax_frame v.transfer le_rfl (pow_mul ..).ge ?_ ?_ hres⟩⟩
  · change (s.K : ℝ) * (T / (s.D : ℝ)) ≤ T
    rw [← mul_div_assoc, div_le_iff₀ hd₀, mul_comm (T : ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs.overhead) (by positivity)
  · have hh : L / (s.D : ℝ) ≤ L / Real.sqrt s.D :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.sqrt_le_self_iff.mpr (.inr hd))
    calc
      _ ≤ s.ρ * P.width + s.loss * (X.total + L / Real.sqrt s.D) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) q.loss)
      _ = _ := by dsimp only [P, origin, X, fringe, destination]; ring

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-!
# The cost of a transfer using wide tagged permutation

Pad the control width past the sorting threshold. The bound on
the number of contacts pays for the dyadic payload transfer as well.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Prices
open Assembly Coloring

variable {F : Type} [Field F] (W : Prices F)

def transferCost (m V k m' V' k' p : ℕ) :=
  let q := max k k'
  500000 * ((102 + q) ^ 8 + W.W) * (q + 1) ^ 2 * (1 + (V + V') + 2 ^ p * (2 ^ m + 2 ^ m') * (W.w ^ W.power + W.w + 1))

def shipment (size m V k m' V' k' p l n : ℕ) :=
  let v := (Payload.Script.item l p n).width + W.w ^ W.power
  4 * size + (Payload.Script.cost m k m' k' p l v (W.W * (2 ^ m * v)) (W.W * (2 ^ m' * v)) +
    Payload.Script.commandCost m V k m' V' k' (2 ^ p) p l n) +
    W.transferCost m V k m' V' k' p

variable {I : Type*} {X Y : Format} {x : I → X.obj} {y : I → Y.obj} {weight : I → F}
  {u s : ℕ} {L : Set (Table F)} {m V k m' V' k' p l n : ℕ}
local notation "Ch" => PeerLayout.S m V k m' V' k' (2 ^ p)
local notation "Cmd" => Payload.Script m m' p l n

private theorem kernel (hu : 3 ≤ u) (ht : 2 ^ p * ((max k k' + 1) * (2 ^ m + 2 ^ m')) < 2 ^ W.w) :
    Kernel F u L ((Ch).control.pair (Fmt.payload m V k)) (Fmt.payload m' V' k')
      ((Ch).kernel F) (W.transferCost m V k m' V' k' p) := by
  have h := payload_kernel (K := F) (L := L) m V k m' V' k' (2 ^ p) hu ht W.tag
  simp only [payloadChannels] at h
  unfold PeerLayout.S PeerLayout.P transferCost
  exact h

theorem ship {cmd : I → (Cmd).obj} {f : I → (Fmt.payload m V k).obj} {g : I → (Fmt.payload m' V' k').obj}
    (hu : 3 ≤ u) (hm : 1 ≤ m) (hm' : 1 ≤ m') (ht : 2 ^ p * ((max k k' + 1) * (2 ^ m + 2 ^ m')) < 2 ^ W.w)
    (h : Assembly.Computes F u L X (.pair Y Cmd) x (fun i => (y i, cmd i)) weight s)
    (ok : ∀ i b, (Ch).Carries (Payload.Script.decode le_rfl (cmd i)) (f i) b ↔ g i = b) :
    Assembly.Computes F u L (.pair X (Fmt.payload m V k)) (.pair Y (Fmt.payload m' V' k'))
      (fun i => (x i, f i)) (fun i => (y i, g i)) weight (s + W.shipment Y.width m V k m' V' k' p l n) := by
  let v := (Payload.Script.item l p n).width + W.w ^ W.power
  have width : 2 ^ m + 2 ^ m' < 2 ^ W.w :=
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_left _ (by positivity))).trans_lt ht
  have a : m ≤ W.w := ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_add_right _ _).trans_lt width)).le
  have b : m' ≤ W.w := ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_add_left _ _).trans_lt width)).le
  obtain ⟨q, hq, h₁⟩ := W.tag m v hm a (Nat.le_add_left ..)
  obtain ⟨r, hr, h₂⟩ := W.tag m' v hm' b (Nat.le_add_left ..)
  have hh := h.shipped ok hu h₁ h₂ (Nat.le_add_right _ _) (W.kernel hu ht)
  refine hh.mono ?_
  have he : Payload.Script.cost m k m' k' p l v q r ≤
      Payload.Script.cost m k m' k' p l v (W.W * (2 ^ m * v)) (W.W * (2 ^ m' * v)) := by
    unfold Payload.Script.cost
    gcongr
  rw [add_assoc s]
  exact Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.add_le_add_right he _) _) _) _

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Prices
end

/-! # Compacting the frozen selectors after either elementary phase -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Packing Assembly
variable {F : Type} [Field F] {T Y : Template F} {A : Attachment T} {x y : Wire}
  {L : BorderLimit F x y} {k N u z payload Δ C : ℕ} {P : Bound}

theorem Ready.shrink {s : (A.transport Y k).Data x y u}
    (h : Ready (A.transport Y k) L z Δ C P s) (hs : A.Sparse Y k N s.raw) :
    Ready (A.shrink Y k N) L z Δ C P (s.shrink hs) where
  neutral := h.neutral
  live := h.live
  simple := h.simple
  span := by
    change ∀ j, u ≤ (s.q.shrink hs).core.post.toPresentation.borderWidth j
    rw [s.q.shrink_core hs]
    exact h.span
  parallel := h.parallel
  scale := h.scale
  discount := h.discount
  cap := h.cap
  total := h.total
  charge := h.charge
  test := h.test
  bounded := h.bounded
  width := h.width
  mass := h.mass

abbrev interim (A : Attachment T) (Y : Template F) (k N : ℕ) (L : BorderLimit F x y)
    (u z payload Δ C : ℕ) (P : Bound) :=
  (A.transport Y k).frame x y u payload
    (fun s => Ready (A.transport Y k) L z Δ C P s ∧ A.Sparse Y k N s.raw)

theorem shrink {n : ℕ} {W : Set (Table F)} (hu : 3 ≤ n)
    (fit : A.shrinkWidth Y k N ≤ n) (allow : A.shrinkGate Y k N ∈ W) :
    Transforms F n W (interim A Y k N L u z payload Δ C P)
      (frame (A.shrink Y k N) L u z payload Δ C P) (A.shrinkCost Y k N x y payload) :=
  Attachment.shrink_frames hu fit allow (fun _ h => h.2) (fun _ h => h.1.shrink h.2)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-! # The available reserves and address space at the intermediate boundary -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly Block
variable {F : Type} [Field F] {x y : Wire} {T Y : Template F}
  {A : Attachment T} {A' : Attachment Y} {L : BorderLimit F x y}
  {r b b' u v z payload d B n n' K J H G H' : ℕ}
  {ρ c σ : ℝ} {P : Bound} {p : Prices F}

variable (h : Start A L P p r (b * b') u v z payload d B (n + n') (fee K ρ c * J) G σ)

include h

theorem Start.first (hb : 0 < b') (hj : 0 < J) (hh : 0 < H) (hH : H ≤ G) :
    Start A L P p r b u (b' * v) z payload d B n K H σ := by
  have hk := (Nat.le_add_right K J).trans (add_fee (ρ := ρ) (c := c) hj)
  have f := h.shrink hk hh hH
  have hn := Nat.mul_le_mul_right r (Nat.le_add_right n n')
  exact { f with
    units := by rw [h.units, mul_assoc]
    vpos := h.vpos.trans (Nat.le_mul_of_pos_left _ hb)
    height := hn.trans f.height
    space := by have := f.space; omega }

theorem Start.second (hb : 0 < b) (hn : 0 < n') (hk : 0 < K) (hj : 0 < J)
    (hr : 0 ≤ ρ) (hc : 0 ≤ c) (hh : 0 < H') (g : Growth A A' r z payload n K H)
    (hs : (short A' r z payload) ^ H' ≤ (short A r z payload) ^ G) :
    Start A' L (limit L P K ρ c σ) p r b' (b' * v) v z payload H (K * B) n' J H' σ := by
  let Q := limit L P K ρ c σ
  have hfee := add_fee (K := K) (ρ := ρ) (c := c) hj
  have hw := h.width
  have ht := add_nonneg h.total h.nonneg
  have hl := (Nat.cast_nonneg u).trans h.load
  have hw' : 0 ≤ Q.width := add_nonneg (mul_nonneg hr hw) (mul_nonneg hc ht)
  have hm' : 0 ≤ Q.mass := by
    have := h.mass
    unfold Q limit
    positivity
  have hn' : n' * r ≤ Y.scheme.h := by
    have := g.height
    have ht := h.height
    rw [add_mul] at ht
    omega
  have hspace : 2 * (Y.scheme.m + n' * r + J) ≤ p.w := by
    have := g.upper
    have ht := h.space
    rw [add_mul] at ht
    omega
  have hreserve : Q.mass + 2 * J * (Q.width + (L.total + σ)) ≤ L.cap :=
    (chain_mass (τ := 0) (b := 0) hj hw ht hr hc).trans h.reserve
  have hKK : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have hJJ : (1 : ℝ) ≤ J := by exact_mod_cast hj
  refine ⟨⟨rfl, h.zpos, h.vpos, ?_, ?_, h.denom, h.scale.trans (Nat.le_mul_of_pos_left _ hk),
    h.discount.trans (Nat.le_mul_of_pos_left _ hk), h.total, (Nat.le_mul_of_pos_left _ hn).trans hn',
    (Nat.le_add_left J K).trans (hfee.trans h.room), g.degree, g.full, g.single, hh, h.alphabet,
    (by have := h.four; have := g.height; have := g.lower; omega), hs.trans (h.small.trans g.lower),
    (by omega), hw', hm', ?_, (chain_seats g hl).trans h.slack⟩, h.nonneg, hn', hspace, hreserve⟩
  · have hv : b' * v ≤ u := by rw [h.units, mul_assoc]; exact Nat.le_mul_of_pos_left _ hb
    exact ((Nat.cast_le.mpr hv).trans h.load).trans (le_mul_of_one_le_left hl hKK)
  · change K * P.load ≤ (K * B : ℕ) * (z : ℝ)
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h.ceiling (Nat.cast_nonneg _)
  · change Q.mass + 2 * Q.width ≤ L.cap
    refine le_trans ?_ hreserve
    nlinarith only [mul_nonneg (sub_nonneg.mpr hJJ) hw', mul_nonneg (Nat.cast_nonneg (α := ℝ) J) ht]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-!
# Composing contractions with frozen vertices

Form the union of the two finite sets of labels. Since both
transformations use the same border and intermediate port order,
composition sums exactly over the intermediate records.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly
open scoped Classical

variable {F k : Type} [Field F] [Field k] {x y : Wire} {T : Template F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r u v w z payload Δ Δ' Δ'' C C' C'' b b' n n' e e' K J H H' : ℕ} {ρ c τ a σ : ℝ}

private theorem Stop.chain (s : Stop A L P p r u v z payload Δ Δ' C C' n K H ρ c σ)
    (t : Stop s.pack L (limit L P K ρ c σ) p r v w z payload Δ' Δ'' C' C'' n' J H' τ a σ)
    (hj : 0 < J) (hl : 0 ≤ P.load) (hw : 0 ≤ P.width) (ht : 0 ≤ L.total + σ)
    (hr : 0 ≤ ρ) (hc : 0 ≤ c) :
    Nonempty (Stop A L P p r u w z payload Δ Δ'' C C'' (n + n') (Block.fee K ρ c * J)
      (Growth.join n K H H') (τ * ρ) (τ * c + a) σ) := by
  let U := s.keys ∪ t.keys
  let h := s.growth.keys H'
  have h₁ := (Nat.le_add_right ..).trans h
  have h₂ := (Nat.le_add_left ..).trans h
  have f := s.transfer.widen (L' := ↑U) h₁ (fun _ he => Finset.mem_union_left _ he)
  have g := t.transfer.widen (L' := ↑U) h₂ (fun _ he => Finset.mem_union_right _ he)
  refine ⟨⟨t.next, t.pack, (s.growth.comp t.growth).overhead (Block.add_fee hj), U,
    (Finset.card_union_le ..).trans ((Nat.add_le_add s.few t.few).trans h), ?_⟩⟩
  exact relax_frame ((f.comp g).mono (s.growth.cost H' p)) le_rfl le_rfl
    (Block.chain_load hl) Block.chain_width.le (Block.chain_mass hj hw ht hr hc)

theorem Block.comp (s : Block k Δ Δ' b n e K ρ c) (t : Block k Δ' Δ'' b' n' e' J τ a) :
    Block k Δ Δ'' (b * b') (n + n') (e * e') (Block.fee K ρ c * J) (τ * ρ) (τ * c + a) := by
  have hp := (Nat.add_pos_left s.overhead J).trans_le (Block.add_fee (ρ := ρ) (c := c) t.overhead)
  refine ⟨Nat.mul_pos s.unit t.unit, Nat.add_pos_left s.steps _, hp, ?_, mul_nonneg t.factor s.factor,
    add_nonneg (mul_nonneg t.factor s.loss) t.loss, fun C d B hC => ?_⟩
  · intro C hC
    rw [pow_mul]
    exact t.degree _ (s.degree C hC)
  obtain ⟨H, hH, step⟩ := s.run C d B hC
  obtain ⟨H', hH', next⟩ := t.run (C ^ e) H (K * B) (s.degree C hC)
  have hs := (Nat.le_add_right H H').trans (Growth.add_le n K H H')
  refine ⟨Growth.join n K H H', hH.trans_le hs, ?_⟩
  intro F _ _ _ x y T A L P p r u v z payload σ h
  obtain ⟨f⟩ := step F A L P p r u (b' * v) z payload σ (h.first t.unit t.overhead hH hs)
  have h' := h.second s.unit t.steps s.overhead t.overhead s.factor s.loss hH' f.growth
    ((Nat.le_add_left ..).trans (f.growth.keys H'))
  obtain ⟨g⟩ := next F f.pack L _ p r (b' * v) v z payload σ h'
  rw [pow_mul]
  exact f.chain g t.overhead ((Nat.cast_nonneg u).trans h.load) h.width
    (add_nonneg h.total h.nonneg) s.factor s.loss

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-! # Repeated contraction and degree reset on an attached core -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Packing

variable {k : Type} [Field k]

private theorem subrounds (sub : SubroundRule k) (P : Gadget k) (Δ : ℕ) (hΔ : 3 ≤ Δ)
    (t : ℕ) (ht : 0 < t) :
    ∃ K c, Block k Δ (Δ ^ (degreePower ^ t)) (P.b ^ t) t (degreePower ^ t) K (P.ratio ^ t) c := by
  have step (D : ℕ) (hd : 3 ≤ D) :
      ∃ K, Block k D (D ^ degreePower) P.b 1 degreePower K P.ratio 1 := by
    obtain ⟨K, hK, p⟩ := sub P D hd
    exact ⟨K, p.block P.pos hK (fun _ h => Nat.pow_le_pow_left h _) P.ratio_bounds.1 zero_le_one⟩
  have : 0 < degreePower := by decide
  induction t, ht using Nat.le_induction with
  | base =>
    obtain ⟨K, p⟩ := step Δ hΔ
    exact ⟨K, 1, by simpa only [pow_one] using p⟩
  | succ t _ ih =>
    obtain ⟨K, c, p⟩ := ih
    obtain ⟨K', q⟩ := step (Δ ^ (degreePower ^ t)) (hΔ.trans (Nat.le_self_pow (by positivity) _))
    have h := p.comp q
    rw [← pow_mul Δ (degreePower ^ t) degreePower, ← pow_succ degreePower,
      ← pow_succ P.b, ← pow_succ' P.ratio] at h
    exact ⟨_, _, h⟩

private theorem beat (sub : SubroundRule k) (reset : ResetRule k) (tag : Radix.WideTag k)
    (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    ∃ b n e K c, 0 < e ∧ Block k Δ 3 b n e K (1 / 2) c := by
  obtain ⟨P⟩ := gadget_exists k
  obtain ⟨t, y, w, R, c, ht, hw, hc, hsize, en, hdecay⟩ :=
    choose_rotor (.inl tag) Δ degreePower P.ratio 250 P.ratio_bounds.1 P.ratio_bounds.2 (by norm_num)
  obtain ⟨K, a, p⟩ := subrounds sub P Δ hΔ t ht
  have : 0 < degreePower := by decide
  let D := Δ ^ (degreePower ^ t)
  have hd : 3 ≤ D := hΔ.trans (Nat.le_self_pow (by positivity) _)
  have enough : 4 * coreBins D ≤ 2 ^ y := by
    simpa only [coreBins, mul_assoc] using en D le_rfl
  obtain ⟨K', hK', q⟩ := reset y w D R c hw hd enough hc
    ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hsize)
  have hp : 0 ≤ 2 * resetWidth c w := by unfold resetWidth; positivity
  have q' := q.block (by decide) hK'
    (fun C hC => (hd.trans hC).trans (Nat.le_self_pow (by positivity) C)) hp hp
  have bound : 2 * resetWidth c w ≤ 250 * (1 + c + Nat.clog 2 w) := by
    unfold resetWidth
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 w)]
  have decrease := (mul_le_mul_of_nonneg_right bound (pow_nonneg P.ratio_bounds.1 t)).trans hdecay
  exact ⟨_, _, _, _, _, by positivity, (p.comp q').relax le_rfl decrease le_rfl⟩

/-- Prepending the same block keeps its composition fee fixed. The loss
after each repetition is bounded by a geometric sum. -/
theorem Block.iterate {Δ b n e K : ℕ} {c : ℝ} (p : Block k Δ 3 b n e K (1 / 2) c)
    (hΔ : 3 ≤ Δ) (he : 0 < e) (t : ℕ) (ht : 0 < t) :
    Block k Δ 3 (b ^ t) (n * t) (e ^ t) ((fee K (1 / 2) c) ^ t) ((1 / 2) ^ t) (2 * c) := by
  let H := Block.fee K (1 / 2) c
  have w := p.degree_mono hΔ (fun D hd => hd.trans (Nat.le_self_pow he.ne' D))
  have hk : K ≤ H := by unfold H Block.fee; omega
  have hit (t : ℕ) (ht : 0 < t) :
      Block k Δ 3 (b ^ t) (n * t) (e ^ t) (H ^ t) ((1 / 2) ^ t) (2 * c * (1 - (1 / 2) ^ t)) := by
    induction t, ht using Nat.le_induction with
    | base =>
      simp only [Nat.succ_eq_add_one, Nat.zero_add, pow_one, mul_one, show 2 * c * (1 - (1 / 2)) = c by ring]
      exact p.relax hk le_rfl le_rfl
    | succ t _ ih =>
      have h := w.comp ih
      rw [show Block.fee K (1 / 2) c = H from rfl,
        ← pow_succ' b, ← pow_succ' e, ← pow_succ' H, ← pow_succ (1 / 2 : ℝ),
        show n + n * t = n * (t + 1) by ring,
        show (1 / 2 : ℝ) ^ t * c + 2 * c * (1 - (1 / 2) ^ t) = 2 * c * (1 - (1 / 2) ^ (t + 1)) by rw [pow_succ]; ring] at h
      exact h
  refine (hit t ht).relax le_rfl le_rfl ?_
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) p.loss) (sub_le_self _ (by positivity))

/-- For any positive number of repetitions the core degree returns to three
and the width factor halves at each repetition, with uniformly bounded loss. -/
theorem beats (sub : SubroundRule k) (reset : ResetRule k) (tag : Radix.WideTag k)
    (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    ∃ (b n e H : ℕ) (C : ℝ), 0 < n ∧ 0 < e ∧ ∀ t : ℕ, 0 < t →
      Block k Δ 3 (b ^ t) (n * t) (e ^ t) (H ^ t) ((1 / 2) ^ t) C := by
  obtain ⟨b, n, e, K, c, he, p⟩ := beat sub reset tag Δ hΔ
  exact ⟨b, n, e, Block.fee K (1 / 2) c, 2 * c, p.steps, he, p.iterate hΔ he⟩

/-- Fix the degree scale and repetition count together so that restoring
the core fits the next round's budgets. -/
theorem plan (sub : SubroundRule k) (reset : ResetRule k) (tag : Radix.WideTag k)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (C d₀ : ℕ) :
    ∃ s : Plan, s.C = C ∧ d₀ ≤ s.d ∧ s.Fits ∧ 0 < s.v ∧ 0 < s.p ∧
      (s.p : ℝ) ≤ s.v * (1 + δ / 3) ∧ Block k s.c 3 s.b s.n s.e s.K s.ρ s.loss := by
  obtain ⟨b, n, e, H, B, _, _, run⟩ := beats sub reset tag (C + 12) (by omega)
  obtain ⟨d, v, p, hlarge, hv, hp, hvp, hb, hK, hm, hq, ha⟩ :=
    choose_restart (C + 12) e b H (d₀ + C + 12) (↑(10000 * (C + 1) : ℕ)) B δ
      (by positivity) (run 1 (by decide)).loss hδ hd
  let s : Plan := ⟨C, d, v, p, b ^ (2 * v), n * (2 * v), e ^ (2 * v), H ^ (2 * v), B⟩
  have grow : d < s.D := Nat.lt_two_pow_self
  have fits : s.Fits := ⟨(show C + 12 ≤ s.D by omega), hK, hb, hm, hq, ha⟩
  exact ⟨s, rfl, show d₀ ≤ d by omega, fits, hv, hp, hvp, run (2 * v) (by omega)⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end


