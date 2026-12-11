-- Prove2me | Definitions.hex_37.hex_ff.Def_SQChunk053
-- name    : SQChunk053
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T01:06:02.134765+00:00
-- url     : https://prove2.me/theorems/37fff1c4-677f-5f94-8e67-7a5ff400b358
-- title:
--   SQChunk053
-- statement:
--   SQChunk053 following staged handoff handoffs/squareexp/chunk_53.lean (Def_SQChunk053). Squareexp chunk 53 continuing SQ sequence; predecessor SQChunk052 is now published (job 86a85034 PUBLISHED tid 44165417-789d-5841-b864-0da208a32ede, run154 GET-once). Imports Def_SQChunk052 among others. Sandbox-validated under Lean v4.33.1 (lake build EXIT0 run154).
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/chunk_53.lean (gate run154).

import Definitions.hex_da.hex_47.Def_SQChunk014
import Definitions.hex_a4.hex_b5.Def_SQChunk015
import Definitions.hex_08.hex_7d.Def_SQChunk019
import Definitions.hex_6b.hex_5a.Def_SQChunk050
import Definitions.hex_a1.hex_22.Def_SQChunk051
import Definitions.hex_44.hex_16.Def_SQChunk052
import Mathlib.GroupTheory.Perm.ViaEmbedding

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reads -/

/-!
# Emitting raw history keys

A stamp contains the block and the optional return hop to the original
host. One stub number completes the record for an old wire end. For a
matched pair the two rows are in thick, thin order.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
open Coloring Packing HostNet History.Subround Spectral.Tensor
open scoped Classical

namespace Emission

abbrev Stamp (d h : ℕ) := Option (B d) × B h
abbrev Tip (d w h : ℕ) := Stamp d h × B w

variable {d w h b : ℕ}

def station (x : Stamp d h) : AtomKey d w h := (x, .inl ())
def checker (x : Stamp d h) : AtomKey d w h := (x, .inr (.inr ()))

def party (col : Bool) (tips : Fin 2 → Bool → Tip d w h) (j : Fin 6) : AtomKey d w h :=
  let c := roleCode col j
  let x := tips c.1 c.2
  (x.1, .inr (.inl (x.2, j)))

def stub (x : Tip d w h) (side : Bool) : StubKey d w h := ((checker x.1, side), x.2)

def exterior (x : Stamp d h) (j : B w) : SpanKey d w h b := .inl ((station x, false), j)

def demand (x : Tip d w h) (side : Bool) : SpanKey d w h b := .inl (stub x side)

def supply (col : Bool) (tips : Fin 2 → Bool → Tip d w h) (kind : Match.Kind b) (side : Bool) :
    SupplyKey d w h b :=
  (side, match kind with
    | .inl (j, k) => .inl (party col tips (cond side (sixPair j).2 (sixPair j).1), j, k)
    | .inr k => .inr (stub (tips 1 side) side, k))

/-- A loop has one hidden name. Both of its ends refer to its source. -/
def pointer (col : Bool) (tips : Fin 2 → Bool → Tip d w h)
    (kind : Match.Kind b) (loop side : Bool) : Bool × SpanKey d w h b :=
  (loop, .inr (supply col tips kind (if loop then false else side)))

/-- An equality constraint reads its old full-width end and one
separate span per replacement bundle. All reads start at offset zero. -/
def check (tips : Bool → Tip d w h) (loop side : Bool) :
    Option (Fin b) → Bool × SpanKey d w h b
  | none => (true, demand (tips side) side)
  | some k => pointer false (fun _ => tips) (.inr k) loop side

end Emission

variable {T F : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {h u d w : ℕ}
  {G : HostNet F L h u} (q : Navigation G d w)
  {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (col : Bool)

def stamp (v : G.V × Cell h) : Emission.Stamp d h :=
  (q.reverse (g.route m col v.1 v.2).1 v.1, cellIndex h v.2)

def tip (e : G.E) (side : Bool) : Emission.Tip d w h :=
  (q.stamp g m col (Scheme.side G e side, G.ix e), q.stub e side)

def tips (t : m.items) (j : Fin 2) := q.tip g m col (m.pairEdge (t, j))

theorem atom_station (v : G.diagram.V) :
    q.atomKey g m col (.inl v) = Emission.station (q.stamp g m col (G.units.place v)) := rfl

theorem atom_checker (v : G.V × Cell h) :
    q.atomKey g m col (.inr (.inr v)) = Emission.checker (q.stamp g m col v) := rfl

theorem atom_party (t : m.items) (j : Fin 6) :
    q.atomKey g m col (.inr (.inl ⟨t, j⟩)) = Emission.party col (q.tips g m col t) j := by
  have he : g.rep m col t j = (Scheme.side G (G.via g m col j t) (roleCode col j).2,
      G.ix (G.via g m col j t)) := by rw [G.role]; cases (roleCode col j).2 <;> rfl
  change (q.stamp g m col (g.rep m col t j), _) = _
  rw [he]
  rfl

theorem stub_eq (e : G.E) (s : Bool) :
    q.stubKey g m col e s = Emission.stub (q.tip g m col e s) s := rfl

variable [Field F] (P : Gadget F) (i : g.Choice m P)

def eventTips : g.Supply m P i → Fin 2 → Bool → Emission.Tip d w h
  | .inl ⟨t, _, _⟩ => q.tips g m col t
  | .inr (e, _) => fun _ => q.tip g m col e.val

def eventKind : g.Supply m P i → Match.Kind P.b
  | .inl ⟨t, j, k⟩ => .inl (j, k.castLE (by
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (P.cost _ (i t).2.property).le))
  | .inr (_, j) => .inr j

theorem supply_eq (e : g.Supply m P i) (s : Bool) :
    q.supplyKey g m col P i e s =
      Emission.supply col (q.eventTips g m col P i e) (eventKind g m P i e) s := by
  rcases e with ⟨t, j, a⟩ | ⟨t, a⟩
  · cases s <;> simp only [supplyKey, supplyAtom, Grouping.supplies, eventKind, eventTips,
      Emission.supply, Bool.cond_false, Bool.cond_true, atom_party]
  · rfl

theorem hidden_old (e : G.E) (s : Bool) :
    q.hiddenKey g m P i (cond s (.inr (.inl e)) (.inl e)) =
      Emission.demand (q.tip g m (g.layout m P i) e s) s := by cases s <;> rfl

theorem hidden_new (e : g.Supply m P i) (s : Bool) :
    let c := g.layout m P i
    (true, q.hiddenKey g m P i (.inr (.inr e))) =
      Emission.pointer c (q.eventTips g m c P i e) (eventKind g m P i e) true s := by
  simp only [hiddenKey, Emission.pointer, ite_true, supply_eq]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
open Coloring Packing History.Subround
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z d : ℕ}
    (P : Gadget F) (G : HostNet F L h (P.b * z))
    {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
    (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (i : g.Choice m P)
    {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G.diagram)
    (q : Navigation G d S.e)

theorem visible_old (e : p.BorderSpan) :
    q.faceKey P G g m i p (.inl e) =
      Emission.exterior (q.stamp g m (g.layout m P i) (G.units.place e.val.1)) e.val.2 := rfl

theorem visible_new (e : g.Survivors m P i) (s : Bool) :
    let c := g.layout m P i
    (false, q.faceKey P G g m i p (.inr (e, s))) =
      Emission.pointer c (q.eventTips g m c P i e.val) (eventKind g m P i e.val) false s := by
  simp only [faceKey, Emission.pointer, Bool.false_eq_true, ite_false, supply_eq]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
end

/-! # Reading the stub and reverse hop of an emitted contact -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u h : ℕ}
  {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u) (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)

local notation "H" => G.regroup a ha
local notation "q" => p.navigation hu a ha

theorem record_stub (c : Color (h - a)) (e : (H).E) :
    (((p.records a ha g c ((H).src e)).2.1 (cellIndex _ ((H).ix e))).2 ((q).stub e false)).2 =
      ((q).slot ((H).src e) ((H).dst e), (q).stub e true) := by
  change G.E at e
  change (p.localStub (G.src e) ((splitCell a ha).symm
    (ancestor ha (G.ix e), (cellIndex _).symm (cellIndex _ (suffix a (G.ix e)))))
    (p.stub e false)).2 = _
  rw [Equiv.symm_apply_apply, show (ancestor ha _, suffix a _) = splitCell a ha (G.ix e) from rfl,
    Equiv.symm_apply_apply]
  exact p.local_slot e

/-- Read the opposite stub at a given grouped occurrence. -/
def receiving (v : G.V × Cell a) (b : B (h - a)) (s : B S.e) :=
  (S.decode ((r (p.host v.1)).2 (p.block ((splitCell a ha).symm
    (v.2, (cellIndex _).symm b))))).peer 0 s

omit [Fintype T] in
theorem receiving_eq (e : (H).E) :
    p.receiving a ha ((H).dst e) (cellIndex _ ((H).ix e)) ((q).stub e true) =
      some ((q).slot ((H).dst e) ((H).src e), 0, (q).stub e false) := by
  change G.E at e
  unfold receiving
  rw [Equiv.symm_apply_apply]
  change (S.decode ((r (p.host (G.dst e))).2
    (p.block ((splitCell a ha).symm (splitCell a ha (G.ix e)))))).peer 0 (p.stub e true) = _
  rw [Equiv.symm_apply_apply]
  exact p.link e true

omit [Fintype T] in
theorem reverse_eq (e : (H).E) :
    (q).reverse ((H).dst e) ((H).src e) =
      if (H).dst e = (H).src e then none else
        (p.receiving a ha ((H).dst e) (cellIndex _ ((H).ix e)) ((q).stub e true)).map Prod.fst := by
  rw [receiving_eq]
  rfl

variable (m : Matchings a ha g) (ctl : p.Controls hu a ha g m)

local notation "data" => p.records a ha g m.color

/-- Locate the receiving stub of the thick mate of a sampled thin row. -/
def mateAddress {d n e l : ℕ} (x : (Match.Input d n e e l).obj) (b : B n) : B n × B e :=
  let ctrl := (Match.rows x).control
  let i := Match.rowIndex n e (ctrl.2 (Match.sampleRow ctrl.1 b))
  (i.1, ((x.2.1 i.1).2 i.2).2.2)

include ctl in
theorem mateAddress_eq (col : Bool) (v : (H).V) (b : Cell (h - a))
    (hm : (g.route m col v b).1 ≠ v) :
    ∃ e : (H).E, (H).src e = v ∧ (H).dst e = (g.route m col v b).1 ∧
      mateAddress (data v) (cellIndex _ b) = (cellIndex _ ((H).ix e), (q).stub e true) := by
  cases col
  · exact (hm rfl).elim
  let chart := p.chart hu a ha g m ctl
  let row := Match.rows (data v)
  let i := Match.sampleRow row.control.1 (cellIndex _ b)
  have hs : row.control.1 i = true := by
    have hh := (chart.stubs.motion_spec _ _ chart.records chart.controls
      (g.loc v b) b (chart.labels v b)).1
    change row.control.1 i = _ at hh
    rw [hh]
    cases he : m.plan (g.loc v b) b with
    | none =>
      exfalso
      apply hm
      change ((m.plan (g.loc v b) b).getD (g.loc v b)).1 = v
      rw [he]
      rfl
    | some _ => rfl
  obtain ⟨j, hj⟩ := (chart.marks (v, i)).mp hs
  have hjv : (H).src j.val = v := congrArg Prod.fst hj
  have hji : chart.stubs.pos j.val = i := congrArg Prod.snd hj
  have hjb : (H).ix j.val = b := by
    apply (cellIndex _).injective
    have hb := Match.sampleRow_block row.control.1 (cellIndex _ b)
    change (Match.rowIndex _ _ i).1 = _ at hb
    rw [← hji, Match.Stubs.pos, Equiv.apply_symm_apply] at hb
    exact hb
  let e := m.mate j
  have he : (H).src e = v := (congrArg Sigma.fst (m.spec j).2.1).trans hjv
  have hd : (H).dst e = (g.route m true v b).1 := by
    rw [← hjv, ← hjb, g.route_thin m true j]
    rfl
  refine ⟨e, he, hd, ?_⟩
  have hp := chart.controls.mate j
  change chart.stubs.pos e = (Match.rows (data ((H).src j.val))).control.2 (chart.stubs.pos j.val) at hp
  rw [hjv, hji] at hp
  unfold mateAddress
  dsimp only
  rw [← hp, Match.Stubs.pos, Equiv.apply_symm_apply, ← he]
  have hr := congrArg Prod.snd (p.record_stub hu a ha g m.color e)
  exact Prod.ext rfl hr

include ctl in
theorem reverse_move (col : Bool) (v : (H).V) (b : Cell (h - a)) :
    let t := (g.route m col v b).1
    let addr := mateAddress (data v) (cellIndex _ b)
    (q).reverse t v = if t = v then none else (p.receiving a ha t addr.1 addr.2).map Prod.fst := by
  dsimp only
  by_cases hm : (g.route m col v b).1 = v
  · rw [if_pos hm]
    exact if_pos hm
  obtain ⟨e, hs, hd, he⟩ := p.mateAddress_eq hu a ha g m ctl col v b hm
  rw [he, ← hd, ← hs]
  exact p.reverse_eq hu a ha e

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting
end

/-!
# Reading the raw history keys from row and movement records

A moved occurrence needs the return stub of the sampled row's mate.
The other three fields are the block, orientation and stub in an old
edge record. The computation uses no global edge identifier.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing
open scoped Classical

namespace Navigation.Emission

variable {V : Type} {d h w ℓ : ℕ}
    (nav : V → B d → V) (data : V → (Match.Input d h w w ℓ).obj)
    (recv : V → B h → B w → Option (B d)) (col : Bool)

def stampAt (v : V) (t : B h) : Stamp d h :=
  let dst := (Match.follow nav v (Match.action col (data v) t)).1
  let addr := Scheme.Posting.mateAddress (data v) t
  (if dst = v then none else recv dst addr.1 addr.2, t)

def tipAt (v : V) (i : B (h + w)) (side : Bool) : Tip d w h :=
  let (b, j) := Match.rowIndex h w i
  let dst := (((data v).2.1 b).2 j).2
  let host := cond side (nav v dst.1) v
  (stampAt nav data recv col host b, cond side dst.2 j)

def partyTips (v : V) (i : B (h + w)) (j : Fin 2) :=
  tipAt nav data recv col v (if j = 0 then (Match.rows (data v)).control.2 i else i)

def supplyTips {b : ℕ} (e : Match.Candidate V (h + w) b) : Fin 2 → Bool → Tip d w h :=
  match e.2 with
  | .inl _ => partyTips nav data recv col e.1.1 e.1.2
  | .inr _ => fun _ => tipAt nav data recv col e.1.1 e.1.2

end Navigation.Emission

namespace Scheme.Posting
open Navigation.Emission

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u h : ℕ}
  {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u) (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)
  (m : Matchings a ha g) (ctl : p.Controls hu a ha g m) (col : Bool)

local notation "H" => G.regroup a ha
local notation "q" => p.navigation hu a ha
local notation "c" => p.chart hu a ha g m ctl
local notation "data" => p.records a ha g m.color

def recv (v : (H).V) (t : B (h - a)) (i : B S.e) : Option (B S.d) :=
  (p.receiving a ha v t i).map Prod.fst

include ctl in
theorem stamp_eq (v : (H).V) (t : Cell (h - a)) :
    (q).stamp g m col (v, t) =
      stampAt (p.groupNav a) data (p.recv a ha) col v (cellIndex _ t) := by
  have he := congrArg Prod.fst ((c).moved col v t)
  change (Match.follow _ v (Match.action col (data v) (cellIndex _ t))).1 = (g.route m col v t).1 at he
  let addr := mateAddress (data v) (cellIndex _ t)
  let f (w : (H).V) := if w = v then none else p.recv a ha w addr.1 addr.2
  have hr : (q).reverse (g.route m col v t).1 v = f (g.route m col v t).1 :=
    p.reverse_move hu a ha g m ctl col v t
  exact Prod.ext (hr.trans (congrArg f he.symm)) rfl

theorem tip_eq (e : (H).E) (b : Bool) :
    (q).tip g m col e b =
      tipAt (p.groupNav a) data (p.recv a ha) col ((H).src e) ((c).stubs.pos e) b := by
  have hpos : Match.rowIndex _ _ ((c).stubs.pos e) =
      (cellIndex _ ((H).ix e), (q).stub e false) := Equiv.apply_symm_apply _ _
  have hdst : p.groupNav a ((H).src e) ((q).slot ((H).src e) ((H).dst e)) = (H).dst e :=
    (c).contacts e
  unfold tipAt
  rw [hpos]
  simp only [p.record_stub hu a ha g m.color e, hdst]
  cases b <;> simp only [Navigation.tip, Scheme.side, Bool.cond_false, Bool.cond_true,
    p.stamp_eq hu a ha g m ctl] <;> rfl

theorem tips_eq (t : m.items) :
    (q).tips g m col t =
      partyTips (p.groupNav a) data (p.recv a ha) col ((H).src t.val) ((c).stubs.pos t.val) := by
  have hp : (Match.rows (data ((H).src t.val))).control.2 ((c).stubs.pos t.val) =
      (c).stubs.pos (m.mate t) := ((c).controls.mate t).symm
  have hs : (H).src (m.mate t) = (H).src t.val := congrArg Sigma.fst (m.spec t).2.1
  funext j b
  fin_cases j
  · change (q).tip g m col (m.mate t) b = tipAt _ _ _ _ _ _ _
    rw [p.tip_eq hu a ha g m ctl, hs, ← hp]
    rfl
  · exact p.tip_eq hu a ha g m ctl col t.val b

variable (P : Gadget F) (i : g.Choice m P)

theorem eventTips_eq (e : g.Supply m P i) :
    (q).eventTips g m col P i e =
      supplyTips (p.groupNav a) data (p.recv a ha) col ((c).event P i e) := by
  rcases e with ⟨t, j, s⟩ | ⟨t, s⟩
  · exact p.tips_eq hu a ha g m ctl col t
  · funext j b
    exact p.tip_eq hu a ha g m ctl col t.val b

theorem eventKind_eq (e : g.Supply m P i) :
    Navigation.eventKind (G := H) g m P i e = ((c).event P i e).2 := by
  rcases e with ⟨t, j, s⟩ | ⟨t, s⟩ <;> rfl

/-- Both endpoints use their old offset, even if the occurrence moves. -/
theorem old_offset (e : (H).E) (s : Bool) (t : Fin u) :
    let name := tipAt (p.groupNav a) data (p.recv a ha) col ((H).src e) ((c).stubs.pos e) s
    let j := p.toSeating.ends (endBit G e s t)
    j.1.2 = name.2 ∧ j.2.val = t.val := by
  dsimp only
  rw [← p.tip_eq hu a ha g m ctl]
  obtain ⟨he, ht⟩ := p.ordered e s t
  exact ⟨congrArg Prod.snd he, ht⟩

/-- Reading either address gives the anchor of the corresponding factor,
so the opposite endpoint can be located from this same event. -/
theorem event_anchor (e : g.Supply m P i) (s : Bool) :
    let j := (c).event P i e
    let path := Match.paths (p.groupNav a) data col j
    (c).site ((H).anchor g m col (Navigation.supplyAtom (G := H) g m P i e s)) =
      Match.readPath (p.groupNav a) j.1.1 (cond s path.2 path.1) := by
  have he := (c).read_event P i col e
  dsimp only
  rw [Navigation.supply_anchor (G := H) g m col P i e s]
  cases s
  · exact (congrArg Prod.fst he).symm
  · exact (congrArg Prod.snd he).symm

end Scheme.Posting
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Comparing rooted neighborhoods by short addresses

A walk is recorded last hop first. Equality of two neighborhoods
requires the same local records along every bounded walk and the
same coincidence pattern of visited hosts. Absolute names may differ.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Window
open Coloring Match Navigation.Emission
open scoped Classical

variable {V W X : Type} {d h e ℓ : ℕ}

def visit (nav : V → B d → V) (root : V) (path : List (B d)) :=
  path.foldr (fun i v => nav v i) root

structure Env (V X : Type) (d h e ℓ : ℕ) where
  nav : V → B d → V
  data : V → (Input d h e e ℓ).obj
  recv : V → B h → B e → Option (B d)
  extra : V → X
  root : V

namespace Env
variable (α : Env V X d h e ℓ)
def node := visit α.nav α.root
abbrev stamp := stampAt α.nav α.data α.recv
abbrev tip := tipAt α.nav α.data α.recv
abbrev tips := partyTips α.nav α.data α.recv
abbrev supplies {b : ℕ} := supplyTips (b := b) α.nav α.data α.recv
end Env

variable (α : Env V X d h e ℓ) (β : Env W X d h e ℓ)

def Related (n : ℕ) (v : V) (w : W) : Prop :=
  ∃ path, path.length ≤ n ∧ α.node path = v ∧ β.node path = w

structure Agree (n : ℕ) : Prop where
  same : ∀ p q, p.length ≤ n → q.length ≤ n →
    (α.node p = α.node q ↔ β.node p = β.node q)
  data : ∀ p, p.length ≤ n → α.data (α.node p) = β.data (β.node p)
  recv : ∀ p, p.length ≤ n → α.recv (α.node p) = β.recv (β.node p)
  extra : ∀ p, p.length ≤ n → α.extra (α.node p) = β.extra (β.node p)

variable {α β} {v v' : V} {w w' : W} {n k : ℕ}

theorem Agree.symm (a : Agree α β n) : Agree β α n :=
  ⟨fun p q h h' => (a.same p q h h').symm, fun p h => (a.data p h).symm,
    fun p h => (a.recv p h).symm, fun p h => (a.extra p h).symm⟩

theorem related_root : Related α β 0 α.root β.root := ⟨[], le_rfl, rfl, rfl⟩

variable (a : Agree α β n) (r : Related α β k v w)

theorem Related.widen (h : k ≤ n) (r : Related α β k v w) : Related α β n v w := by
  obtain ⟨p, hp, hv, hw⟩ := r
  exact ⟨p, hp.trans h, hv, hw⟩

include r in
theorem Related.next (j : B d) : Related α β (k + 1) (α.nav v j) (β.nav w j) := by
  obtain ⟨p, hp, rfl, rfl⟩ := r
  exact ⟨j::p, Nat.succ_le_succ hp, rfl, rfl⟩

include a in
theorem Agree.equal (r : Related α β n v w) (s : Related α β n v' w') :
    v = v' ↔ w = w' := by
  obtain ⟨p, hp, rfl, rfl⟩ := r
  obtain ⟨q, hq, rfl, rfl⟩ := s
  exact a.same p q hp hq

include a r

theorem Agree.records (hk : k ≤ n) :
    α.data v = β.data w ∧ α.recv v = β.recv w ∧ α.extra v = β.extra w := by
  obtain ⟨p, hp, rfl, rfl⟩ := r
  exact ⟨a.data p (hp.trans hk), a.recv p (hp.trans hk), a.extra p (hp.trans hk)⟩

omit a in
theorem Related.follow (x : (Move d ℓ).obj) :
    Related α β (k + 1) (follow α.nav v x).1 (follow β.nav w x).1 := by
  unfold Match.follow
  split_ifs
  · exact r.next _
  · exact r.widen (by omega)

omit a in
theorem Related.path (x : (Match.Path d ℓ).obj) :
    Related α β (k + 2) (readPath α.nav v x).1 (readPath β.nav w x).1 := by
  unfold readPath
  split_ifs
  · exact (r.next _).follow _
  · exact (r.follow _).widen (by omega)

theorem Agree.ends (hk : k + 1 ≤ n) (c : Bool) :
    localEnds α.nav α.data c v = localEnds β.nav β.data c w := by
  have remote : (fun i => action c (α.data (α.nav v i))) =
      (fun i => action c (β.data (β.nav w i))) := by
    funext i
    rw [(a.records (r.next i) hk).1]
  unfold localEnds
  rw [remote, (a.records r (by omega)).1]

theorem Agree.parties (hk : k + 1 ≤ n) (c : Bool) :
    localParties α.nav α.data c v = localParties β.nav β.data c w := by
  funext i
  unfold localParties
  rw [a.ends r hk c, (a.records r (by omega)).1]

theorem Agree.paths (hk : k + 1 ≤ n) (c : Bool) (i : B (h + e)) {b : ℕ} (j : Kind b) :
    Match.paths α.nav α.data c ((v, i), j) = Match.paths β.nav β.data c ((w, i), j) := by
  rcases j with ⟨j, t⟩|t
  · simp only [Match.paths, a.parties r hk c]
  · exact congrFun (a.ends r hk c) i

theorem Agree.stamp (hk : k + 1 ≤ n) (c : Bool) (i : B h) :
    α.stamp c v i = β.stamp c w i := by
  have hd := (a.records r (by omega)).1
  let x := action c (β.data w) i
  have t := r.follow x
  unfold Env.stamp stampAt
  rw [hd]
  change (if (follow α.nav v x).1 = v then none else _, i) =
    (if (follow β.nav w x).1 = w then none else _, i)
  have hr := (a.records t hk).2.1
  have he := a.equal (t.widen hk) (r.widen (by omega))
  dsimp only [x] at *
  simp only [he, hr]

theorem Agree.tip (hk : k + 2 ≤ n) (c : Bool) (i : B (h + e)) (s : Bool) :
    α.tip c v i s = β.tip c w i s := by
  have hd := (a.records r (by omega)).1
  unfold Env.tip tipAt
  rw [hd]
  cases s
  · exact Prod.ext (a.stamp r (by omega) c _) rfl
  · exact Prod.ext (a.stamp (r.next _) hk c _) rfl

theorem Agree.tips (hk : k + 2 ≤ n) (c : Bool) (i : B (h + e)) :
    α.tips c v i = β.tips c w i := by
  funext j s
  unfold Env.tips partyTips
  rw [(a.records r (by omega)).1]
  exact a.tip r hk c _ s

theorem Agree.supplies (hk : k + 2 ≤ n) (c : Bool) (i : B (h + e)) {b : ℕ} (j : Kind b) :
    α.supplies c ((v, i), j) = β.supplies c ((w, i), j) := by
  cases j
  · exact a.tips r hk c _
  · exact funext fun _ => funext fun s => a.tip r hk c _ s

end OAI.LinearAlgebra.MatrixExponent.Assembly.Window
end

/-!
# Gathering histories along bounded walks

Each announcement exchanges all groups in a single payload. Paths
are indexed independently of their endpoints, including when many
paths end at the same host.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Window
open Coloring Neighborhood

variable {m d a r : ℕ} {A : Format}

abbrev Walks (r d : ℕ) (A : Format) := Format.vec ((d + 1) * r) A

def reads (r : ℕ) (X : (Fmt.groups m d a A).obj) : (Fmt.groups m d a (Walks r d A)).obj :=
  fun i => ((X i).1, fun j k => (X (walks r (fun x => (X x).1) i k)).2 j)

private def previous (k : B ((d + 1) * (r + 1))) : B ((d + 1) * r) :=
  (path_surjective d r (path d (r + 1) k).2).choose

private def advance (d r : ℕ) (A : Format) (x : (Walks r d A).obj × (B d → (Walks r d A).obj)) :
    (Walks (r + 1) d A).obj :=
  fun k => ((path d (r + 1) k).1.elim x.1 x.2) (previous k)

private theorem continuation (X : (Fmt.groups m d a A).obj) :
    announce (A := Walks r d A) (H := Walks r d A) (O := Walks (r + 1) d A)
      id (advance d r A) (reads r X) = reads (r + 1) X := by
  funext i
  refine Prod.ext (show _ = _ from rfl) ?_
  funext j k
  have hk : path d r (previous k) = (path d (r + 1) k).2 :=
    (path_surjective d r (path d (r + 1) k).2).choose_spec
  simp only [announce, advance, id_eq, reads, walks, Neighborhood.run]
  cases (path d (r + 1) k).1 <;> simp only [Option.elim_none, Option.elim_some, hk]

variable {F : Type} [Field F] {u v n : ℕ} {L : Set (Table F)}

private theorem advance_net :
    let Z := Walks r d A
    let W := Walks (r + 1) d A
    Circuit F (.pair Z (.vec d Z)) W (advance d r A)
      ((Format.pair Z (.vec d Z)).width + 2 * W.width) := by
  intro Z W
  let pin (q : W.pins) : (Format.pair Z (.vec d Z)).pins :=
    (path d (r + 1) q.1).1.elim (.inl (previous q.1, q.2)) (fun z => .inr (z, previous q.1, q.2))
  apply Circuit.project pin
  rintro x ⟨i, j⟩
  change A.code (advance d r A x i) j = _
  simp only [advance, pin]
  cases (path d (r + 1) i).1 <;> rfl

def readCost (m d v n : ℕ) := gatherCost m d v n + 1000 * (2 ^ m * (2 ^ d * (m + v) + v))

private theorem cost_bound (Z W : Format) (hz : 2 ^ a * Z.width ≤ v) (hw : 2 ^ a * W.width ≤ v) :
    announceCost m d a v n Z Z (4 * Z.width)
      (4 * ((Format.pair Z (.vec d Z)).width + 2 * W.width)) ≤ readCost m d v n := by
  have h₁ := Nat.mul_le_mul_left (2 ^ m) hz
  have h₂ := Nat.mul_le_mul_left (2 ^ m * 2 ^ d) hz
  have h₃ := Nat.mul_le_mul_left (2 ^ m) hw
  simp only [announceCost, readCost, Fmt.groups, Fmt.bank, Format.width_vec, Format.width_pair, Format.width_addr]
  ring_nf at h₁ h₂ h₃ ⊢
  omega

theorem reads_net {I : Type*} (hu : 3 ≤ u) (ht : Access F u L (m + d) v n)
    (X : I → (Fmt.groups m d a A).obj) (hx : ∀ i, Fmt.Reciprocal (.vec a A) (X i))
    (hr : 2 ^ a * (Walks r d A).width ≤ v) :
    Computes F u L (Fmt.groups m d a A) (Fmt.groups m d a (Walks r d A))
      X (fun i => reads r (X i)) (fun _ => 1) ((r + 1) * readCost m d v n) := by
  induction r with
  | zero =>
    let E := Fmt.groups m d a A
    let O := Fmt.groups m d a (Walks 0 d A)
    have c : Circuit F E O (reads 0) (E.width + 2 * O.width) := by
      let pin : O.pins → E.pins
        | (i, .inl j) => (i, .inl j)
        | (i, .inr (j, _, k)) => (i, .inr (j, k))
      apply Circuit.project pin
      rintro x ⟨i, j|⟨j, k, l⟩⟩ <;> rfl
    refine (Computes.of_map (Map.circuit hu c) (fun _ => rfl)).mono ?_
    simp only [E, O, Fmt.groups, Fmt.bank, Walks, Format.width_vec, Format.width_pair, Format.width_addr,
      mul_zero, pow_zero, one_mul, readCost, zero_add] at hr ⊢
    have hh := Nat.mul_le_mul_left (2 ^ m) hr
    ring_nf at hh ⊢
    omega
  | succ r ih =>
    let Z := Walks r d A
    let W := Walks (r + 1) d A
    have hz : 2 ^ a * Z.width ≤ v := le_trans (Nat.mul_le_mul_left _ (by
      unfold Z Walks
      simp only [Format.width_vec]
      gcongr <;> omega)) hr
    have h := computes_announce (L := L) hu ht (show (Format.vec a Z).width ≤ v by simpa using hz)
      (fun i => reads r (X i)) hx (Map.circuit hu (Circuit.id F Z))
      (Map.circuit hu (advance_net (r := r) (d := d) (A := A)))
    have hk := (ih hz).comp (h.mono (cost_bound Z W hz hr))
    rw [show (fun i => announce id (advance d r A) (reads r (X i))) = (fun i => reads (r + 1) (X i)) from funext (fun i => continuation (X i))] at hk
    simpa only [one_mul, Nat.succ_mul] using hk

end OAI.LinearAlgebra.MatrixExponent.Assembly.Window
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Assembly.Group.ChildPaths -/

/-! # Local adjacency from slot equality masks and edge flags -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Group
open Coloring

abbrev Checks (q d : ℕ) := Format.pair (.vec q (.vec d (.vec q .bit))) (.vec q (Flags d))
abbrev Adjacency (q : ℕ) := Format.vec q (Flags q)

variable {q d t : ℕ}

def adjacency (x : (Checks q d).obj) (i k : B q) : Bool × Bool :=
  (decide (∃ j, x.1 i j k = true ∧ (x.2 i j).1 = true),
   decide (∃ j, x.1 i j k = true ∧ (x.2 i j).2 = true))

variable (F : Type) [Field F]

private theorem any_flags (hd : 2 ^ d ≤ t) :
    Cheap F 0 t (Flags d) .bit
      (fun a => decide (∃ j, (a j).1 = true ∧ (a j).2 = true)) 3 := by
  let f (z : Bool × Bool) := z.1 && z.2
  have both := Circuit.map (A := .pair .bit .bit) (D := .bit) (fun _ : B d => f)
    (fun _ => Coloring.small (F := F) (A := .pair .bit .bit) (by simp) f)
  have one : Circuit F (.vec d .bit) .bit (fun x => decide (∃ j, x j = true)) (5 * 2 ^ d + 1) := by
    have net := (Install.BNet.any F (B d)).pull (fun i => (i, ()))
    unfold Circuit
    convert net using 1 <;> try rfl
    · funext a i
      change decide (∃ j, a (j, ()) = true) = _
      simp [Function.comp_apply]
    · simp
      omega
  have net : Circuit F (Flags d) .bit
      (fun a => decide (∃ j, (a j).1 = true ∧ (a j).2 = true))
      (2 ^ d * 200 + (5 * 2 ^ d + 1)) := by
    convert both.comp one using 1
    funext x
    simp [f]
  refine ⟨_, net, ?_⟩
  simp only [Flags, Format.width_vec, Format.width_pair]
  rw [Format.width_bit]
  ring_nf
  omega

theorem cheap_adjacency (hq : 2 ^ q ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F 0 t (Checks q d) (Adjacency q) adjacency 16 := by
  have ha : (Checks q d).width ≤ 2 ^ 0 * (100 + t) ^ 3 := by
    simp only [Checks, Flags, Format.width_pair, Format.width_vec]
    rw [Format.width_bit]
    calc
      _ ≤ t * (t * (t * 1)) + t * (t * (1 + 1)) := by gcongr
      _ ≤ _ := by ring_nf; omega
  have hb : (Flags d).width ≤ 2 ^ 0 * (100 + t) ^ 3 := by
    simp only [Flags, Format.width_pair, Format.width_vec]
    rw [Format.width_bit]
    ring_nf
    omega
  have edge (i k : B q) : Cheap F 0 t (Checks q d) (.pair .bit .bit) (fun x => adjacency x i k) 6 := by
    have l : Cheap F 0 t (Checks q d) (Flags d) (fun x j => (x.1 i j k, (x.2 i j).1)) 4 :=
      Cheap.project F ha hb (fun p => p.2.elim (fun z => .inl (i, p.1, k, z))
        (fun z => .inr (i, p.1, .inl z))) (by rintro x ⟨j, z|z⟩ <;> rfl)
    have r : Cheap F 0 t (Checks q d) (Flags d) (fun x j => (x.1 i j k, (x.2 i j).2)) 4 :=
      Cheap.project F ha hb (fun p => p.2.elim (fun z => .inl (i, p.1, k, z))
        (fun z => .inr (i, p.1, .inr z))) (by rintro x ⟨j, z|z⟩ <;> rfl)
    exact (l.comp (any_flags F hd)).pair (r.comp (any_flags F hd))
  exact (Cheap.share _ (fun i => Cheap.share _ (edge i) hq) hq).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Group
end

/-! # Graph and core flags for child hosts -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Child

open Coloring Install Packing
open scoped Classical

variable {m d a h b q t : ℕ} {V : Type}

/-- Select a graph mask and suppress every slot of an idle parent. -/
def fromGroup (X : (Group.Input m d a h b).obj) (core : Bool) : (Input m d).obj :=
  fun i j => ((X i).2.1 && (if core then ((X i).2.2.1 j).2 else ((X i).2.2.1 j).1), (X i).1 j)

theorem presents {X : (Group.Input m d a h b).obj} {g : V ↪ B m}
    {E C : V → Finset V} {l : V × Cell a → Cell h → ℝ} {f : B b → ℝ}
    (H : Group.Presents X g E C l f) (core : Bool) :
    Presents (if core then C else E) g (fromGroup X core) := by
  constructor
  · intro v u
    have live := (H.live (g v)).mpr ⟨v, rfl⟩
    have mask (y : V) : y ∈ (if core then C else E) v ↔
        ∃ j, (X (g v)).1 j = g y ∧ (fromGroup X core (g v) j).1 = true := by
      cases core
      · simpa [fromGroup, live] using H.edge v y
      · simpa [fromGroup, live] using H.core v y
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨y, hy⟩ := H.closed v j
      exact ⟨y, (mask y).mpr ⟨j, hy.symm, congrArg Prod.fst hj⟩, hy.trans (congrArg Prod.snd hj)⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨j, he, hj⟩ := (mask y).mp hy
      exact ⟨j, Prod.ext hj he⟩
  · intro v hv j
    have he : (X v).2.1 = false := Bool.eq_false_iff.mpr (fun h => hv ((H.live v).mp h))
    simp [fromGroup, he]

private theorem mask_depends (core : Bool) :
    Depends ((Input m d).code ∘ (fun x => fromGroup x core) ∘ (Group.Input m d a h b).code.symm) 2 := by
  let T := Group.Input m d a h b
  rintro ⟨i, j, k | k⟩
  · let live : T.pins := (i, .inr (.inl ()))
    let bit : T.pins := (i, .inr (.inr (.inl (j, if core then .inr () else .inl ()))))
    refine ⟨{live, bit}, Finset.card_le_two, fun x y he => ?_⟩
    have hl := he live (by simp)
    have hb := he bit (by simp)
    cases core <;> exact congrArg₂ (· && ·) hl hb
  · let pin : T.pins := (i, .inl (j, k))
    refine ⟨{pin}, by simp, fun x y he => ?_⟩
    exact (congrFun (T.code.apply_symm_apply x) pin).trans
      ((he pin (by simp)).trans (congrFun (T.code.apply_symm_apply y) pin).symm)

variable (F : Type) [Field F]

theorem fromGroup_circuit (core : Bool) :
    Circuit F (Group.Input m d a h b) (Input m d) (fun X => fromGroup X core)
      ((Group.Input m d a h b).width + 68 * (Input m d).width) :=
  (mask_depends core).bnet F

theorem cheap_fromGroup (core : Bool) (hm : m ≤ t) (hd : 2 ^ d ≤ t)
    (ha : 2 ^ a ≤ t) (hh : 2 ^ h ≤ t) (hb : b ≤ t) :
    Cheap F m t (Group.Input m d a h b) (Input m d) (fun X => fromGroup X core) 5 := by
  refine ⟨_, fromGroup_circuit F core, ?_⟩
  let A := Group.Input m d a h b
  let E := Input m d
  change A.width + E.width + (A.width + 68 * E.width) ≤ _
  have hi : A.width ≤ 2 ^ m * (100 + t) ^ 4 := by
    simp only [A, Group.Input, Fmt.bank, Group.Parcel, Group.Flags,
      Format.width_vec, Format.width_pair, Format.width_addr]
    rw [Format.width_bit]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ t * t + (1 + (t * (1 + 1) + t * (t * t))) := by gcongr
      _ ≤ _ := by ring_nf; omega
  have ho : E.width ≤ 2 ^ m * (100 + t) ^ 4 := by
    simp only [E, Input, Format.width_vec, Format.width_pair, Format.width_addr]
    rw [Format.width_bit]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ t * (1 + t) := by gcongr
      _ ≤ _ := by ring_nf; omega
  calc
    _ ≤ 100 * (2 ^ m * (100 + t) ^ 4) := by omega
    _ ≤ _ := by
      rw [mul_comm 100, pow_succ (100 + t) 4, ← mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right 100 t)

/-- The short core list and the full list need not use the same slot indices. -/
def coreFlags (g : B m → B d → B m) (c : B m → B q → B m) (x : B m) (i : B d) :=
  decide (∃ k, c x k = g x i)

private theorem any_net (hq : 2 ^ q ≤ t) :
    Cheap F 0 t (.vec q .bit) .bit (fun x => decide (∃ i, x i = true)) 2 := by
  have net := (BNet.any F (B q)).rename (Equiv.prodUnique (B q) Unit).symm (.refl _)
  refine ⟨2 * Fintype.card (B q) + 1, ?_, ?_⟩
  · unfold Circuit
    convert net using 1
    funext x u
    change decide (∃ i, x (i, ()) = true) = _
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, decide_eq_true_eq]
    rfl
  · rw [Format.width_vec, Format.width_bit, Fintype.card_fin]
    ring_nf
    omega

theorem cheap_coreFlags (hm : m ≤ t) (hd : 2 ^ d ≤ t) (hq : 2 ^ q ≤ t) :
    Cheap F m t (.pair (Neighborhood.Rows m d) (Neighborhood.Rows m q))
      (.vec m (.vec d .bit)) (fun x => coreFlags x.1 x.2) 16 := by
  let A := Format.pair (.vec d (.addr m)) (.vec q (.addr m))
  have ha : A.width ≤ 2 ^ 0 * (100 + t) ^ 3 := by
    rw [Format.width_pair, Format.width_vec, Format.width_vec, Format.width_addr]
    calc
      _ ≤ t * t + t * t := by gcongr
      _ ≤ _ := by ring_nf; omega
  have hb : (Format.pair (.addr m) (.addr m)).width ≤ 2 ^ 0 * (100 + t) ^ 3 := by
    rw [Format.width_pair, Format.width_addr]
    ring_nf
    omega
  have cmp (i : B d) (j : B q) :
      Cheap F 0 t A .bit (fun x => decide (x.2 j = x.1 i)) 5 := by
    have h : Cheap F 0 t A (.pair (.addr m) (.addr m)) (fun x => (x.2 j, x.1 i)) 4 :=
      Cheap.project F ha hb (Sum.elim (fun k => .inr (j, k)) (fun k => .inl (i, k)))
        (by rintro x (k | k) <;> rfl)
    exact h.comp (cheap_eq F hm)
  have one (i : B d) : Cheap F 0 t A .bit (fun x => decide (∃ j, x.2 j = x.1 i)) 8 := by
    have h := (Cheap.share _ (cmp i) hq).comp (any_net F hq)
    convert h using 1 <;> try rfl
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, decide_eq_true_eq]
  have pairWidth : (Format.pair (Neighborhood.Rows m d) (Neighborhood.Rows m q)).width ≤
      2 ^ m * (100 + t) ^ 3 := by
    rw [Format.width_pair, Format.width_vec m, Format.width_vec m, ← mul_add, ← Format.width_pair]
    exact Nat.mul_le_mul_left _ (by simpa only [pow_zero, one_mul] using ha)
  have net := (Cheap.id F pairWidth).zip.comp
    (Cheap.map (h := m) _ (fun _ => Cheap.share _ one hd))
  exact net.mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Child
end

/-!
# Resolving short child contacts from an old window

Both endpoints are specified relative to a common old host by a
window index and an interval code. Only the mask preparation reads
long host names. The same mask works for every block of that host.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Child

open Coloring hiding Rows
open Install Neighborhood
open scoped Classical
variable {m e q k t : ℕ}

def extend (e : ℕ) (u : (Rows m q).obj) : (Rows (m + e) (q + e)).obj :=
  fun x i => (Match.rowIndex m e).symm
    (u (Match.rowIndex m e x).1 (Match.rowIndex q e i).1, (Match.rowIndex q e i).2)

def mask (u : (Rows m q).obj) (g : (Rows (m + e) k).obj) : (Mask m (q + e) k).obj :=
  fun x => maskRows (extend e u) g ((Match.rowIndex m e).symm (x, 0))

theorem index_eq (u : (Rows m q).obj) (g : (Rows (m + e) k).obj) (x : B m) (i j : B q) (v w : B e) :
    index g ((Match.rowIndex m e).symm (u x i, v)) ((Match.rowIndex m e).symm (u x j, w)) =
      select (fun s => mask u g x ((Match.rowIndex q e).symm (i, v)) s ((Match.rowIndex q e).symm (j, w))) := by
  simp only [index, mask, maskRows, extend, Equiv.apply_symm_apply]

private theorem extend_depends :
    Depends ((Rows (m + e) (q + e)).code ∘ extend e ∘ (Rows m q).code.symm) 1 := by
  rintro ⟨x, i, b⟩
  obtain ⟨z, hz⟩ := Match.append_pin m e b
  let p := (Match.rowIndex m e x).1
  let j := Match.rowIndex q e i
  have key (a : (Rows m q).pins → Bool) :
      ((Rows (m + e) (q + e)).code ∘ extend e ∘ (Rows m q).code.symm) a (x, i, b) =
        Sum.elim (fun l => a (p, j.1, l)) ((Format.addr e).code j.2) z := by
    refine (hz _ _).trans ?_
    cases z with
    | inl l => exact congrFun ((Rows m q).code.apply_symm_apply a) (p, j.1, l)
    | inr _ => rfl
  cases z with
  | inl l =>
    refine ⟨{(p, j.1, l)}, by simp, fun a b h => ?_⟩
    rw [key, key]
    exact h _ (by simp)
  | inr l => exact ⟨∅, by simp, fun a b _ => (key a).trans (key b).symm⟩

private theorem mask_width (hq : 2 ^ q ≤ t) (hk : 2 ^ k ≤ t) :
    (Mask m q k).width ≤ 2 ^ m * (100 + t) ^ 3 := by
  simp only [Mask, Format.width_vec]
  rw [Format.width_bit, mul_one]
  rw [pow_succ, pow_two, mul_assoc]
  gcongr <;> omega

/-- Cost is independent of the number of blocks per child site. -/
theorem cheap_mask (F : Type) [Field F] (hm : m + e ≤ t) (hq : 2 ^ (q + e) ≤ t) (hk : 2 ^ k ≤ t) :
    Cheap F (m + e) t (.pair (Rows m q) (Rows (m + e) k)) (Mask m (q + e) k)
      (fun x => mask x.1 x.2) 40 := by
  let M := m + e
  let Q := q + e
  have hQ : 2 ^ Q ≤ t := hq
  have hp : 2 ^ m ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hq' : 2 ^ q ≤ t := (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)).trans hq
  have h₁ : (Rows m q).width ≤ 2 ^ M * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_vec, Format.width_addr, pow_two]
    gcongr <;> omega
  have h₂ : (Rows M Q).width ≤ 2 ^ M * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_vec, Format.width_addr, pow_two]
    gcongr <;> omega
  have h₃ : (Rows M k).width ≤ 2 ^ M * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_vec, Format.width_addr, pow_two]
    gcongr <;> omega
  have ha : Cheap F M t (Rows m q) (Rows M Q) (extend e) 3 := by
    refine ⟨_, extend_depends.bnet F, ?_⟩
    change (Rows m q).width + (Rows M Q).width +
      ((Rows m q).width + 34 * (Rows M Q).width) ≤ _
    have hb : 100 * (2 ^ M * (100 + t) ^ 2) ≤ 2 ^ M * (100 + t) ^ 3 := by
      rw [pow_succ' (100 + t) 2, mul_left_comm 100]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    omega
  let A := Mask M Q k
  let D := Mask m Q k
  have hd : D.width ≤ 2 ^ M * (100 + t) ^ 3 := (mask_width hq hk).trans (Nat.mul_le_mul_right _ hp)
  have pr : Cheap F M t A D (fun a x => a ((Match.rowIndex m e).symm (x, 0))) 4 :=
    Cheap.project F (mask_width hq hk) hd (fun j => ((Match.rowIndex m e).symm (j.1, 0), j.2))
      (fun _ _ => rfl)
  have mid := cheap_maskRows F hm hq hk
  have hi : (Format.pair (Rows m q) (Rows M k)).width ≤ 2 ^ M * (100 + t) ^ 3 := by
    rw [Format.width_pair, pow_succ (100 + t) 2, ← mul_assoc]
    have hle := Nat.mul_le_mul_left (2 ^ M * (100 + t) ^ 2) (show 2 ≤ 100 + t by omega)
    omega
  let base := Cheap.id F hi
  exact ((((base.fst.comp ha).pair base.snd).comp mid).comp pr).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Child
end

/-! # Comparing child IDs along two short paths -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Child
open Coloring hiding Rows
open Neighborhood Window

variable {d r : ℕ}

private theorem walkOfList (p : List (B d)) (hp : p.length ≤ r) :
    ∃ u : Walk d r, ∀ m (g : (Rows m d).obj) x, Neighborhood.run g r u x = visit g x p := by
  induction r generalizing p with
  | zero =>
    have : p = [] := List.length_eq_zero_iff.mp (by omega)
    subst p
    exact ⟨(), fun _ _ _ => rfl⟩
  | succ r ih =>
    induction p using List.reverseRecOn with
    | nil =>
      obtain ⟨u, hu⟩ := ih [] (by simp)
      exact ⟨(none, u), fun m g x => hu m g x⟩
    | append_singleton p i _ =>
      obtain ⟨u, hu⟩ := ih p (by simpa using hp)
      refine ⟨(some i, u), fun m g x => ?_⟩
      simpa [Neighborhood.run, visit] using hu m g (g x i)

/-- The slot for each path is independent of the navigation table. -/
theorem visit_slot (p : List (B d)) (hp : p.length ≤ r) :
    ∃ j : B ((d + 1) * r), ∀ m (g : (Rows m d).obj) x, walks r g x j = visit g x p := by
  obtain ⟨u, hu⟩ := walkOfList p hp
  obtain ⟨j, hj⟩ := path_surjective d r u
  exact ⟨j, fun m g x => by rw [walks, hj, hu]⟩

variable {m m' e k : ℕ} {g : (Rows m d).obj} {g' : (Rows m' d).obj}
  {a : (Rows (m + e) k).obj} {a' : (Rows (m' + e) k).obj} {x : B m} {x' : B m'}
  (he : mask (walks r g) a x = mask (walks r g') a' x')
  {p q : List (B d)} (hp : p.length ≤ r) (hq : q.length ≤ r)
include he hp hq

theorem index_agree (v w : B e) :
    index a ((Match.rowIndex m e).symm (visit g x p, v)) ((Match.rowIndex m e).symm (visit g x q, w)) =
      index a' ((Match.rowIndex m' e).symm (visit g' x' p, v)) ((Match.rowIndex m' e).symm (visit g' x' q, w)) := by
  obtain ⟨i, hi⟩ := visit_slot p hp
  obtain ⟨j, hj⟩ := visit_slot q hq
  rw [← hi, ← hj, ← hi, ← hj, index_eq, index_eq, he]

/-- Slot zero names the host itself, so the mask also remembers
equality of parent names along arbitrary short walks. -/
theorem visit_agree (ha : ∀ i, a i 0 = i) (ha' : ∀ i, a' i 0 = i) :
    visit g x p = visit g x q ↔ visit g' x' p = visit g' x' q := by
  obtain ⟨i, hi⟩ := visit_slot p hp
  obtain ⟨j, hj⟩ := visit_slot q hq
  let u := (Match.rowIndex ((d + 1) * r) e).symm (i, 0)
  let v := (Match.rowIndex ((d + 1) * r) e).symm (j, 0)
  have hv := congrFun (congrFun (congrFun he u) 0) v
  simpa only [mask, maskRows, ha, ha', extend, u, v, Equiv.apply_symm_apply, Equiv.apply_eq_iff_eq,
    Prod.mk.injEq, and_true, decide_eq_decide, hi, hj] using hv

end OAI.LinearAlgebra.MatrixExponent.Assembly.Child
end

/-!
# Delivering patches

The expensive long-address masks are shared across groups. The load
records for all groups are sent together in a single tagged exchange.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Group
open Coloring

variable {F : Type} [Field F] {m d a h b : ℕ}
local notation "Q" => ((d + 1) * h)
local notation "X₀" => Input m d a h b
local notation "Y₀" => Patches m d a h b
local notation "P₀" => Parcel d a h b
local notation "Mask" => Neighborhood.Mask m Q d
local notation "Bank" => Fmt.bank m Q P₀
local notation "Views" => Format.vec m (Format.vec Q P₀)
local notation "Overhead" => (2 ^ m * (100 + (m + 2 ^ Q)) ^ 220)

private def preview (x : (X₀).obj) := Neighborhood.mask h (fun i => (x i).1)
private def rebank (x : (X₀).obj) : (Bank).obj := fun i => (hosts x i, (x i).2)

private theorem prepare (hh : 0 < h) :
    (Mask).width ≤ Overhead ∧ Circuit F X₀ (.pair Mask Bank)
      (fun x => (preview x, rebank x)) (40 * ((X₀).width + Overhead)) := by
  let U := Neighborhood.Rows m d
  let V := Neighborhood.Rows m Q
  let L := Format.vec m P₀
  have l : Circuit F X₀ U (fun x i => (x i).1) ((X₀).width + 2 * U.width) :=
    Circuit.project (fun z => (z.1, .inl z.2)) (fun _ _ => rfl)
  have r : Circuit F X₀ L (fun x i => (x i).2) ((X₀).width + 2 * L.width) :=
    Circuit.project (fun z => (z.1, .inr z.2)) (fun _ _ => rfl)
  have zip : Circuit F (.pair V L) Bank (fun x i => (x.1 i, x.2 i))
      ((V.pair L).width + 2 * (Bank).width) :=
    Circuit.project (Equiv.prodSumDistrib _ _ _) (by rintro x ⟨i, j|j⟩ <;> rfl)
  obtain ⟨s, hs, h₁⟩ := (Neighborhood.cheap F m d h hh).mono (d := 220) (by decide)
  obtain ⟨t, ht, h₂⟩ := Neighborhood.cheap_mask F m d h hh
  change U.width + V.width + s ≤ Overhead at h₁
  change U.width + (Mask).width + t ≤ Overhead at h₂
  have hX : (X₀).width = U.width + L.width := by
    simp only [Input, Fmt.bank, U, L, Neighborhood.Rows, Format.width_vec, Format.width_pair, mul_add]
  have hB : (Bank).width = V.width + L.width := by
    simp only [Fmt.bank, V, L, Neighborhood.Rows, Format.width_vec, Format.width_pair, mul_add]
  refine ⟨by omega, ((l.comp ht).pair (((l.comp hs).pair r).comp zip)).mono ?_⟩
  rw [Format.width_pair]
  omega

private abbrev Source (m d a h b : ℕ) :=
  Format.pair (Neighborhood.Mask m ((d + 1) * h) d) (.vec m (.vec ((d + 1) * h) (Parcel d a h b)))

local notation "Z₀" => Source m d a h b

private def inspect (x : (Z₀).obj) (i : B m) : (Checks Q d).obj :=
  (x.1 i, fun j => (x.2 i j).2.1)

private def arrange (x : (Format.pair (.vec m (Adjacency Q)) Views).obj) : (Y₀).obj := fun t =>
  let i := Match.rowIndex m a t
  ((x.2 i.1 0).1, x.1 i.1, fun j => (x.2 i.1 j).2.2 i.2)

private def finish (x : (Z₀).obj) : (Y₀).obj := arrange (fun i => adjacency (inspect x i), x.2)

private theorem finish_eq (x : (X₀).obj) :
    finish (preview x, Fmt.gather P₀ (rebank x)) = patches x := by
  funext t
  apply Prod.ext
  · change (x (hosts x (Match.rowIndex m a t).1 0)).2.1 = _
    rw [hosts, Neighborhood.origin]
    rfl
  apply Prod.ext
  · funext i k
    apply Prod.ext <;> apply Bool.eq_iff_iff.mpr <;>
      simp only [finish, arrange, inspect, adjacency, preview, Neighborhood.mask, Neighborhood.maskRows,
        Fmt.gather, rebank, patches, hosts, links, decide_eq_true_eq] <;>
      exact ⟨decide_eq_true, of_decide_eq_true⟩
  · rfl

private theorem post (hh : 0 < h) (hm : (Mask).width ≤ Overhead) :
    Circuit F Z₀ Y₀ finish (40 * ((Views).width + (Y₀).width + Overhead)) := by
  let C := Format.vec m (Checks Q d)
  let D := Format.vec m (Adjacency Q)
  have first : Circuit F Z₀ C inspect ((Z₀).width + 2 * C.width) :=
    Circuit.project (fun z => z.2.elim (fun p => .inl (z.1, p))
      (fun p => .inr (z.1, p.1, .inr (.inl p.2)))) (by rintro x ⟨i, j|j⟩ <;> rfl)
  have b' : Circuit F Z₀ Views Prod.snd ((Z₀).width + 2 * (Views).width) :=
    Circuit.project Sum.inr fun _ _ => rfl
  have c : Circuit F (.pair D Views) Y₀ arrange ((D.pair Views).width + 2 * (Y₀).width) := by
    let pin (p : (Y₀).pins) : (D.pair Views).pins :=
      let i := Match.rowIndex m a p.1
      p.2.elim (fun z => .inr (i.1, 0, .inl z))
        (Sum.elim (fun z => .inl (i.1, z))
          (fun z => .inr (i.1, z.1, .inr (.inr (i.2, z.2)))))
    exact Circuit.project pin (by rintro x ⟨i, j|(j|j)⟩ <;> rfl)
  have hq : 2 ^ Q ≤ m + 2 ^ Q := Nat.le_add_left _ _
  have hd : 2 ^ d ≤ m + 2 ^ Q := (Nat.pow_le_pow_right (by decide)
    ((Nat.le_succ d).trans (Nat.le_mul_of_pos_right _ hh))).trans hq
  obtain ⟨t, ht, he⟩ := (Cheap.map _ (fun _ : B m => cheap_adjacency F hq hd)).mono
    (d := 220) (by decide)
  change C.width + D.width + t ≤ Overhead at he
  refine (((first.comp ht).pair b').comp c).mono ?_
  rw [Format.width_pair D Views, show (Z₀).width = (Mask).width + (Views).width from Format.width_pair _ _]
  omega

def patchCost (m d a h b v n : ℕ) :=
  1000 * ((Input m d a h b).width + (Patches m d a h b).width +
    (Format.vec m (.vec ((d + 1) * h) (Parcel d a h b))).width + 2 ^ m * (100 + (m + 2 ^ ((d + 1) * h))) ^ 220) +
      gatherCost m ((d + 1) * h) v n

theorem compute_patches {u v n : ℕ} {L : Set (Table F)} {I : Type*} (hu : 3 ≤ u)
    (hh : 0 < h) (ht : Access F u L (m + Q) v n) (hv : (P₀).width ≤ v)
    (X : I → (X₀).obj) (hx : ∀ i, Fmt.Reciprocal P₀ (X i)) :
    Computes F u L X₀ Y₀ X (fun i => patches (X i)) (fun _ => 1) (patchCost m d a h b v n) := by
  obtain ⟨hm, hp⟩ := prepare (F := F) (m := m) (d := d) (a := a) (b := b) hh
  have h₁ := Computes.of_map (L := L) (x := X) (Map.circuit hu hp) (fun _ => rfl)
  have hg := gather_neighbors (L := L) P₀ hu ht hv (fun i => rebank (X i))
    (fun i => Neighborhood.reciprocal (hx i) h (fun j => (X i j).2))
  have hi := Computes.of_map (L := L) (x := fun i => preview (X i))
    (Map.circuit hu (Circuit.id F Mask)) (fun _ => rfl)
  have h₂ := h₁.comp (hi.par hg)
  have k := h₂.comp (Computes.of_map (Map.circuit hu (post hh hm)) (fun i => finish_eq (X i)))
  simp only [one_mul] at k
  refine k.mono ?_
  unfold patchCost
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Group
end

/-! # Grouping from the shared contact array and short loads -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Group

open Coloring Packing
variable {m d a h b : ℕ}

def labels (Δ D : ℕ) (f : B b → ℝ) (x : (Input m d a h b).obj) :=
  decideAll Δ D f (patches x)

theorem labels_net {F : Type} [Field F] {I : Type*} {Δ D v n u : ℕ}
    {L : Set (Table F)} {f : B b → ℝ} (hu : 3 ≤ u) (hh : 0 < h)
    (ht : Access F u L (m + (d + 1) * h) v n) (hv : (Parcel d a h b).width ≤ v)
    (X : I → (Input m d a h b).obj) (hx : ∀ i, Fmt.Reciprocal (Parcel d a h b) (X i))
    (hb : arity ((d + 1) * h) h b ≤ u) (hL : (keys F ((d + 1) * h) h b Δ D f : Set _) ⊆ L) :
    Computes F u L (Input m d a h b) (.vec (m + a) (Labels h)) X
      (fun i => labels Δ D f (X i)) (fun _ => 1)
      (patchCost m d a h b v n + cost (m + a) ((d + 1) * h) h b) := by
  have H := (compute_patches (L := L) hu hh ht hv X hx).comp
    (Computes.of_map (compute F (m + a) hu hb hL) (fun _ => rfl))
  simpa only [one_mul, labels] using H

theorem Presents.grouping {V : Type} [Fintype V] {E C : V → Finset V} {Δ D k : ℕ}
    {x : (Input m d a h b).obj} {host : V ↪ B m}
    {l : V × Cell a → Cell h → ℝ} {B' : ℝ} {f : B b → ℝ}
    (H : Presents x host E C (relative k B' l) f)
    (hΔ : 0 < Δ) (hD : 0 < D) (hk : 1 ≤ k) (hkh : k ≤ h) (hB : 0 < B')
    (eSym : ∀ v u, u ∈ E v → v ∈ E u) (cSym : ∀ v u, u ∈ C v → v ∈ C u)
    (sub : ∀ v, C v ⊆ E v) (eDeg : ∀ v, (E v).card ≤ D) (cDeg : ∀ v, (C v).card ≤ Δ)
    (hl : ∀ v i, 0 ≤ l v i ∧ l v i ≤ B') :
    ∃ g : Grouping (inGroup a E) (inGroup a C) Δ D k B' l, ∀ v i,
      labels Δ D f x (embed host a v) (cellIndex h i) = intervalCode h (g.here v i).2 := by
  have sym (N : V → Finset V) (hs : ∀ v u, u ∈ N v → v ∈ N u)
      (v u : V × Cell a) (hu : u ∈ inGroup a N v) : v ∈ inGroup a N u := by
    simp only [mem_inGroup] at hu ⊢
    exact ⟨hs _ _ hu.1, hu.2.symm⟩
  apply (H.represents hΔ hD).grouping hΔ hD hk hkh hB (sym E eSym) (sym C cSym) _ _ _ hl
  · intro v u hu
    simp only [mem_inGroup] at hu ⊢
    exact ⟨sub _ hu.1, hu.2⟩
  · intro v
    simpa [inGroup] using eDeg v.1
  · intro v
    simpa [inGroup] using cDeg v.1

end OAI.LinearAlgebra.MatrixExponent.Assembly.Group
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Assembly.History.State -/

/-! # Recognizing exterior spans by their local pattern -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] {x y : Wire} {L : Fringe x y T}
  {h u : ℕ} {S : Scheme F} {r : S.format.obj}
  {G : HostNet F L h u} (p : S.Posting r G) (a : ℕ) (ha : a ≤ h)

local notation "H" => G.regroup a ha

def patternAt (v : G.V × Cell a) (b : B (h - a)) : Pattern F S.d S.k S.e :=
  S.decode ((r (p.host v.1)).2 (p.block ((splitCell a ha).symm (v.2, (cellIndex _).symm b))))

private def addressAt (v : G.V × Cell a) (b : B (h - a)) : S.Vtx :=
  (p.host v.1, p.block ((splitCell a ha).symm (v.2, (cellIndex _).symm b)), 0)

private theorem addressAt_eq (v : G.V × Cell a) (b : B (h - a)) (w : G.diagram.V) :
    p.vertex w = p.addressAt a ha v b ↔ (H).units.place w = (v, (cellIndex _).symm b) := by
  rw [p.vertex_eq]
  change _ ↔ splitAddr G.V a ha (G.units.place w) = (v, (cellIndex _).symm b)
  rw [← Equiv.eq_symm_apply]
  simp only [addressAt, Prod.mk.injEq, p.host.injective.eq_iff, p.block.injective.eq_iff, and_true]
  rw [Prod.ext_iff]
  rfl

theorem occupied_iff (v : G.V × Cell a) (b : B (h - a)) :
    (∃ j, 0 < (p.patternAt a ha v b).width 0 j) ↔
      ∃ w : G.diagram.V, 0 < G.diagram.arity w ∧ (H).units.place w = (v, (cellIndex _).symm b) := by
  let q := p.addressAt a ha v b
  have size w : 0 < G.diagram.arity w ↔ Nonempty (S.LocalPin r (p.vertex w)) := by
    rw [← Fintype.card_pos_iff, ← Fintype.card_congr (p.pin w)]
    simp only [Diagram.Port, Fintype.card_sum, card_slots, Diagram.arity]
  change (∃ j, 0 < S.width r (q, j)) ↔ _
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨w, hw⟩ := p.cover ⟨(q, j), ⟨0, hj⟩⟩
    change p.vertex w = q at hw
    refine ⟨w, (size w).mpr ?_, (p.addressAt_eq _ _ _ _ _).mp hw⟩
    rw [hw]
    exact ⟨⟨j, ⟨0, hj⟩⟩⟩
  · rintro ⟨w, hw, ht⟩
    have h := (size w).mp hw
    rw [(p.addressAt_eq _ _ _ _ _).mpr ht] at h
    obtain ⟨⟨j, i⟩⟩ := h
    exact ⟨j, i.pos⟩

theorem border_iff (v : G.V × Cell a) (b : B (h - a)) (j : B S.e) :
    let t := (cellIndex _).symm b
    let M := p.patternAt a ha v b
    0 < M.width 0 j ∧ M.peer 0 j = none ↔
      ∃ e : p.toPresentation.BorderSpan, (H).units.place e.val.1 = (v, t) ∧ e.val.2 = j := by
  intro t M
  let y : S.Vtx := (p.host v.1, p.block ((splitCell a ha).symm (v.2, t)), 0)
  have hv (w : G.diagram.V) : p.vertex w = y ↔ (H).units.place w = (v, t) :=
    p.addressAt_eq a ha v b w
  have peer : M.peer 0 j = none ↔ S.peer r (y, j) = none := by
    simp [M, patternAt, t, Scheme.peer, Scheme.pattern, y]
  rw [peer]
  change 0 < S.width r (y, j) ∧ _ ↔ _
  constructor
  · rintro ⟨hw, hp⟩
    obtain ⟨w, he⟩ := p.cover ⟨(y, j), ⟨0, hw⟩⟩
    change p.vertex w = y at he
    exact ⟨⟨(w, j), by rw [he]; exact ⟨hw, hp⟩⟩, (hv w).mp he, rfl⟩
  · rintro ⟨⟨⟨w, s⟩, hs⟩, hw, rfl⟩
    rwa [← (hv w).mpr hw]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting
end

/-!
# Identifying the active atoms of a contraction locally

Search only the two-hop neighborhood of the receiving position.
Checkers are counted once by their stamp even if many untouched rows
name the same occurrence.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting

open Coloring Packing Navigation.Emission Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T}
  {u h : ℕ} {S : Scheme F} {r : S.format.obj}
  {G : HostNet F L h u} (p : S.Posting r G) (hu : 0 < u)
  (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)
  (m : Matchings a ha g) (ctl : p.Controls hu a ha g m) (col : Bool)
  (v : Site (G.V × Cell a) (h - a))

local notation "H" => G.regroup a ha
local notation "q" => p.navigation hu a ha
local notation "c" => p.chart hu a ha g m ctl
local notation "nav" => p.groupNav a
local notation "data" => p.records a ha g m.color
local notation "recv" => p.recv a ha
local notation "key" => Navigation.AtomKey S.d S.e (h - a)
local notation "row" => (G.V × Cell a) × B (h - a + S.e)

private theorem checker_at (e : (H).E) (s : Bool) :
    let j := (c).row e
    let ends := Match.localEnds nav data col j.1 j.2
    Match.readPath nav j.1 (cond s ends.2 ends.1) =
      (c).site (g.route m col (Scheme.side H e s) ((H).ix e)) := by
  have he := (c).endpoints col e
  cases s
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

private theorem checker_key (e : (H).E) (s : Bool) :
    let j := (c).row e
    (q).atomKey g m col (Navigation.stubAtom g m e s) =
      checker (tipAt nav data recv col j.1 j.2 s).1 :=
  congrArg (fun t : Tip S.d S.e (h - a) => checker (w := S.e) t.1) (p.tip_eq hu a ha g m ctl col e s)

def Reported (j : key) : Prop :=
  (∃ w ∈ (q).neighborhood v.1, ∃ b,
    (∃ i, 0 < (p.patternAt a ha w b).width 0 i) ∧
    Match.follow nav w (Match.action col (data w) b) = (c).site v ∧
    station (stampAt nav data recv col w b) = j) ∨
  (∃ t : row, t.1 ∈ (q).neighborhood v.1 ∧ ∃ i,
    (Match.rows (data t.1)).control.1 t.2 = true ∧
    Match.readPath nav t.1 (Match.localParties nav data col t.1 t.2 i) = (c).site v ∧
    party col (partyTips nav data recv col t.1 t.2) i = j) ∨
  (∃ t : row, t.1 ∈ (q).neighborhood v.1 ∧ ∃ s : Bool,
    Match.untouched data t = true ∧
    (let ends := Match.localEnds nav data col t.1 t.2
     Match.readPath nav t.1 (cond s ends.2 ends.1) = (c).site v) ∧
    checker (tipAt nav data recv col t.1 t.2 s).1 = j)

theorem atom_image (j : key) :
    j ∈ univ.map ((q).atomNames g m col v) ↔ p.Reported hu a ha g m ctl col v j := by
  have mark (w : (H).V) (b : Cell (h - a)) := p.stamp_eq hu a ha g m ctl col w b
  have role (t : m.items) (i : Fin 6) :
      (q).atomKey g m col (.inr (.inl ⟨t, i⟩)) =
      party col (partyTips nav data recv col ((c).marked t).1 ((c).marked t).2) i :=
    ((q).atom_party g m col t i).trans
      (congrArg (fun y => party col y i) (p.tips_eq hu a ha g m ctl col t))
  constructor
  · intro he
    obtain ⟨⟨t, hv⟩, _, hj⟩ := mem_map.mp he
    simp only [HostNet.receipts, mem_filter, mem_univ, true_and] at hv
    obtain ⟨ht, hw⟩ := hv
    change (q).atomKey g m col t = j at hj
    rcases t with t|⟨t, i⟩|t
    · let y := (H).units.place t
      change g.route m col y.1 y.2 = v at hw
      refine .inl ⟨y.1, hw ▸ (q).window_move g m col y.1 y.2, cellIndex _ y.2, ?_, ?_, ?_⟩
      · exact (p.occupied_iff a ha _ _).mpr ⟨t, ht, by rw [Equiv.symm_apply_apply]; rfl⟩
      · exact ((c).moved col _ _).trans (congrArg (c).site hw)
      · exact (congrArg station (mark _ _)).symm.trans hj
    · change g.party m col t i = v at hw
      exact .inr (.inl ⟨(c).marked t, hw ▸ (q).window_party g m col t i, i,
        ((c).marks _).mpr ⟨t, rfl⟩, ((c).gadget col t i).trans (congrArg _ hw),
        (role _ _).symm.trans hj⟩)
    · obtain ⟨e, he⟩ := ht
      obtain ⟨s, rfl⟩ : ∃ s, (Scheme.side H e.val s, (H).ix e.val) = t := by
        rcases he with he|he
        · exact ⟨false, he⟩
        · exact ⟨true, he⟩
      change g.route m col (Scheme.side H e.val s) ((H).ix e.val) = v at hw
      exact .inr (.inr ⟨(c).row e.val, hw ▸ (q).window_end g m col e.val s, s,
        ((c).untouched_iff _).mpr ⟨e, rfl⟩,
        (p.checker_at hu a ha g m ctl col e.val s).trans (congrArg _ hw),
        (p.checker_key hu a ha g m ctl col e.val s).symm.trans hj⟩)
  · have put (i : (H).Atom g m) (hi : (H).live g m i)
        (hv : (H).anchor g m col i = v) (hk : (q).atomKey g m col i = j) :
        j ∈ univ.map ((q).atomNames g m col v) :=
      mem_map.mpr ⟨⟨i, by simp only [HostNet.receipts, mem_filter, mem_univ, true_and]; exact ⟨hi, hv⟩⟩, mem_univ _, hk⟩
    rintro (⟨w, _, b, ht, hs, hk⟩|⟨t, _, i, ht, hs, hk⟩|⟨t, _, i, ht, hs, hk⟩)
    · obtain ⟨b, rfl⟩ := (cellIndex _).surjective b
      obtain ⟨u, hu', he⟩ := (p.occupied_iff _ _ _ _).mp ht
      rw [Equiv.symm_apply_apply] at he
      refine put (.inl u) hu' ?_ ?_
      · change g.route m col ((H).units.place u).1 ((H).units.place u).2 = v
        rw [he]
        exact (c).site.injective (((c).moved col w b).symm.trans hs)
      · exact ((q).atom_station g m col u).trans ((congrArg
          (fun t => station ((q).stamp g m col t)) he).trans ((congrArg station (mark w b)).trans hk))
    · obtain ⟨t, rfl⟩ := ((c).marks _).mp ht
      exact put (.inr (.inl ⟨t, i⟩)) trivial
        ((c).site.injective (((c).gadget col t i).symm.trans hs)) ((role _ _).trans hk)
    · obtain ⟨e, rfl⟩ := ((c).untouched_iff _).mp ht
      refine put (Navigation.stubAtom (G := H) g m e.val i) ?_
        ((c).site.injective ((p.checker_at hu a ha g m ctl col e.val i).symm.trans hs))
        ((p.checker_key hu a ha g m ctl col e.val i).trans hk)
      refine ⟨e, ?_⟩
      cases i
      · exact .inl rfl
      · exact .inr rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting
end

/-! # Compact keys of incident spans before local numbering -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
open Coloring Packing History.Subround
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z d : ℕ}
  (P : Gadget F) {G : HostNet F L h (P.b * z)} {S : Scheme F} {r : S.format.obj}
  (q : Navigation G d S.e)
  {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (i : g.Choice m P)
  (p : S.Presentation r G.diagram) (v : Site G.V h)

def portKey : PortMap.Port g m P G.units i p v → Bool × SpanKey d S.e h P.b
  | .inl u => (false, q.faceKey P G g m i p u.val)
  | .inr u => (true, q.hiddenKey g m P i u.val)

local notation "col" => g.layout m P i

theorem portKey_exterior (e : p.BorderSpan) (he : g.assign m P G.units i e.val.1 = v) :
    q.portKey P g m i p v (PortMap.exterior g m P G.units i p v e he) =
      (false, Emission.exterior (q.stamp g m col (G.units.place e.val.1)) e.val.2) := rfl

theorem portKey_demand (e : G.E) (t : Bool)
    (he : g.route m col (cond t (G.dst e) (G.src e)) (G.ix e) = v) :
    q.portKey P g m i p v (PortMap.demand g m P G.units i p v e t he) =
      (true, Emission.demand (q.tip g m col e t) t) := by cases t <;> rfl

theorem portKey_supply (e : g.Supply m P i) (t : Bool)
    (he : PortMap.supplySite g m P i e t = v) :
    q.portKey P g m i p v (PortMap.supply g m P G.units i p v e t he) =
      Emission.pointer col (q.eventTips g m col P i e) (eventKind g m P i e)
        (decide ((g.contact m col e).1 = (g.contact m col e).2)) t := by
  by_cases h : (g.contact m col e).1 = (g.contact m col e).2
  · rw [PortMap.supply, dif_pos h, decide_eq_true h]
    exact q.hidden_new g m P i e t
  · rw [PortMap.supply, dif_neg h, decide_eq_false h]
    exact q.visible_new P G g m i p ⟨e, h⟩ t

end OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
end

/-! # Recovering all hidden and visible keys from active records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation.Emission
open Coloring

variable {V : Type} {d h w ℓ b : ℕ} (nav : V → B d → V)
  (data : V → (Match.Input d h w w ℓ).obj) (col : Bool)

def oldAt (j : V × B (h + w)) (s : Bool) : V × B ℓ :=
  let ends := Match.localEnds nav data col j.1 j.2
  Match.readPath nav j.1 (cond s ends.2 ends.1)

def newAt (j : Match.Candidate V (h + w) b) (s : Bool) : V × B ℓ :=
  let ends := Match.paths nav data col j
  Match.readPath nav j.1.1 (cond s ends.2 ends.1)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation.Emission

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting
open Coloring Packing Navigation.Emission Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T}
  {h z : ℕ} {P : Gadget F} {S : Scheme F} {r : S.format.obj}
  {G : HostNet F L h (P.b * z)} (p : S.Posting r G)
  (hu : 0 < P.b * z) (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)
  (m : Matchings a ha g) (ctl : p.Controls hu a ha g m) (i : g.Choice m P)

local notation "H" => G.regroup a ha
local notation "q" => p.navigation hu a ha
local notation "c" => p.chart hu a ha g m ctl
local notation "col" => g.layout m P i
local notation "data" => p.records a ha g m.color

local notation "nav" => p.groupNav a
local notation "candidate" => Match.Candidate (G.V × Cell a) (h - a + S.e) P.b

theorem oldAt_eq (t : (H).E) (s : Bool) :
    oldAt nav data col ((c).row t) s =
      (c).site (g.route m col (Scheme.side H t s) ((H).ix t)) := by
  have he := (c).endpoints col t
  cases s
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

theorem newAt_eq (t : g.Supply m P i) (s : Bool) :
    newAt nav data col ((c).event P i t) s =
      (c).site (cond s (g.contact m col t).2 (g.contact m col t).1) := by
  have he := (c).read_event P i col t
  cases s
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

theorem old_key (t : (H).E) (s : Bool) :
    let j := (c).row t
    (q).hiddenKey g m P i (cond s (.inr (.inl t)) (.inl t)) =
      demand (tipAt nav data (p.recv a ha) col j.1 j.2 s) s :=
  ((q).hidden_old g m P i t s).trans
    (congrArg (fun x => demand x s) (p.tip_eq hu a ha g m ctl col t s))

theorem supply_key (t : g.Supply m P i) (s : Bool) :
    let j := (c).event P i t
    (q).supplyKey g m col P i t s =
      supply col (supplyTips nav data (p.recv a ha) col j) j.2 s :=
  ((q).supply_eq g m col P i t s).trans (congrArg₂ (fun x y => supply col x y s)
    (p.eventTips_eq hu a ha g m ctl col P i t) (p.eventKind_eq hu a ha g m ctl P i t))

variable (shape : (G.V × Cell a) × B (h - a + S.e) → Fin 8 → ℕ)
  (code : ∀ t, shape ((p.chart hu a ha g m ctl).marked t) = g.profile m i t)
  (v : Site (G.V × Cell a) (h - a)) (j : Navigation.SpanKey S.d S.e (h - a) P.b)

private theorem in_window (t : g.Supply m P i) (s : Bool)
    (he : cond s (g.contact m col t).2 (g.contact m col t).1 = v) :
    ((c).event P i t).1.1 ∈ (q).neighborhood v.1 := by
  have hs := (q).window_supply g m col P i t s
  subst v
  rcases t with ⟨t, j, l⟩ | ⟨t, l⟩ <;> exact hs

include code in
theorem hidden_image :
    j ∈ univ.map ((q).hiddenNames g m P i v) ↔
      (∃ (t : (G.V × Cell a) × B (h - a + S.e)) (s : Bool),
        t.1 ∈ (q).neighborhood v.1 ∧ (Match.rows (data t.1)).active t.2 = true ∧ oldAt nav data col t s = (c).site v ∧
        demand (tipAt nav data (p.recv a ha) col t.1 t.2 s) s = j) ∨
      (∃ t : candidate, t.1.1 ∈ (q).neighborhood v.1 ∧ Match.enabled data shape t = true ∧
        newAt nav data col t false = (c).site v ∧ newAt nav data col t true = (c).site v ∧
        .inr (supply col (supplyTips nav data (p.recv a ha) col t) t.2 false) = j) := by
  have old := p.oldAt_eq hu a ha g m ctl i
  have new := p.newAt_eq hu a ha g m ctl i
  have first := p.old_key hu a ha g m ctl i
  have second := p.supply_key hu a ha g m ctl i
  have win (t : (H).E) (s : Bool) (he : g.route m col (Scheme.side H t s) ((H).ix t) = v) :
      ((c).row t).1 ∈ (q).neighborhood v.1 := by
    rw [← he]
    exact (q).window_end g m col t s
  constructor
  · intro hj
    obtain ⟨⟨t|t|t, ht⟩, _, he⟩ := mem_map.mp hj
    · exact .inl ⟨(c).row t, false, win t false (congrArg Prod.fst ht), ((c).active _).mpr ⟨t, rfl⟩,
        (old t false).trans (congrArg (c).site (congrArg Prod.fst ht)), (first t false).symm.trans he⟩
    · exact .inl ⟨(c).row t, true, win t true (congrArg Prod.fst ht), ((c).active _).mpr ⟨t, rfl⟩,
        (old t true).trans (congrArg (c).site (congrArg Prod.fst ht)), (first t true).symm.trans he⟩
    · exact .inr ⟨(c).event P i t, p.in_window hu a ha g m ctl i v t false (congrArg Prod.fst ht),
        ((c).enabled_iff P i shape code _).mpr ⟨t, rfl⟩,
        (new t false).trans (congrArg (c).site (congrArg Prod.fst ht)),
        (new t true).trans (congrArg (c).site (congrArg Prod.snd ht)),
        (congrArg Sum.inr (second t false).symm).trans he⟩
  · rintro (⟨j, s, _, hj, hv, he⟩|⟨j, _, hj, hv, hw, he⟩)
    · obtain ⟨t, rfl⟩ := ((c).active j).mp hj
      have hm := (c).site.injective ((old t s).symm.trans hv)
      have hloc : History.Subround.ends g m P i (cond s (.inr (.inl t)) (.inl t)) = (v, v) := by
        cases s <;> exact Prod.ext hm hm
      exact mem_map.mpr ⟨⟨_, hloc⟩, mem_univ _, (first t s).trans he⟩
    · obtain ⟨t, rfl⟩ := ((c).enabled_iff P i shape code j).mp hj
      have hloc : g.contact m col t = (v, v) := Prod.ext
        ((c).site.injective ((new t false).symm.trans hv))
        ((c).site.injective ((new t true).symm.trans hw))
      exact mem_map.mpr ⟨⟨.inr (.inr t), hloc⟩, mem_univ _, (congrArg Sum.inr (second t false)).trans he⟩

include code in
theorem visible_image :
    j ∈ univ.map ((q).visibleNames P H g m i p.toPresentation v) ↔
      (∃ (w : G.V × Cell a) (b : B (h - a)) (s : B S.e), w ∈ (q).neighborhood v.1 ∧
        (0 < (p.patternAt a ha w b).width 0 s ∧ (p.patternAt a ha w b).peer 0 s = none) ∧
        Match.follow nav w (Match.action col (data w) b) = (c).site v ∧
        exterior (stampAt nav data (p.recv a ha) col w b) s = j) ∨
      (∃ (t : candidate) (s : Bool), t.1.1 ∈ (q).neighborhood v.1 ∧
        Match.enabled data shape t = true ∧ newAt nav data col t s = (c).site v ∧
        newAt nav data col t false ≠ newAt nav data col t true ∧
        .inr (supply col (supplyTips nav data (p.recv a ha) col t) t.2 s) = j) := by
  have new := p.newAt_eq hu a ha g m ctl i
  have key := p.supply_key hu a ha g m ctl i
  have border (t : p.toPresentation.BorderSpan) := (q).visible_old P H g m i p.toPresentation t
  have loc (w : G.V × Cell a) (b : Cell (h - a)) :
      Match.follow nav w (Match.action col (data w) (cellIndex _ b)) = (c).site (g.route m col w b) :=
    (c).moved col w b
  constructor
  · intro hj
    obtain ⟨⟨t|⟨t, s⟩, ht⟩, _, he⟩ := mem_map.mp hj
    · let w := (H).units.place t.val.1
      change g.route m col w.1 w.2 = v at ht
      have win := (q).window_move g m col w.1 w.2
      refine .inl ⟨w.1, cellIndex _ w.2, t.val.2, ?_, ?_, (loc _ _).trans (congrArg (c).site ht), ?_⟩
      · rw [← ht]
        exact win
      · apply (p.border_iff a ha _ _ _).mpr
        exact ⟨t, by rw [Equiv.symm_apply_apply]; rfl, rfl⟩
      · exact (congrArg (fun z => exterior z t.val.2)
          (p.stamp_eq hu a ha g m ctl col w.1 w.2).symm).trans ((border t).symm.trans he)
    · refine .inr ⟨(c).event P i t.val, s, p.in_window hu a ha g m ctl i v t.val s ht,
        ((c).enabled_iff P i shape code _).mpr ⟨t.val, rfl⟩, (new t.val s).trans (congrArg (c).site ht),
        ?_, (congrArg Sum.inr (key t.val s).symm).trans he⟩
      exact fun e => t.property ((c).site.injective ((new t.val false).symm.trans (e.trans (new t.val true))))
  · rintro (⟨w, b, s, _, hb, hv, he⟩|⟨t, s, _, ht, hv, hw, he⟩)
    · obtain ⟨b, rfl⟩ := (cellIndex (h - a)).surjective b
      obtain ⟨j, hj, rfl⟩ := (p.border_iff a ha w _ s).mp hb
      rw [Equiv.symm_apply_apply] at hj
      have hroute := (c).site.injective ((loc w b).symm.trans hv)
      have hwhere : History.Subround.whereAt g m P (H).units i p.toPresentation (.inl j) = v := by
        change g.route m col ((H).units.place j.val.1).1 ((H).units.place j.val.1).2 = v
        rw [hj]
        exact hroute
      refine mem_map.mpr ⟨⟨.inl j, hwhere⟩, mem_univ _, (border j).trans ?_⟩
      rw [hj]
      exact (congrArg (fun z => exterior z j.val.2) (p.stamp_eq hu a ha g m ctl col w b)).trans he
    · obtain ⟨t, rfl⟩ := ((c).enabled_iff P i shape code t).mp ht
      have hne : (g.contact m col t).1 ≠ (g.contact m col t).2 := fun e =>
        hw ((new t false).trans ((congrArg (c).site e).trans (new t true).symm))
      have hwhere := (c).site.injective ((new t s).symm.trans hv)
      exact mem_map.mpr ⟨⟨.inr (⟨t, hne⟩, s), hwhere⟩, mem_univ _, (congrArg Sum.inr (key t s)).trans he⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting
end

/-! # Comparing destination names in two local coordinate systems -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Window
open Coloring Match Navigation.Emission
open scoped Classical

variable {V W X : Type} {d h e ℓ n : ℕ} {α : Env V X d h e ℓ} {β : Env W X d h e ℓ}

def Env.issuers (α : Env V X d h e ℓ) :=
  Finset.univ.image fun i : Option (B d) × Option (B d) =>
    let v := i.1.elim α.root (α.nav α.root)
    i.2.elim v (α.nav v)

theorem Related.issuers {v : V} (hv : v ∈ α.issuers) :
    ∃ w ∈ β.issuers, Related α β 2 v w := by
  obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hv
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)), ?_⟩
  have r : Related α β 0 α.root β.root := related_root
  cases i <;> cases j
  · exact r.widen (by decide)
  · exact (r.next _).widen (by decide)
  · exact (r.next _).widen (by decide)
  · exact (r.next _).next _

def Names (α : Env V X d h e ℓ) (β : Env W X d h e ℓ) (x : V × B ℓ) (y : W × B ℓ) :=
  Related α β 4 x.1 y.1 ∧ x.2 = y.2

theorem names_root (i : B ℓ) : Names α β (α.root, i) (β.root, i) :=
  ⟨related_root.widen (by decide), rfl⟩

variable (a : Agree α β 4) {v : V} {w : W} (r : Related α β 2 v w)

include a in
theorem Agree.identical {x x' : V × B ℓ} {y y' : W × B ℓ}
    (h₁ : Names α β x y) (h₂ : Names α β x' y') :
    x = x' ↔ y = y' := by
  rw [Prod.ext_iff, Prod.ext_iff, a.equal h₁.1 h₂.1, h₁.2, h₂.2]

include a r

theorem Agree.motion (c : Bool) (b : B h) :
    Names α β (follow α.nav v (action c (α.data v) b)) (follow β.nav w (action c (β.data w) b)) := by
  rw [(a.records r (by decide)).1]
  exact ⟨(r.follow _).widen (by decide), rfl⟩

omit a in
private theorem related_path (p : (Match.Path d ℓ).obj) :
    Names α β (readPath α.nav v p) (readPath β.nav w p) :=
  ⟨r.path p, rfl⟩

theorem Agree.gadget (c : Bool) (i : B (h + e)) (j : Fin 6) :
    Names α β (readPath α.nav v (localParties α.nav α.data c v i j))
      (readPath β.nav w (localParties β.nav β.data c w i j)) := by
  rw [a.parties r (by decide)]
  exact related_path r _

theorem Agree.oldAt (c : Bool) (i : B (h + e)) (s : Bool) :
    Names α β (oldAt α.nav α.data c (v, i) s) (oldAt β.nav β.data c (w, i) s) := by
  unfold Navigation.Emission.oldAt
  rw [a.ends r (by decide)]
  exact related_path r _

theorem Agree.newAt (c : Bool) (i : B (h + e)) {b : ℕ} (j : Kind b) (s : Bool) :
    Names α β (newAt α.nav α.data c ((v, i), j) s) (newAt β.nav β.data c ((w, i), j) s) := by
  unfold Navigation.Emission.newAt
  rw [a.paths r (by decide)]
  exact related_path r _

theorem Agree.untouched (i : B (h + e)) :
    Match.untouched α.data (v, i) = Match.untouched β.data (w, i) := by
  simp only [Match.untouched, (a.records r (by decide)).1]

theorem Agree.enabled (f : X → B (h + e) → Fin 8 → ℕ) (i : B (h + e)) {b : ℕ} (j : Kind b) :
    Match.enabled α.data (fun t => f (α.extra t.1) t.2) ((v, i), j) =
      Match.enabled β.data (fun t => f (β.extra t.1) t.2) ((w, i), j) := by
  rcases j with ⟨j, k⟩|k
  · simp only [Match.enabled, (a.records r (by decide)).1, (a.records r (by decide)).2.2]
  · exact a.untouched r i

end OAI.LinearAlgebra.MatrixExponent.Assembly.Window
end

/-!
# Receipt lists depend only on the rooted window

The candidate issuer is at distance at most two; reading either of
its endpoints needs at most two more hops. Raw names are compared
locally, without storing absolute host addresses.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Window
open Coloring Navigation Navigation.Emission Match
open scoped Classical

variable {V W X F : Type} {d h e ℓ k b : ℕ} {α : Env V X d h e ℓ} {β : Env W X d h e ℓ}

private theorem issuer_exists {f : V → Prop} {g : W → Prop}
    (hh : ∀ v w, Related α β 2 v w → (f v ↔ g w)) :
    (∃ v ∈ α.issuers, f v) ↔ ∃ w ∈ β.issuers, g w := by
  constructor
  · rintro ⟨v, hv, hf⟩
    obtain ⟨w, hw, r⟩ := Related.issuers (β := β) hv
    exact ⟨w, hw, (hh v w r).mp hf⟩
  · rintro ⟨w, hw, hg⟩
    obtain ⟨v, hv, p, hp, e, f⟩ := Related.issuers (β := α) hw
    exact ⟨v, hv, (hh v w ⟨p, hp, f, e⟩).mpr hg⟩

private theorem row_exists {A : Type} {f : V × A → Prop} {g : W × A → Prop}
    (hh : ∀ v w, Related α β 2 v w → ∀ i, f (v, i) ↔ g (w, i)) :
    (∃ v, v.1 ∈ α.issuers ∧ f v) ↔ ∃ w, w.1 ∈ β.issuers ∧ g w := by
  simp only [Prod.exists, exists_and_left]
  exact issuer_exists fun v w r => exists_congr (hh v w r)

private theorem event_exists {A Z : Type} {f : (V × A) × Z → Prop} {g : (W × A) × Z → Prop}
    (hh : ∀ v w, Related α β 2 v w → ∀ i j, f ((v, i), j) ↔ g ((w, i), j)) :
    (∃ v, v.1.1 ∈ α.issuers ∧ f v) ↔ ∃ w, w.1.1 ∈ β.issuers ∧ g w := by
  simp only [Prod.exists, exists_and_left]
  exact issuer_exists fun v w r => exists_congr fun i => exists_congr (hh v w r i)

variable (pattern : X → B h → Pattern F d k e) (shape : X → B (h + e) → Fin 8 → ℕ)

namespace Env
variable (α : Env V X d h e ℓ) (col : Bool) (u : B ℓ)

def atoms (j : AtomKey d e h) : Prop :=
  (∃ w ∈ α.issuers, ∃ i,
    (∃ k, 0 < (pattern (α.extra w) i).width 0 k) ∧
    follow α.nav w (action col (α.data w) i) = (α.root, u) ∧
    station (α.stamp col w i) = j) ∨
  (∃ t : V × B (h + e), t.1 ∈ α.issuers ∧ ∃ i,
    (rows (α.data t.1)).control.1 t.2 = true ∧
    readPath α.nav t.1 (localParties α.nav α.data col t.1 t.2 i) = (α.root, u) ∧
    party col (α.tips col t.1 t.2) i = j) ∨
  (∃ t : V × B (h + e), t.1 ∈ α.issuers ∧ ∃ s : Bool, untouched α.data t = true ∧
    oldAt α.nav α.data col t s = (α.root, u) ∧ checker (α.tip col t.1 t.2 s).1 = j)

def hidden (j : SpanKey d e h b) : Prop :=
  (∃ (t : V × B (h + e)) (s : Bool), t.1 ∈ α.issuers ∧ (rows (α.data t.1)).active t.2 = true ∧
    oldAt α.nav α.data col t s = (α.root, u) ∧ demand (α.tip col t.1 t.2 s) s = j) ∨
  (∃ t : Candidate V (h + e) b, t.1.1 ∈ α.issuers ∧
    enabled α.data (fun t => shape (α.extra t.1) t.2) t = true ∧
    newAt α.nav α.data col t false = (α.root, u) ∧ newAt α.nav α.data col t true = (α.root, u) ∧
    .inr (supply col (α.supplies col t) t.2 false) = j)

def visible (j : SpanKey d e h b) : Prop :=
  (∃ (w : V) (i : B h) (t : B e), w ∈ α.issuers ∧
    (0 < (pattern (α.extra w) i).width 0 t ∧ (pattern (α.extra w) i).peer 0 t = none) ∧
    follow α.nav w (action col (α.data w) i) = (α.root, u) ∧
    exterior (α.stamp col w i) t = j) ∨
  (∃ (t : Candidate V (h + e) b) (s : Bool), t.1.1 ∈ α.issuers ∧
    enabled α.data (fun t => shape (α.extra t.1) t.2) t = true ∧
    newAt α.nav α.data col t s = (α.root, u) ∧
    newAt α.nav α.data col t false ≠ newAt α.nav α.data col t true ∧
    .inr (supply col (α.supplies col t) t.2 s) = j)
end Env

variable (a : Agree α β 4) (col : Bool) (u : B ℓ)
include a

theorem Agree.atoms (j : AtomKey d e h) :
    α.atoms pattern col u j ↔ β.atoms pattern col u j := by
  unfold Env.atoms
  refine or_congr ?_ (or_congr ?_ ?_)
  · refine issuer_exists fun v w r => exists_congr fun i => ?_
    rw [a.identical (a.motion r col i) (names_root u), a.stamp r (by decide),
      (a.records r (by decide)).2.2]
  · refine row_exists fun v w r i => exists_congr fun t => ?_
    rw [a.identical (a.gadget r col i t) (names_root u), a.tips r (by decide),
      (a.records r (by decide)).1]
  · refine row_exists fun v w r i => exists_congr fun t => ?_
    rw [a.identical (a.oldAt r col i t) (names_root u), a.tip r (by decide), a.untouched r]

theorem Agree.hidden (j : SpanKey d e h b) :
    α.hidden shape col u j ↔ β.hidden shape col u j := by
  unfold Env.hidden
  refine or_congr ?_ ?_
  · simp only [exists_and_left]
    refine row_exists fun v w r i => and_congr (by rw [(a.records r (by decide)).1])
      (exists_congr fun t => ?_)
    rw [a.identical (a.oldAt r col i t) (names_root u), a.tip r (by decide)]
  · refine event_exists fun v w r i t => ?_
    rw [a.identical (a.newAt r col i t false) (names_root u),
      a.identical (a.newAt r col i t true) (names_root u), a.enabled r, a.supplies r (by decide)]

theorem Agree.visible (j : SpanKey d e h b) :
    α.visible pattern shape col u j ↔ β.visible pattern shape col u j := by
  unfold Env.visible
  refine or_congr ?_ ?_
  · simp only [exists_and_left]
    refine issuer_exists fun v w r => exists_congr fun i => exists_congr fun t => ?_
    rw [a.identical (a.motion r col i) (names_root u), a.stamp r (by decide),
      (a.records r (by decide)).2.2]
  · simp only [exists_and_left]
    refine event_exists fun v w r i t => and_congr (by rw [a.enabled r]) (exists_congr fun s => ?_)
    simp only [ne_eq]
    rw [a.identical (a.newAt r col i t s) (names_root u),
      not_congr (a.identical (a.newAt r col i t false) (a.newAt r col i t true)),
      a.supplies r (by decide)]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Window
end

/-! # Recovering the three compact-name dictionaries from a local window -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing Finset
open scoped Classical

namespace Window

abbrev Lists (d w h b : ℕ) := Finset (Navigation.AtomKey d w h) ×
  Finset (Navigation.SpanKey d w h b) × Finset (Navigation.SpanKey d w h b)

variable {V W X F : Type} {d h e ℓ k b : ℕ}
  (pattern : X → B h → Pattern F d k e) (shape : X → B (h + e) → Fin 8 → ℕ)

def Env.lists (α : Env V X d h e ℓ) (col : Bool) (key : B ℓ) : Lists d e h b :=
  (univ.filter (α.atoms pattern col key), univ.filter (α.hidden shape col key),
    univ.filter (α.visible pattern shape col key))

theorem Agree.lists {α : Env V X d h e ℓ} {β : Env W X d h e ℓ} (ha : Agree α β 4)
    (col : Bool) (key : B ℓ) :
    α.lists (b := b) pattern shape col key = β.lists pattern shape col key := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i
    simp only [Env.lists, mem_filter, mem_univ, true_and]
    exact ha.atoms pattern _ _ _
  · ext i
    simp only [Env.lists, mem_filter, mem_univ, true_and]
    exact ha.hidden shape _ _ _
  · ext i
    simp only [Env.lists, mem_filter, mem_univ, true_and]
    exact ha.visible pattern shape _ _ _

end Window

namespace Scheme.Posting

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T}
  {h z : ℕ} {P : Gadget F} {S : Scheme F} {r : S.format.obj}
  {G : HostNet F L h (P.b * z)} (p : S.Posting r G)
  (hu : 0 < P.b * z) (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)
  (m : Matchings a ha g) (ctl : p.Controls hu a ha g m) (i : g.Choice m P)

local notation "H" => G.regroup a ha
local notation "q" => p.navigation hu a ha
local notation "c" => p.chart hu a ha g m ctl
local notation "col" => g.layout m P i

abbrev Detail (S : Scheme F) (J : Type) (n : ℕ) :=
  (B n → B S.ℓ) × (B (n + S.e) → J)

variable {J : Type} (selector : (G.V × Cell a) × B (h - a + S.e) → J)
  (profile : J → Fin 8 → ℕ) (v : Site (G.V × Cell a) (h - a))

def environment : Window.Env (G.V × Cell a) (Detail S J (h - a)) S.d (h - a) S.e (h - a + 1) where
  root := v.1
  nav := p.groupNav a
  data := p.records a ha g m.color
  recv := p.recv a ha
  extra w := (fun b => (r (p.host w.1)).2 (p.block ((splitCell a ha).symm (w.2, (cellIndex _).symm b))),
    fun j => selector (w, j))

def dictionaries : Window.Lists S.d S.e (h - a) P.b :=
  (univ.map ((q).atomNames g m col v), univ.map ((q).hiddenNames g m P i v),
    univ.map ((q).visibleNames P H g m i p.toPresentation v))

theorem dictionaries_eq (code : ∀ t, profile (selector ((c).marked t)) = g.profile m i t) :
    p.dictionaries hu a ha g m i v =
      (p.environment a ha g m selector v).lists
        (fun t b => S.decode (t.1 b)) (fun t j => profile (t.2 j)) col (intervalCode _ v.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext j
    simp only [dictionaries, Window.Env.lists, mem_filter, mem_univ, true_and]
    exact p.atom_image hu a ha g m ctl col v j
  · ext j
    simp only [dictionaries, Window.Env.lists, mem_filter, mem_univ, true_and]
    exact p.hidden_image hu a ha g m ctl i (profile ∘ selector) code v j
  · ext j
    simp only [dictionaries, Window.Env.lists, mem_filter, mem_univ, true_and]
    exact p.visible_image hu a ha g m ctl i (profile ∘ selector) code v j

end Scheme.Posting
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Comparing two contracted occurrences

Each occurrence may come from a different original diagram and group.
Only the common pattern menu, gadget and scales are shared.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F]

abbrev ChoiceTag (P : Gadget F) := Option (Fin P.copies × ↥P.shapes)

def profileOf (P : Gadget F) : ChoiceTag P → Fin 8 → ℕ :=
  fun q => q.elim (fun _ => 0) (fun i => i.2.val)

structure State (S : Scheme F) (P : Gadget F) (a h z Δ D k : ℕ) (B' : ℝ) where
  T : Type
  [finite : Fintype T]
  x : Wire
  y : Wire
  L : Fringe x y T
  G : HostNet F L h (P.b * z)
  r : S.format.obj
  p : S.Posting r G
  ha : a ≤ h
  hz : 0 < z
  g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load
  m : Scheme.Posting.Matchings a ha g
  ctl : p.Controls (Nat.mul_pos P.pos hz) a ha g m
  i : g.Choice m P
  selector : (G.V × Cell a) × B (h - a + S.e) → ChoiceTag P
  selected : ∀ t, selector ((p.chart (Nat.mul_pos P.pos hz) a ha g m ctl).marked t) = some (i t)
  v : Site (G.V × Cell a) (h - a)

attribute [instance] State.finite

theorem Window.Agree.restrict {V W X : Type} {d h e ℓ m n : ℕ}
    {α : Window.Env V X d h e ℓ} {β : Window.Env W X d h e ℓ} (h : Window.Agree α β n)
    (hm : m ≤ n) : Window.Agree α β m :=
  ⟨fun _ _ hp hq => h.same _ _ (hp.trans hm) (hq.trans hm),
   fun _ hp => h.data _ (hp.trans hm), fun _ hp => h.recv _ (hp.trans hm),
   fun _ hp => h.extra _ (hp.trans hm)⟩

namespace State
variable {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
    (u v : State S P a h z Δ D k B')

include u in
theorem hu : 0 < P.b * z := Nat.mul_pos P.pos u.hz

abbrev H := u.G.regroup a u.ha
abbrev q := u.p.navigation u.hu a u.ha
abbrev c := u.p.chart u.hu a u.ha u.g u.m u.ctl
abbrev col := u.g.layout u.m P u.i
abbrev env := u.p.environment a u.ha u.g u.m u.selector u.v
abbrev lists := u.p.dictionaries u.hu a u.ha u.g u.m u.i u.v

theorem code (t : u.m.items) : profileOf P (u.selector (u.c.marked t)) = u.g.profile u.m u.i t := by
  rw [show u.selector (u.c.marked t) = some (u.i t) from u.selected t]
  rfl

structure Same (n : ℕ) : Prop where
  agree : Window.Agree u.env v.env n
  layout : u.col = v.col
  key : intervalCode _ u.v.2 = intervalCode _ v.v.2

variable {u v} {n : ℕ}

theorem Same.symm (h : u.Same v n) : v.Same u n := ⟨h.agree.symm, h.layout.symm, h.key.symm⟩

theorem Same.lists (e : u.Same v n) (hn : 4 ≤ n) : u.lists = v.lists := by
  have hu := u.p.dictionaries_eq u.hu a u.ha u.g u.m u.ctl u.i u.selector (profileOf P) u.v u.code
  have hv := v.p.dictionaries_eq v.hu a v.ha v.g v.m v.ctl v.i v.selector (profileOf P) v.v v.code
  refine hu.trans (Eq.trans ?_ hv.symm)
  rw [show u.g.layout u.m P u.i = v.g.layout v.m P v.i from e.layout, e.key]
  exact (e.agree.restrict hn).lists _ _ _ _

end State
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Assembly.History.Guard -/

/-!
# One selector per selected thin row

At an active seat the word is a zero-based index into the fixed
gadget menu. Every unused seat must contain zero, so padding
introduces no extra multiplicity in the sum over selectors.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing Transcript Finset
open scoped Classical

namespace Branches

abbrev Slot (m a n : ℕ) := (B m × B a) × B n

abbrev format (m a n b : ℕ) := Fmt.pi (fun _ : Slot m a n => Format.addr b)

variable {I J A : Type} [Fintype A] {b : ℕ}
    (row : I ↪ J) (hb : Fintype.card A ≤ 2 ^ b)

def selector : Transcript.Selector (I → A) (J → B b) where
  write f := Function.extend row (fun i => Fin.castLE hb (Fintype.equivFin A (f i))) (fun _ => 0)
  read x :=
    if h : (∀ i, (x (row i)).val < Fintype.card A) ∧ (∀ j ∉ Set.range row, x j = 0) then
      some (fun i => (Fintype.equivFin A).symm ⟨(x (row i)).val, h.1 i⟩) else none
  valid x f := by
    constructor
    · split
      · rename_i h
        intro he
        cases Option.some.inj he
        funext j
        by_cases hj : j ∈ Set.range row
        · obtain ⟨i, rfl⟩ := hj
          rw [row.injective.extend_apply, Equiv.apply_symm_apply]
          rfl
        · rw [Function.extend_apply' _ _ _ hj, h.2 j hj]
      · simp
    · rintro rfl
      split
      · congr 1
        funext i
        apply (Fintype.equivFin A).injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        simp only [row.injective.extend_apply, Fin.val_castLE]
      · rename_i h
        exfalso
        apply h
        exact ⟨fun i => by rw [row.injective.extend_apply]; exact (Fintype.equivFin A (f i)).isLt,
          fun j hj => Function.extend_apply' _ _ _ hj⟩

theorem write_at (f : I → A) (i : I) :
    (selector row hb).write f (row i) = Fin.castLE hb (Fintype.equivFin A (f i)) :=
  by simp only [selector, row.injective.extend_apply]

theorem write_pad (f : I → A) (j : J) (hj : j ∉ Set.range row) :
    (selector row hb).write f j = 0 := by simp only [selector, Function.extend_apply' _ _ _ hj]

def valid (N : ℕ) (mark : Bool) (x : B b) : Prop :=
  if mark then x.val < N else x = 0

theorem valid_iff (mask : J → Bool) (hm : ∀ j, mask j = true ↔ j ∈ Set.range row)
    (x : J → B b) :
    ((selector row hb).read x).isSome ↔ ∀ j, valid (Fintype.card A) (mask j) (x j) := by
  unfold selector
  dsimp only
  split
  · rename_i h
    simp only [Option.isSome_some, true_iff]
    intro j
    unfold valid
    split_ifs with hj
    · obtain ⟨i, rfl⟩ := (hm j).mp hj
      exact h.1 i
    · exact h.2 j (mt (hm j).mpr hj)
  · rename_i h
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hx
    apply h
    constructor
    · intro i
      simpa only [valid, if_pos ((hm _).mpr ⟨i, rfl⟩)] using hx (row i)
    · intro j hj
      simpa only [valid, if_neg (mt (hm j).mp hj)] using hx j

def test (F : Type) [Field F] (N : ℕ) (mark : Bool) (x : B b) : F :=
  if valid N mark x then 1 else 0

theorem guard [Fintype J] (F : Type) [Field F] (mask : J → Bool)
    (hm : ∀ j, mask j = true ↔ j ∈ Set.range row) (x : J → B b) :
    (∏ j, test F (Fintype.card A) (mask j) (x j)) = ((selector row hb).read x).elim 0 (fun _ => 1) := by
  have hv := valid_iff row hb mask hm x
  cases hr : (selector row hb).read x with
  | some f =>
    have ht := hv.mp (by simp [hr])
    simp [test, ht]
  | none =>
    have ht := mt hv.mpr (show ¬((selector row hb).read x).isSome by simp [hr])
    push Not at ht
    obtain ⟨j, hj⟩ := ht
    exact prod_eq_zero (mem_univ j) (if_neg hj)

variable {F : Type} [Field F] (P : Gadget F)

abbrev Tag := Fin P.copies × ↥P.shapes

def read (x : B b) : ChoiceTag P :=
  if h : x.val < Fintype.card (Tag P) then some ((Fintype.equivFin (Tag P)).symm ⟨x.val, h⟩) else none

theorem read_write (hb : Fintype.card (Tag P) ≤ 2 ^ b) (f : I → Tag P) (i : I) :
    read P ((selector row hb).write f (row i)) = some (f i) := by
  rw [write_at]
  unfold read
  simp only [Fin.val_castLE, Fin.is_lt, dif_pos, Fin.eta, Equiv.symm_apply_apply]

end Branches

namespace Scheme.Posting
variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u h : ℕ}
  {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u) (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)
  (m : Matchings a ha g) (ctl : p.Controls hu a ha g m)

def placeGroup : G.V × Cell a ↪ B S.m × B a := p.host.prodMap (cellIndex a).toEmbedding

def seats : m.items ↪ Branches.Slot S.m a (h - a + S.e) :=
  (p.chart hu a ha g m ctl).marked.trans ((p.placeGroup a).prodMap (.refl _))

theorem seats_iff (mask : Branches.Slot S.m a (h - a + S.e) → Bool)
    (live : ∀ v j, mask (p.placeGroup a v, j) = (Match.rows (p.records a ha g m.color v)).control.1 j)
    (pad : ∀ v ∉ Set.range (p.placeGroup a), ∀ j, mask (v, j) = false)
    (j : Branches.Slot S.m a (h - a + S.e)) :
    mask j = true ↔ j ∈ Set.range (p.seats hu a ha g m ctl) := by
  let c := p.chart hu a ha g m ctl
  rcases j with ⟨v, j⟩
  constructor
  · intro hm
    have hv : v ∈ Set.range (p.placeGroup a) := by
      by_contra hn
      rw [pad v hn j] at hm
      cases hm
    obtain ⟨w, rfl⟩ := hv
    rw [live] at hm
    obtain ⟨i, hi⟩ := (c.marks (w, j)).mp hm
    exact ⟨i, congrArg (fun t => (p.placeGroup a t.1, t.2)) hi⟩
  · rintro ⟨i, hi⟩
    rw [← hi]
    change mask (p.placeGroup a (c.marked i).1, (c.marked i).2) = true
    rw [live]
    exact (c.marks _).mpr ⟨i, rfl⟩

variable (P : Gadget F) {b : ℕ} (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b)

def branches : Transcript.Selector (g.Choice m P) (Branches.format S.m a (h - a + S.e) b).obj :=
  Branches.selector (p.seats hu a ha g m ctl) hb

theorem read_branch (i : g.Choice m P) (j : m.items) :
    Branches.read P ((p.branches hu a ha g m ctl P hb).write i (p.seats hu a ha g m ctl j)) =
      some (i j) :=
  Branches.read_write _ P hb i j

theorem guard_branch (mask : Branches.Slot S.m a (h - a + S.e) → Bool)
    (hm : ∀ j, mask j = true ↔ j ∈ Set.range (p.seats hu a ha g m ctl))
    (word : (Branches.format S.m a (h - a + S.e) b).obj) :
    (∏ j, Branches.test F (Fintype.card (Branches.Tag P)) (mask j) (word j)) =
      ((p.branches hu a ha g m ctl P hb).read word).elim 0 (fun _ => 1) :=
  Branches.guard _ hb F mask hm word

end Scheme.Posting
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Ordering the incidences of an untouched-wire checker

Order by side and local stub number. No global host or edge identifier
occurs in this order. Both ends of a loop use its source's hidden key.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing Navigation.Emission Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k : ℕ} {B' : ℝ} (u : State S P a h z Δ D k B')

abbrev Occurrence := u.H.V × Cell (h - a)
abbrev CheckRow (o : u.Occurrence) := History.Subround.CheckRow u.g u.m o

def checkName (o : u.Occurrence) : u.CheckRow o ↪ Lex (Bool × B S.e) where
  toFun j := toLex (j.val.2, u.q.stub j.val.1.val j.val.2)
  inj' := by
    rintro ⟨⟨e, s⟩, he⟩ ⟨⟨f, t⟩, hf⟩ h
    obtain ⟨rfl, hk⟩ := Prod.mk.inj (toLex.injective h)
    have hv := Prod.mk.inj (he.trans hf.symm)
    exact Subtype.ext (Prod.ext (Subtype.ext (u.q.separate _ _ _ hv.1 hv.2 hk)) rfl)

theorem check_size (o : u.Occurrence) : Fintype.card (u.CheckRow o) ≤ 2 ^ (S.e + 1) := by
  let f := (u.checkName o).trans ofLex.toEmbedding
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_succ'] using
    Fintype.card_le_of_injective f f.injective

def checkOrder (o : u.Occurrence) : Fin (Fintype.card (u.CheckRow o)) ≃ u.CheckRow o :=
  let s := univ.map (u.checkName o)
  let f : u.CheckRow o ≃ ↥s := Equiv.ofBijective
    (fun i => ⟨u.checkName o i, mem_map_of_mem _ (mem_univ i)⟩)
    ⟨fun _ _ h => (u.checkName o).injective (congrArg Subtype.val h), fun j => by
      obtain ⟨i, _, hi⟩ := mem_map.mp j.property
      exact ⟨i, Subtype.ext hi⟩⟩
  (s.orderIsoOfFin (by simp [s])).toEquiv.trans f.symm

theorem check_index (o : u.Occurrence) (i : u.CheckRow o) :
    ((u.checkOrder o).symm i).val =
      @List.idxOf _ instBEqOfDecidableEq (u.checkName o i) (univ.map (u.checkName o)).sort := by
  let s := univ.map (u.checkName o)
  have hc : s.card = Fintype.card (u.CheckRow o) := by simp [s]
  exact orderIsoOfFin_symm_apply s hc ⟨u.checkName o i, mem_map_of_mem _ (mem_univ i)⟩

def loop (e : u.H.E) : Bool :=
  decide (u.g.route u.m u.col (u.H.src e) (u.H.ix e) = u.g.route u.m u.col (u.H.dst e) (u.H.ix e))

def checkTips {o : u.Occurrence} (i : u.CheckRow o) := u.q.tip u.g u.m u.col i.val.1.val

def checkPtr {o : u.Occurrence} (i : u.CheckRow o) :=
  check (b := P.b) (u.checkTips i) (u.loop i.val.1.val) i.val.2

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

/-! # Checker ordering and pointers are determined by the receiving window -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing Navigation.Emission Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k n : ℕ} {B' : ℝ} {u v : State S P a h z Δ D k B'}
  (same : u.Same v n) (hn : 4 ≤ n)
  {x : u.Occurrence} {y : v.Occurrence}
  (hx : u.g.route u.m u.col x.1 x.2 = u.v) (hy : v.g.route v.m v.col y.1 y.2 = v.v)
  (hs : u.q.stamp u.g u.m u.col x = v.q.stamp v.g v.m v.col y)

include same hn hx hy hs

private theorem check_match (i : u.CheckRow x) :
    ∃ j : v.CheckRow y, u.checkName x i = v.checkName y j ∧
      i.val.2 = j.val.2 ∧ u.checkTips i = v.checkTips j ∧
      u.loop i.val.1.val = v.loop j.val.1.val := by
  obtain ⟨⟨e, b⟩, hi⟩ := i
  let r := u.c.row e.val
  let w := same.agree.restrict hn
  have he : u.g.route u.m u.col (Scheme.side u.H e.val b) (u.H.ix e.val) = u.v :=
    (congrArg (fun t : u.Occurrence => u.g.route u.m u.col t.1 t.2) hi).trans hx
  have win : r.1 ∈ u.env.issuers := by
    have h := u.q.window_end u.g u.m u.col e.val b
    have ht : (u.g.route u.m u.col (Scheme.side u.H e.val b) (u.H.ix e.val)).1 = u.v.1 :=
      congrArg Prod.fst he
    exact (congrArg (fun v => u.H.src e.val ∈ u.q.neighborhood v) ht).mp h
  obtain ⟨p, _, rel⟩ := Window.Related.issuers (β := v.env) win
  have unt : Match.untouched v.env.data (p, r.2) = true :=
    (w.untouched rel r.2).symm.trans ((u.c.untouched_iff r).mpr ⟨e, rfl⟩)
  obtain ⟨f, hf⟩ := (v.c.untouched_iff (p, r.2)).mp unt
  have tip (s : Bool) : u.q.tip u.g u.m u.col e.val s = v.q.tip v.g v.m v.col f.val s := by
    have h := w.tip rel (by decide) u.col r.2 s
    have h' : u.env.tip u.col r.1 r.2 s = v.env.tip v.col (v.c.row f.val).1 (v.c.row f.val).2 s := by
      rw [hf, ← same.layout]
      exact h
    exact (u.p.tip_eq u.hu a u.ha u.g u.m u.ctl u.col e.val s).trans
      (h'.trans (v.p.tip_eq v.hu a v.ha v.g v.m v.ctl v.col f.val s).symm)
  have loc (s : Bool) : Window.Names u.env v.env
      (u.c.site (u.g.route u.m u.col (Scheme.side u.H e.val s) (u.H.ix e.val)))
      (v.c.site (v.g.route v.m v.col (Scheme.side v.H f.val s) (v.H.ix f.val))) := by
    have h' : Window.Names u.env v.env (oldAt u.env.nav u.env.data u.col r s)
        (oldAt v.env.nav v.env.data v.col (v.c.row f.val) s) := by
      rw [hf, ← same.layout]
      exact w.oldAt rel u.col r.2 s
    exact (u.p.oldAt_eq u.hu a u.ha u.g u.m u.ctl u.i e.val s) ▸
      (v.p.oldAt_eq v.hu a v.ha v.g v.m v.ctl v.i f.val s) ▸ h'
  have center : Window.Names u.env v.env (u.c.site u.v) (v.c.site v.v) :=
    ⟨Window.related_root.widen (by decide), same.key⟩
  have hf' := v.c.site.injective ((w.identical (loc b) center).mp (congrArg u.c.site he))
  have hh : (Scheme.side v.H f.val b, v.H.ix f.val) = y := by
    have hstamp := (congrArg Prod.fst (tip b)).symm.trans
      ((congrArg (u.q.stamp u.g u.m u.col) hi).trans hs)
    have ha : v.H.anchor v.g v.m v.col (Navigation.stubAtom v.g v.m f.val b) =
        v.H.anchor v.g v.m v.col (.inr (.inr y)) := hf'.trans hy.symm
    have ha' := v.q.atom_unique v.g v.m v.col ha (congrArg (checker (w := S.e)) hstamp)
    exact Sum.inr.inj (Sum.inr.inj ha')
  refine ⟨⟨(f, b), hh⟩, ?_, rfl, funext tip, ?_⟩
  · exact congrArg (fun t : Tip S.d S.e (h - a) => toLex (b, t.2)) (tip b)
  · have heq := w.identical (loc false) (loc true)
    rw [u.c.site.injective.eq_iff, v.c.site.injective.eq_iff] at heq
    exact decide_eq_decide.mpr heq

private theorem check_names : univ.map (u.checkName x) = univ.map (v.checkName y) := by
  ext t
  constructor
  · intro ht
    obtain ⟨i, _, rfl⟩ := mem_map.mp ht
    obtain ⟨j, hj, _⟩ := check_match same hn hx hy hs i
    exact mem_map.mpr ⟨j, mem_univ _, hj.symm⟩
  · intro ht
    obtain ⟨j, _, rfl⟩ := mem_map.mp ht
    obtain ⟨i, hi, _⟩ := check_match same.symm hn hy hx hs.symm j
    exact mem_map.mpr ⟨i, mem_univ _, hi.symm⟩

theorem Same.checkCount : Fintype.card (u.CheckRow x) = Fintype.card (v.CheckRow y) := by
  simpa only [card_map, card_univ] using congrArg Finset.card (check_names same hn hx hy hs)

theorem Same.check_eq (i : Fin (Fintype.card (u.CheckRow x))) (j : Fin (Fintype.card (v.CheckRow y)))
    (he : i.val = j.val) :
    let t := u.checkOrder x i
    let t' := v.checkOrder y j
    t.val.2 = t'.val.2 ∧ u.checkTips t = v.checkTips t' ∧ u.loop t.val.1.val = v.loop t'.val.1.val := by
  obtain ⟨t, ht, hh⟩ := check_match same hn hx hy hs (u.checkOrder x i)
  have hij : (v.checkOrder y).symm t = j := by
    apply Fin.ext
    rw [v.check_index, ← check_names same hn hx hy hs, ← ht, ← u.check_index, Equiv.symm_apply_apply, he]
  rwa [(v.checkOrder y).symm_apply_eq.mp hij] at hh

theorem Same.checkPtr_eq (i : Fin (Fintype.card (u.CheckRow x))) (j : Fin (Fintype.card (v.CheckRow y)))
    (he : i.val = j.val) :
    u.checkPtr (u.checkOrder x i) = v.checkPtr (v.checkOrder y j) := by
  obtain ⟨a, b, c⟩ := same.check_eq hn hx hy hs i j he
  simp only [checkPtr, a, b, c]

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

/-! # Recovering a gadget selector and its endpoint designations -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing Match Window Navigation.Emission
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k n : ℕ} {B' : ℝ}
    (u : State S P a h z Δ D k B')

private theorem locate_party (i : u.m.items) (j : Fin 6) :
    let r := u.c.marked i
    readPath u.env.nav r.1 (localParties u.env.nav u.env.data u.col r.1 r.2 j) =
      u.c.site (u.g.party u.m u.col i j) := u.c.gadget u.col i j

private theorem local_tips (i : u.m.items) :
    u.q.tips u.g u.m u.col i = u.env.tips u.col (u.c.marked i).1 (u.c.marked i).2 :=
  u.p.tips_eq u.hu a u.ha u.g u.m u.ctl u.col i

variable {u} {v : State S P a h z Δ D k B'}

private theorem Same.center (e : u.Same v n) : Names u.env v.env (u.c.site u.v) (v.c.site v.v) :=
  ⟨related_root.widen (by decide), e.key⟩

/-- An aligned selected row has the same selector, tips and contact
pattern, even if the two instances use different global host numbers. -/
theorem Same.gadget (e : u.Same v n) (hn : 4 ≤ n) {i : u.m.items} {j : v.m.items} {r t : Fin 6}
    (hu : u.g.party u.m u.col i r = u.v) (hv : v.g.party v.m v.col j t = v.v)
    (hk : u.q.atomKey u.g u.m u.col (.inr (.inl ⟨i, r⟩)) =
      v.q.atomKey v.g v.m v.col (.inr (.inl ⟨j, t⟩))) :
    u.i i = v.i j ∧ r = t ∧ u.q.tips u.g u.m u.col i = v.q.tips v.g v.m v.col j ∧
      ∀ t, Names u.env v.env (u.c.site (u.g.party u.m u.col i t))
        (v.c.site (v.g.party v.m v.col j t)) := by
  have he : r = t := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Prod.mk.inj hk).2))).2
  subst t
  let row := u.c.marked i
  have hr : row.1 ∈ u.env.issuers := by
    change u.H.src i.val ∈ u.q.neighborhood u.v.1
    have ht : u.H.src i.val ∈ u.q.neighborhood (u.g.party u.m u.col i r).1 :=
      u.q.window_party u.g u.m u.col i r
    rwa [hu] at ht
  obtain ⟨w, _, hw⟩ := Related.issuers (β := v.env) hr
  have a := e.agree.restrict hn
  obtain ⟨hd, _, hs⟩ := a.records hw (by decide)
  have hm : (rows (u.env.data row.1)).control.1 row.2 = true := (u.c.marks row).mpr ⟨i, rfl⟩
  rw [hd] at hm
  obtain ⟨f, hf⟩ := (v.c.marks (w, row.2)).mp hm
  have selector : u.i i = v.i f := by
    have he := congrArg (fun t => t.2 row.2) hs
    change u.selector row = v.selector (w, row.2) at he
    rw [← hf] at he
    exact Option.some.inj ((u.selected i).symm.trans (he.trans (v.selected f)))
  have tips : u.q.tips u.g u.m u.col i = v.q.tips v.g v.m v.col f := by
    rw [local_tips, local_tips, hf, e.layout]
    exact a.tips hw (by decide) _ _
  have dest (t : Fin 6) : Names u.env v.env (u.c.site (u.g.party u.m u.col i t))
      (v.c.site (v.g.party v.m v.col f t)) := by
    rw [← u.locate_party, ← v.locate_party, hf, e.layout]
    exact a.gadget hw _ _ _
  have hl : v.g.party v.m v.col f r = v.v :=
    v.c.site.injective ((a.identical (dest r) e.center).mp (congrArg u.c.site hu))
  have hkey : v.q.atomKey v.g v.m v.col (.inr (.inl ⟨f, r⟩)) =
      v.q.atomKey v.g v.m v.col (.inr (.inl ⟨j, r⟩)) := by
    refine (v.q.atom_party v.g v.m v.col f r).trans (Eq.trans ?_
      ((u.q.atom_party u.g u.m u.col i r).symm.trans hk))
    exact congrArg₂ (fun c t => Navigation.Emission.party c t r) e.layout.symm tips.symm
  have eq : f = j := by
    have he := v.q.atom_unique v.g v.m v.col (i := .inr (.inl ⟨f, r⟩)) (j := .inr (.inl ⟨j, r⟩))
      (hl.trans hv.symm) hkey
    exact congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj he))
  subst j
  exact ⟨selector, rfl, tips, dest⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

/-! # Checking all selector seats without changing the records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Branches

open Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {u b : ℕ} {L : Set (Table F)}

abbrev Marked (J : Type) [Fintype J] (b : ℕ) := Fmt.pi (fun _ : J => Side.Entry b)

def charge (b : ℕ) := 32 * 2 ^ (2 * b + 2)

private theorem one (hu : 3 ≤ u) (N : ℕ) :
    Action F u L (Side.Entry b) (Side.Entry b) id (fun q => test F N q.1 q.2) (charge b) := by
  intro a c i j
  let : DecidableEq (Side.Entry b).obj := Classical.typeDecidableEq _
  let k (x : Val a) (y : Val c) :=
    let q := view (Side.Entry b) i x
    if q = view (Side.Entry b) j y then test F N q.1 q.2 else 0
  obtain ⟨s, hs, hb⟩ := Net.dense a c k
  obtain ⟨t, ht, hw⟩ := hs.includeWide (L := L) hu
  refine ⟨t, ht.trans ?_, hw⟩
  have hi := Fintype.card_congr i
  have hj := Fintype.card_congr j
  rw [card_slots] at hi hj
  have he : (Side.Entry b).width = 1 + b := by simp [Side.Entry]
  change Fintype.card (Side.Entry b).pins = _ at he
  rw [show wd a + wd c = 2 * b + 2 by omega] at hb
  unfold charge
  omega

theorem check {J : Type} [Fintype J] (hu : 3 ≤ u) (N : ℕ) :
    Action F u L (Marked J b) (Marked J b) id (fun x => ∏ j, test F N (x j).1 (x j).2)
      (Fintype.card J * charge b) := by
  have hw := Kernel.family (fun _ : J => one (L := L) (b := b) hu N)
  rw [sum_const, card_univ, Nat.nsmul_eq_mul] at hw
  unfold Action
  convert hw using 1
  funext x y
  by_cases h : x = y
  · subst y; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [id_eq, if_neg h]
    exact (prod_eq_zero (mem_univ j) (if_neg hj)).symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.Branches
end

/-! # Recovering gadget and checker links from a local window -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Packing History.Subround Navigation.Emission Spectral.Tensor
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k n : ℕ} {B' : ℝ} (u : State S P a h z Δ D k B')

private def rolePtr {d w l : ℕ} (col : Bool) (tips : Fin 2 → Bool → Tip d w l)
    (loop : Fin 8 → Bool) (r : History.Role P) : r.Port → Bool × Navigation.SpanKey d w l P.b
  | .inl p => (true, demand (tips p.val.1 p.val.2) p.val.2)
  | .inr p => pointer col tips (.inl (p.val.1, p.val.2.castLE (by
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p.val.1)).trans
        (P.cost _ r.1.2.property).le))) (loop p.val.1) (r.side p)

private def roleLoop (i : u.m.items) (q : Fin 8) :=
  decide (u.g.party u.m u.col i (sixPair q).1 = u.g.party u.m u.col i (sixPair q).2)

private theorem role_key (i : u.m.items) (j : Fin 6)
    (hv : u.g.party u.m u.col i j = u.v) (q : (role u.g u.m P u.i i j).Port) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
        (matchLinks u.g u.m P u.H.units u.i u.p.toPresentation u.v i j hv q) =
      rolePtr u.col (u.q.tips u.g u.m u.col i) (u.roleLoop i) (u.i i, j) q := by
  cases q with
  | inl q =>
    exact u.q.portKey_demand P u.g u.m u.i u.p.toPresentation u.v _ _
      ((match_demand u.g u.m P u.i i j q).trans hv)
  | inr q =>
    refine (u.q.portKey_supply P u.g u.m u.i u.p.toPresentation u.v _ _
      (match_site u.g u.m P u.i u.v i j hv q)).trans ?_
    simp only [rolePtr, roleLoop, roleEdge, Navigation.eventTips, Navigation.eventKind, Grouping.contact]
    congr 1
    exact decide_eq_decide.mpr Iff.rfl

private theorem checker_key (o : u.Occurrence) (hv : u.g.route u.m u.col o.1 o.2 = u.v)
    (i : Fin (Fintype.card (u.CheckRow o))) (t : Option (Fin P.b)) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
        (checkLinks u.g u.m P u.H.units u.i u.p.toPresentation u.v o hv (u.checkOrder o) (i, t)) =
      u.checkPtr (u.checkOrder o i) t := by
  cases t with
  | none =>
    exact u.q.portKey_demand P u.g u.m u.i u.p.toPresentation u.v _ _
      (check_demand u.g u.m P u.i u.v o hv (u.checkOrder o i))
  | some t =>
    refine (u.q.portKey_supply P u.g u.m u.i u.p.toPresentation u.v _ _
      (check_site u.g u.m P u.i u.v o hv (u.checkOrder o i) t)).trans ?_
    simp only [checkPtr, check, checkTips, loop, checkEdge, Navigation.eventTips, Navigation.eventKind, Grouping.contact]
    apply congrArg (fun d => pointer false (fun _ => u.checkTips (u.checkOrder o i))
      (.inr t) d (u.checkOrder o i).val.2)
    exact decide_eq_decide.mpr Iff.rfl

variable {u} {v : State S P a h z Δ D k B'}

theorem Same.check_key (same : u.Same v n) (hn : 4 ≤ n) {x : u.Occurrence} {y : v.Occurrence}
    (hx : u.g.route u.m u.col x.1 x.2 = u.v) (hy : v.g.route v.m v.col y.1 y.2 = v.v)
    (hs : u.q.stamp u.g u.m u.col x = v.q.stamp v.g v.m v.col y)
    (i : Fin (Fintype.card (u.CheckRow x))) (j : Fin (Fintype.card (v.CheckRow y)))
    (he : i.val = j.val) (t : Option (Fin P.b)) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
        (checkLinks u.g u.m P u.H.units u.i u.p.toPresentation u.v x hx (u.checkOrder x) (i, t)) =
      v.q.portKey P v.g v.m v.i v.p.toPresentation v.v
        (checkLinks v.g v.m P v.H.units v.i v.p.toPresentation v.v y hy (v.checkOrder y) (j, t)) := by
  rw [checker_key, checker_key, same.checkPtr_eq hn hx hy hs i j he]

private theorem rolePtr_eq {d w l : ℕ} (col : Bool) (tips : Fin 2 → Bool → Tip d w l)
    (loop : Fin 8 → Bool) {r s : History.Role P} (h : r = s)
    {q : r.Port} {t : s.Port} (he : HEq q t) :
    rolePtr col tips loop r q = rolePtr col tips loop s t := by
  subst s
  rw [eq_of_heq he]

theorem Same.match_key (same : u.Same v n) (hn : 4 ≤ n) {i : u.m.items} {j : v.m.items} {r t : Fin 6}
    (hu : u.g.party u.m u.col i r = u.v) (hv : v.g.party v.m v.col j t = v.v)
    (hk : u.q.atomKey u.g u.m u.col (.inr (.inl ⟨i, r⟩)) =
      v.q.atomKey v.g v.m v.col (.inr (.inl ⟨j, t⟩)))
    (q : (role u.g u.m P u.i i r).Port) (w : (role v.g v.m P v.i j t).Port) (he : HEq q w) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
        (matchLinks u.g u.m P u.H.units u.i u.p.toPresentation u.v i r hu q) =
      v.q.portKey P v.g v.m v.i v.p.toPresentation v.v
        (matchLinks v.g v.m P v.H.units v.i v.p.toPresentation v.v j t hv w) := by
  obtain ⟨hi, hj, ht, hl⟩ := same.gadget hn hu hv hk
  have loop : u.roleLoop i = v.roleLoop j := by
    funext a
    have h := (same.agree.restrict hn).identical (hl (sixPair a).1) (hl (sixPair a).2)
    rw [u.c.site.injective.eq_iff, v.c.site.injective.eq_iff] at h
    exact decide_eq_decide.mpr h
  rw [role_key, role_key, loop, ht, same.layout]
  exact rolePtr_eq _ _ _ (Prod.ext hi hj) he

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

/-! # Recovering the original local pattern by a reverse hop -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k n : ℕ} {B' : ℝ}
    (u : State S P a h z Δ D k B')

def oldTag (w : u.G.diagram.V) :=
  ((u.r (u.p.vertex w).1).2 (u.p.vertex w).2.1, (u.p.vertex w).2.2)

private theorem tag_value (w : u.G.diagram.V) :
    let t := u.H.units.place w
    u.oldTag w = ((u.env.extra t.1).1 (cellIndex _ t.2), 0) := by
  let r := u.G.units.place w
  rw [oldTag, u.p.vertex_eq]
  change ((u.r (u.p.host r.1)).2 (u.p.block r.2), 0) =
    ((u.r (u.p.host r.1)).2 (u.p.block ((splitCell a u.ha).symm
      (ancestor u.ha r.2, (cellIndex _).symm (cellIndex _ (suffix a r.2))))), 0)
  rw [Equiv.symm_apply_apply, show (ancestor u.ha r.2, suffix a r.2) = splitCell a u.ha r.2 from rfl,
    Equiv.symm_apply_apply]

variable {u} {v : State S P a h z Δ D k B'}

theorem related_occurrence {l : u.H.V × Cell (h - a)} {r : v.H.V × Cell (h - a)}
    (hu : u.g.route u.m u.col l.1 l.2 = u.v) (hv : v.g.route v.m v.col r.1 r.2 = v.v)
    (he : u.q.stamp u.g u.m u.col l = v.q.stamp v.g v.m v.col r) :
    Window.Related u.env v.env 1 l.1 r.1 ∧ l.2 = r.2 := by
  refine ⟨?_, (cellIndex _).injective (Prod.mk.inj he).2⟩
  have he₁ := u.q.recover_reverse u.g u.m u.col l.1 l.2
  have he₂ := v.q.recover_reverse v.g v.m v.col r.1 r.2
  let j := (u.q.stamp u.g u.m u.col l).1
  have h₁ : j.elim u.env.root (u.env.nav u.env.root) = l.1 := by
    exact (congrArg (fun v => u.q.recover v.1 j) hu.symm).trans he₁
  have h₂ : j.elim v.env.root (v.env.nav v.env.root) = r.1 := by
    change v.q.recover v.v.1 ((u.q.stamp u.g u.m u.col l).1) = _
    rw [he]
    exact (congrArg (fun w => v.q.recover w.1 (v.q.stamp v.g v.m v.col r).1) hv.symm).trans he₂
  rw [←h₁, ←h₂]
  cases j
  · exact Window.related_root.widen (by decide)
  · exact Window.related_root.next _

theorem Same.oldTag (e : u.Same v n) (hn : 4 ≤ n) {i : u.G.diagram.V} {j : v.G.diagram.V}
    (hu : u.H.anchor u.g u.m u.col (.inl i) = u.v)
    (hv : v.H.anchor v.g v.m v.col (.inl j) = v.v)
    (hk : u.q.atomKey u.g u.m u.col (.inl i) = v.q.atomKey v.g v.m v.col (.inl j)) :
    u.oldTag i = v.oldTag j := by
  obtain ⟨hr, hb⟩ := related_occurrence (l := u.H.units.place i) (r := v.H.units.place j)
    hu hv (congrArg Prod.fst hk)
  have h := (e.agree.records hr (by omega)).2.2
  rw [tag_value, tag_value, h, hb]

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

/-! # The dictionary tag of an individual atom in a wire-saving contraction -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
    (u : State S P a h z Δ D k B')

def checkTag (o : u.Occurrence) : B (S.e + 2) :=
  ⟨Fintype.card (u.CheckRow o), (u.check_size o).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))⟩

def kind : u.H.Atom u.g u.m → History.Kind S P (S.e + 2)
  | .inl v => .inl (u.oldTag v)
  | .inr (.inl ⟨i, j⟩) => .inr (.inl (u.i i, j))
  | .inr (.inr v) => .inr (.inr (u.checkTag v))

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

/-!
# The bit length inherited by a contracted occurrence
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring History History.Subround Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k : ℕ} {B' : ℝ} (u : State S P a h z Δ D k B') (o : B S.ℓ ≃ B S.ℓ)

local notation "c" => (S.e + 2)
local notation "J" => Receipt P u.H u.g u.m u.i u.v

def inherited := ∑ i : J, Kind.carried S P c o (u.kind i.val)

theorem inherited_le (mass : u.H.V × Cell (h - a) → ℝ) (hm : ∀ p, 0 ≤ mass p)
    (hc : ∀ v, 0 < u.G.diagram.arity v →
      (Dense.used (o (u.oldTag v).1).val : ℝ) ≤ mass (u.H.units.place v)) :
    (u.inherited o : ℝ) ≤ push (fun t => u.g.route u.m u.col t.1 t.2) mass u.v := by
  apply u.H.carried_size u.g u.m u.col u.v u.q.one mass hm
  rintro ⟨v | (j | q), hv⟩
  · exact hc v (u.H.receipts_live _ _ _ _ _ hv)
  · simp [kind, HostNet.previous]
  · simp [kind, HostNet.previous]

local notation "U" => Hidden u.g u.m P u.i u.v

/-- The decoded value is unchanged. Only the effective lengths of
live old tags are added to the local bookkeeping cost. -/
theorem stored {m e d s n l : ℕ} (p : Packed J U e (S.ℓ + Kind.width S P c) s n)
    (ha : ∀ i, p.tag i = Kind.names S P c o (u.kind i.val)) (ix : J ↪ B m) (f : U ↪ B e)
    (hl : Post.bookkeeping m e s n S.ℓ (Kind.width S P c) + u.inherited o ≤ l)
    (v : (Post.record d e n (.addr l)).obj) (hv : v.2.2 = Dense.encode l (p.encode ix f)) :
    Dense.unpack l v.2.2 = p.encode ix f ∧
    Dense.used (Post.order d e n l ((Post.record d e n (.addr l)).serial v)).val ≤
      (Post.headerFmt d e n).width + Post.bookkeeping m e s n S.ℓ (Kind.width S P c) + u.inherited o :=
  Post.stored_length S P o p ix f _ (funext ha) le_rfl hl v hv

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

/-! # Atom tags are invariant under local renaming of hosts -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k n : ℕ} {B' : ℝ}
    {u v : State S P a h z Δ D k B'}

theorem Same.kind (e : u.Same v n) (hn : 4 ≤ n)
    {i : u.H.Atom u.g u.m} {j : v.H.Atom v.g v.m}
    (hu : u.H.anchor u.g u.m u.col i = u.v) (hv : v.H.anchor v.g v.m v.col j = v.v)
    (hk : u.q.atomKey u.g u.m u.col i = v.q.atomKey v.g v.m v.col j) :
    u.kind i = v.kind j := by
  have hr := (Prod.mk.inj hk).2
  rcases i with i|⟨i, r⟩|i <;> rcases j with j|⟨j, t⟩|j <;>
    simp only [Navigation.role, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at hr
  · exact congrArg Sum.inl (e.oldTag hn hu hv hk)
  · obtain ⟨h₁, h₂, _⟩ := e.gadget hn hu hv hk
    exact congrArg (fun p => Sum.inr (Sum.inl p)) (Prod.ext h₁ h₂)
  · have he := e.checkCount hn hu hv (congrArg Prod.fst hk)
    exact congrArg (fun p => Sum.inr (Sum.inr p)) (show u.checkTag i = v.checkTag j from Fin.ext he)

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

/-! # Recovering old station links from their tag and stamp -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing History.Subround Navigation.Emission
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}

def Navigation.Emission.oldPointer {h b : ℕ} (S : Scheme F) (label : B S.ℓ × B S.k)
    (t : Stamp S.d h) (j : B S.e) : Bool × Navigation.SpanKey S.d S.e h b :=
  let A := S.decode label.1
  if A.peer label.2 j = none then (false, exterior t j)
  else (true, demand (t, j) (A.direction label.2 j))

namespace State

variable {a h z Δ D k n : ℕ} {B' : ℝ} (u : State S P a h z Δ D k B')

private theorem origin_key (w : u.G.diagram.V) (j : B S.e)
    {t : PortMap.Port u.g u.m P u.H.units u.i u.p.toPresentation u.v}
    (ht : u.p.Origin a u.ha u.g u.m u.i u.v w j t) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v t =
      oldPointer S (u.oldTag w) (u.q.stamp u.g u.m u.col (u.H.units.place w)) j := by
  have peer : (S.decode (u.oldTag w).1).peer (u.oldTag w).2 j = none ↔
      S.peer u.r (u.p.vertex w, j) = none := by simp [oldTag, Scheme.peer, Scheme.pattern]
  unfold oldPointer
  cases ht with
  | outside q hq he =>
    have h := q.property.2
    rw [hq] at h
    rw [if_pos (peer.mpr h)]
    erw [u.q.portKey_exterior P u.g u.m u.i u.p.toPresentation u.v q he, hq]
    rfl
  | inside e t he hs =>
    have h : S.peer u.r (u.p.vertex w, j) ≠ none := by
      rw [← he]
      unfold Scheme.Posting.span Scheme.peer
      rw [u.p.link]
      simp
    have d : (S.decode (u.oldTag w).1).direction (u.oldTag w).2 j = t := by
      change S.direction u.r (u.p.vertex w, j) = t
      rw [← he]
      exact u.p.dir e t
    have entry : u.q.stub e t = j := congrArg Prod.snd he
    rw [if_neg (mt peer.mp h), d]
    erw [u.q.portKey_demand P u.g u.m u.i u.p.toPresentation u.v e t hs]
    change (true, demand (u.q.stamp u.g u.m u.col (Scheme.side u.H e t, u.H.ix e), u.q.stub e t) t) = _
    erw [entry, u.p.station_place a u.ha w he]

theorem oldMap_key (w : u.G.diagram.V)
    (hw : u.H.anchor u.g u.m u.col (.inl w) = u.v) (j : B S.e)
    (hj : 0 < S.width u.r (u.p.vertex w, j)) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
      ((u.p.oldMap a u.ha u.g u.m u.i u.v w hw u.hz).slot j hj) =
      oldPointer S (u.oldTag w) (u.q.stamp u.g u.m u.col (u.H.units.place w)) j :=
  u.origin_key w j (u.p.station_origin a u.ha u.g u.m u.i u.v w hw j hj)

variable {u} {v : State S P a h z Δ D k B'}

theorem Same.oldMap_key (e : u.Same v n) (hn : 4 ≤ n) {i : u.G.diagram.V} {j : v.G.diagram.V}
    (hu : u.H.anchor u.g u.m u.col (.inl i) = u.v)
    (hv : v.H.anchor v.g v.m v.col (.inl j) = v.v)
    (hk : u.q.atomKey u.g u.m u.col (.inl i) = v.q.atomKey v.g v.m v.col (.inl j))
    (s : B S.e) (hi : 0 < S.width u.r (u.p.vertex i, s)) (hj : 0 < S.width v.r (v.p.vertex j, s)) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v
      ((u.p.oldMap a u.ha u.g u.m u.i u.v i hu u.hz).slot s hi) =
    v.q.portKey P v.g v.m v.i v.p.toPresentation v.v
      ((v.p.oldMap a v.ha v.g v.m v.i v.v j hv v.hz).slot s hj) := by
  have hs : u.q.stamp u.g u.m u.col (u.H.units.place i) =
      v.q.stamp v.g v.m v.col (v.H.units.place j) := congrArg Prod.fst hk
  rw [u.oldMap_key, v.oldMap_key, e.oldTag hn hu hv hk, hs]

end State
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Identifying the predecessor of an exterior span -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing Window

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B')

abbrev borderKey (i : u.p.toPresentation.BorderSpan) :=
  Navigation.faceKey P u.H u.g u.m u.i u.p.toPresentation u.q (.inl i)

abbrev relativePointer (i : u.p.toPresentation.BorderSpan) :=
  (u.q.stamp u.g u.m u.col (u.H.units.place i.val.1), i.val.2)

abbrev predecessor (i : u.p.toPresentation.BorderSpan) :=
  ((u.relativePointer i).1.1, (u.p.vertex i.val.1).2.1, i.val.2)

private theorem group_node (p : List (B S.d)) : (u.env.node p).2 = u.v.1.2 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact ih

variable {u} {v : State S P a h z Δ D k B'} {n : ℕ}
  {i : u.p.toPresentation.BorderSpan} {j : v.p.toPresentation.BorderSpan}

theorem relativePointer_eq (he : u.borderKey i = v.borderKey j) :
    u.relativePointer i = v.relativePointer j := by
  obtain ⟨hk, hs⟩ := Prod.mk.inj (Sum.inl.inj he)
  exact Prod.ext (congrArg (fun x => x.1.1) hk) hs

theorem Same.exterior (e : u.Same v n) (hn : 4 ≤ n)
    (hu : u.H.anchor u.g u.m u.col (.inl i.val.1) = u.v)
    (hv : v.H.anchor v.g v.m v.col (.inl j.val.1) = v.v) (he : u.borderKey i = v.borderKey j) :
    u.p.toPresentation.borderWidth i = v.p.toPresentation.borderWidth j ∧
      S.direction u.r (u.p.vertex i.val.1, i.val.2) = S.direction v.r (v.p.vertex j.val.1, j.val.2) := by
  obtain ⟨hk, hs⟩ := Prod.mk.inj (Sum.inl.inj he)
  have ht := e.oldTag hn hu hv (congrArg Prod.fst hk)
  exact ⟨congrArg₂ (fun (t : B S.ℓ × B S.k) s => (S.decode t.1).width t.2 s) ht hs,
    congrArg₂ (fun (t : B S.ℓ × B S.k) s => (S.decode t.1).direction t.2 s) ht hs⟩

variable (hu : u.H.anchor u.g u.m u.col (.inl i.val.1) = u.v)
  (hv : v.H.anchor v.g v.m v.col (.inl j.val.1) = v.v) (he : u.borderKey i = v.borderKey j)
include hu hv he

/-- Equal relative pointers translate to equal absolute pointers when
the group and the block numbering agree. -/
theorem predecessor_eq (hg : u.v.1.2 = v.v.1.2) (hb : u.p.block = v.p.block) :
    u.predecessor i = v.predecessor j := by
  obtain ⟨hk, hs⟩ := Prod.mk.inj (relativePointer_eq he)
  obtain ⟨⟨p, _, hp, hp'⟩, ht⟩ := related_occurrence hu hv hk
  have ha : (u.H.units.place i.val.1).1.2 = (v.H.units.place j.val.1).1.2 :=
    (congrArg Prod.snd hp).symm.trans ((u.group_node p).trans
      (hg.trans ((v.group_node p).symm.trans (congrArg Prod.snd hp'))))
  have hc : (u.G.units.place i.val.1).2 = (v.G.units.place j.val.1).2 :=
    (splitCell a u.ha).injective (Prod.ext ha ht)
  have hh := congrArg Prod.fst hk
  refine Prod.ext hh (Prod.ext ?_ hs)
  change (u.p.vertex i.val.1).2.1 = (v.p.vertex j.val.1).2.1
  rw [u.p.vertex_eq, v.p.vertex_eq, hb, hc]

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Assembly.Hold -/

section
/-!
# Gathering pointers for packed intervals

Each record gives an inclusive start, exclusive end, and translation
modulo the address space. Empty or reversed intervals are inactive.
After sorting the starts, all queries run a parallel binary search.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Intervals
open Coloring
noncomputable section
variable {h j k : ℕ}

abbrev span (k : ℕ) := Format.pair (.addr k) (.pair (.addr k) (.addr k))

def contains (v : (span k).obj) (b : B k) : Prop := v.1 ≤ b ∧ b < v.2.1

def key (v : (span k).obj) : B k := if v.1 < v.2.1 then v.1 else ⊤

def get (q pad : B k) (v : (span k).obj) : B k :=
  if q < v.1 then pad else if q < v.2.1 then q + v.2.2 else pad

def jump (d : ℕ) (i : B h) : B h :=
  if e : i.val + 2 ^ d < 2 ^ h then ⟨i.val + 2 ^ d, e⟩ else i

def seek (a : B h → B k) (q : B k) : ℕ → B h → B h
  | 0, i => i
  | d + 1, i => seek a q d (if q < a (jump d i) then i else jump d i)

private theorem seek_ok (a : B h → B k) (ha : Monotone a) (q : B k) (i : B h) (hi : a i ≤ q)
    (hb : ∀ t, a t ≤ q → t ≤ i) (d : ℕ) (l : B h) (hl : l ≤ i) (hu : i.val < l.val + 2 ^ d) :
    seek a q d l = i := by
  induction d generalizing l with
  | zero =>
    change l.val ≤ i.val at hl
    change l = i
    exact Fin.ext (by rw [pow_zero] at hu; omega)
  | succ d ih =>
    rw [seek]
    by_cases hlow : i.val < l.val + 2 ^ d
    · by_cases hj : l.val + 2 ^ d < 2 ^ h
      · have e : q < a (jump d l) := lt_of_not_ge fun h => by
          have := hb _ h
          simp only [jump, dif_pos hj, Fin.le_def] at this
          omega
        rw [if_pos e]
        exact ih l hl hlow
      · simpa [jump, hj] using ih l hl hlow
    · have hj : l.val + 2 ^ d < 2 ^ h := (le_of_not_gt hlow).trans_lt i.isLt
      have hj' : jump d l ≤ i := by simpa [jump, hj, Fin.le_def] using le_of_not_gt hlow
      rw [if_neg ((ha hj').trans hi).not_gt]
      refine ih _ hj' ?_
      rw [pow_succ] at hu
      simp only [jump, dif_pos hj]
      omega

def order (x : B h → (span k).obj) : Equiv.Perm (B h) :=
  permutation (key ∘ x) (fun _ => true)

def packed (q : B h → B k) (pad : B k) (x : B h → (span k).obj) : B h → B k :=
  let y := x ∘ order x
  fun b => get (q b) pad (y (seek (key ∘ y) (q b) h 0))

private theorem packed_at (q : B h → B k) (pad : B k) (x : B h → (span k).obj)
    (b i : B h) (hc : contains (x i) (q b))
    (unique : ∀ u, (x i).1 ≤ (x u).1 → (x u).1 ≤ q b → (x u).1 < (x u).2.1 → x u = x i) :
    packed q pad x b = q b + (x i).2.2 := by
  let y := x ∘ order x
  let a := key ∘ y
  have ha : Monotone a := fun _ _ h => rankAt_le (key ∘ x) _ _ h
  let s := Finset.univ.filter fun t => a t ≤ q b
  let i' := (order x).symm i
  have hei : a i' = (x i).1 := by simp [a, y, key, i', lt_of_le_of_lt hc.1 hc.2]
  have hi : i' ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hei.le.trans hc.1⟩
  let m := s.max' ⟨_, hi⟩
  have hm : a m ≤ q b := (Finset.mem_filter.mp (s.max'_mem _)).2
  have hmax (t : B h) (h : a t ≤ q b) : t ≤ m :=
    s.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have he : seek a (q b) h 0 = m := seek_ok a ha _ m hm hmax h 0 (Fin.zero_le _) (by simp)
  have hvalid : (y m).1 < (y m).2.1 := by
    by_contra h
    have e : a m = ⊤ := if_neg h
    exact (hc.2.trans_le le_top).not_ge (e ▸ hm)
  have e : a m = (y m).1 := if_pos hvalid
  have eq : y m = x i :=
    unique _ (hei.ge.trans ((ha (s.le_max' _ hi)).trans_eq e)) (e.ge.trans hm) hvalid
  change get (q b) pad (y (seek a (q b) h 0)) = _
  rw [he, eq, get, if_neg hc.1.not_gt, if_pos hc.2]

def extend {j t : ℕ} (h : j ≤ t) : B j → B t := Fin.castLE (Nat.pow_le_pow_right (by decide) h)

def shrink (j : ℕ) (i : B h) : B j := ⟨i.val % 2 ^ j, Nat.mod_lt _ (by positivity)⟩

@[simp] theorem shrink_extend {t : ℕ} (h : j ≤ t) (a : B j) : shrink j (extend h a) = a :=
  Fin.ext (Nat.mod_eq_of_lt a.isLt)

def eval (query : B h → B k) (pad : B k) (x : B j → (span k).obj) (b : B h) : B k :=
  packed (query ∘ shrink h) pad (x ∘ shrink j) (extend (le_max_right j h) b)

theorem eval_at (query : B h → B k) (pad : B k) (x : B j → (span k).obj) (b : B h) (i : B j)
    (hc : contains (x i) (query b))
    (hu : ∀ u v, contains (x i) v → contains (x u) v → x u = x i) :
    eval query pad x b = query b + (x i).2.2 := by
  have he := packed_at (query ∘ shrink h) pad (x ∘ shrink j)
    (extend (le_max_right j h) b) (extend (le_max_left j h) i)
  simp only [Function.comp_apply, shrink_extend] at he
  exact he hc (fun u h₁ h₂ h₃ => hu _ _ ⟨h₁, h₂.trans_lt hc.2⟩ ⟨le_rfl, h₃⟩)

theorem eval_pad (query : B h → B k) (pad : B k) (x : B j → (span k).obj) (b : B h)
    (hc : ∀ i, ¬ contains (x i) (query b)) : eval query pad x b = pad := by
  have hg (i) : get (query b) pad (x i) = pad := by
    by_cases hi : query b < (x i).1
    · exact if_pos hi
    · rw [get, if_neg hi, if_neg (fun h => hc i ⟨le_of_not_gt hi, h⟩)]
  simp only [eval, packed, Function.comp_apply, shrink_extend, hg]

end
end OAI.LinearAlgebra.MatrixExponent.Assembly.Intervals
end

/-!
# Carrying a public tape across the entire computation

Some protocols transport the physical payload only at termination.
Compose the control kernels first, and add a *single* identity on
the public tape. Its cost is independent of the number of stages.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

universe v
variable {F : Type} [Field F] {x y : Wire}
  {X Y : Snapshot.{v} F x y} {u s : ℕ} {L : Set (Table F)}

def Snapshot.hold (X : Snapshot.{v} F x y) (D : Format) (f : Val x → Val y → D.obj) :
    Snapshot.{v} F x y where
  state := X.state
  eval := X.eval
  port := X.port.pair D
  encode i a b := (X.encode i a b, f a b)

abbrev Snapshot.public (X : Snapshot.{v} F x y) : Snapshot.{v} F x y :=
  X.hold (.wire (.pair x y)) (fun a b => (a, b))

theorem Transforms.hold (h : Transforms F u L X Y s) (hu : 3 ≤ u) (D : Format)
    (f : Val x → Val y → D.obj) :
    Transforms F u L (X.hold D f) (Y.hold D f) (s + 4 * D.width) := by
  obtain ⟨k, hk, he⟩ := h
  have hid := Map.circuit (L := L) hu (Circuit.id F D)
  refine ⟨_, hk.par hid, fun i => ?_⟩
  change X.state at i
  obtain ⟨I, _, q, c, hq, hs⟩ := he i
  refine ⟨I, inferInstance, q, c, hq, ?_⟩
  rintro a b ⟨t, v⟩
  change k (X.encode i a b) t * (if f a b = v then 1 else 0) =
    ∑ j, @ite F ((Y.encode (q j) a b, f a b) = (t, v)) (Classical.propDecidable _) (c j) 0
  rw [hs]
  by_cases h : f a b = v <;> simp [h, Prod.mk.injEq]

/-- There is no extra identity charge at each step of the iteration. -/
theorem Transforms.stages (X : ℕ → Snapshot.{v} F x y) (cost : ℕ → ℕ)
    (j : ℕ) (hj : 0 < j)
    (steps : ∀ i < j, Transforms F u L (X i) (X (i + 1)) (cost i)) :
    Transforms F u L (X 0) (X j) (∑ i ∈ Finset.range j, cost i) := by
  induction j, hj using Nat.le_induction with
  | base => simpa using steps 0 (by decide)
  | succ j hj ih =>
    rw [Finset.sum_range_succ]
    exact (ih fun i hi => steps i (Nat.lt_succ_of_lt hi)).comp (steps j (by omega))

theorem Finishes.widen (h : Finishes F u L X s) {v : ℕ} {T : Set (Table F)}
    (hu : u ≤ v) (hL : L ⊆ T) : Finishes F v T X s :=
  let ⟨f, hf, he⟩ := h
  ⟨f, hf.widen hu hL, he⟩

theorem Snapshot.public_start (X : Snapshot.{v} F x y) (i : X.state)
    (c : X.port.obj) (hc : ∀ a b, X.encode i a b = c) (hu : 3 ≤ u) :
    Map F u L (.wire (.pair x y)) X.public.port (fun z => X.public.encode i z.1 z.2)
      (4 * (wd x + wd y + 34 * X.public.port.width)) := by
  have h : Install.Depends (X.public.port.code ∘ (fun z => X.public.encode i z.1 z.2) ∘
      (bits (.pair x y)).symm) 1 := by
    rintro (j|j)
    · refine ⟨∅, by simp, fun a b _ => ?_⟩
      change X.port.code (X.encode i _ _) j = X.port.code (X.encode i _ _) j
      rw [hc, hc]
    · refine ⟨{j}, by simp, fun a b he => ?_⟩
      change bits (.pair x y) ((bits (.pair x y)).symm a) j = bits (.pair x y) ((bits (.pair x y)).symm b) j
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact he _ (by simp)
  apply Map.circuit hu
  have hk := h.bnet F
  rw [card_slots] at hk
  exact hk

theorem Transforms.public_end (h : Transforms F u L X Y s) {m : ℕ} (hu : 3 ≤ u)
    (stop : Finishes F u L Y.public m) (i : X.state) (c : X.port.obj)
    (hc : ∀ a b, X.encode i a b = c) :
    ∃ n ≤ 150 * (X.port.width + wd x + wd y) + s + m, Wide F u L x y (X.eval i) n := by
  have held := h.hold hu (.wire (.pair x y)) fun a b => (a, b)
  obtain ⟨n, hn, hnet⟩ := Finishes.start (X := X.public) hu i (X.public_start i c hc hu) (held.finish stop)
  refine ⟨n, hn.trans ?_, hnet⟩
  change 4 * (wd x + wd y + 34 * (X.port.pair (.wire (.pair x y))).width) +
    (s + 4 * (Format.wire (.pair x y)).width + m) + 4 * wd y ≤ _
  rw [Format.width_pair]
  rw [show (Format.wire (.pair x y)).width = wd x + wd y from card_slots (.pair x y)]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

section
/-! Parallel binary search on a vector of sorted addresses. -/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Intervals
open Coloring
noncomputable section
variable (F : Type) [Field F] {h k t : ℕ}

theorem cheap_compare (hk : k ≤ t) :
    Cheap F 0 t (.pair (.addr k) (.addr k)) .bit (fun z => decide (z.1 < z.2)) 3 := by
  refine ⟨_, numeric_lt F k, ?_⟩
  simp only [Format.width_pair, Format.width_addr]
  rw [Format.width_bit]
  ring_nf
  omega

abbrev Col (h k : ℕ) := Format.vec h (.addr k)

theorem vec_bound (h : ℕ) {A : Format} (hw : A.width ≤ 100 + t) :
    (Format.vec h A).width ≤ 2 ^ h * (100 + t) ^ 1 := by
  rw [Format.width_vec, pow_one]
  exact Nat.mul_le_mul_left _ hw

private theorem col_bound (h : ℕ) (hk : k ≤ t) : (Col h k).width ≤ 2 ^ h * (100 + t) ^ 1 :=
  vec_bound _ (by rw [Format.width_addr]; omega)

private abbrev State (h k : ℕ) := Format.pair (Col h k) (Col h h)

private def step (q : B h → B k) (d : ℕ) (x : (State h k).obj) : (State h k).obj :=
  (x.1, fun i => if q i < x.1 (jump d (x.2 i)) then x.2 i else jump d (x.2 i))

private def steps (q : B h → B k) (d : ℕ) (x : (State h k).obj) : (State h k).obj :=
  (x.1, fun i => seek x.1 (q i) d (x.2 i))

private theorem cheap_step (q : B h → B k) (d : ℕ) (hk : h + k ≤ t) :
    Cheap F h t (State h k) (State h k) (step q d) 20 := by
  have hl : (State h k).width ≤ 2 ^ h * (100 + t) ^ 1 := by
    simp only [State, Col, Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have ha : k ≤ t := by omega
  have hb : h ≤ t := by omega
  have x := Cheap.id F hl
  have trial := ((Cheap.const F hl (col_bound h hb) (jump d)).pair x.snd).comp
    (Cheap.lookup F h t (.addr h) hb (by simp [hb]))
  have val := (x.fst.pair trial).comp (Cheap.lookup F h t (.addr k) hb (by simp [ha]))
  have query := Cheap.const F hl (col_bound h ha) q
  have lt := (query.pair val).zip.comp (Cheap.map _ fun _ : B h => cheap_compare F ha)
  have sel := ((x.snd.pair trial).zip.pair lt).zip.comp
    (Cheap.map _ fun _ : B h => (cheap_select F h).widen hb)
  convert (x.fst.pair sel).mono (d := 20) (by decide) using 1
  funext x
  apply Prod.ext
  · rfl
  · funext i
    by_cases he : q i < x.1 (jump d (x.2 i)) <;> simp [step, he]

private theorem cheap_steps (q : B h → B k) (hk : h + k ≤ t) :
    Cheap F h t (State h k) (State h k) (steps q h) 21 := by
  let A := State h k
  let C := 2 ^ h * (100 + t) ^ 20
  have run (d) : Circuit F A A (steps q d) (A.width + d * C) := by
    induction d with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero]
      exact Circuit.id F A
    | succ d ih =>
      obtain ⟨m, h₁, h₂⟩ := cheap_step F q d hk
      have he : steps q (d + 1) = steps q d ∘ step q d := rfl
      rw [he, Nat.succ_mul]
      exact (h₁.comp ih).mono (by omega)
  obtain ⟨m, _, hm⟩ := cheap_step F q 0 hk
  refine ⟨_, run h, ?_⟩
  rw [pow_succ, ← mul_assoc (2 ^ h)]
  have ht := Nat.mul_le_mul_right C (show h ≤ t by omega)
  change A.width + A.width + (A.width + h * C) ≤ C * (100 + t)
  rw [mul_add, mul_comm C 100, mul_comm C t]
  change A.width + A.width + m ≤ C at hm
  omega

theorem cheap_seek (q : B h → B k) (hk : h + k ≤ t) :
    Cheap F h t (Col h k) (Perm h) (fun a b => seek a (q b) h 0) 23 := by
  have hb := col_bound h (show k ≤ t by omega)
  have hz := Cheap.const F hb (col_bound h (show h ≤ t by omega)) (fun _ => 0)
  exact (((Cheap.id F hb).pair hz).comp (cheap_steps F q hk)).snd

end
end OAI.LinearAlgebra.MatrixExponent.Assembly.Intervals
end

/-!
# Computing the status masks for a frozen core

Read the status of each neighbor once, then duplicate the short
mask at each block. The label serialization only permutes bits.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
open Coloring

variable {F : Type} [Field F] (S : Scheme F)

private theorem serial_bits (A : Format) :
    ∃ e : (Format.addr A.width).pins → A.pins,
      ∀ x i, (Format.addr A.width).code (A.serial x) i = A.code x (e i) := by
  have h (k : slots (word A.width) ≃ A.pins) :
      ∃ e : (Format.addr A.width).pins → A.pins,
        ∀ x i, (Format.addr A.width).code
          (((A.code.trans (k.symm.arrowCongr (.refl _))).trans (Format.addr A.width).code.symm) x) i =
            A.code x (e i) := by
    refine ⟨k, fun x i => ?_⟩
    rw [Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  exact h _

abbrev cutInput := S.format.pair (.vec S.m .bit)
private abbrev query := Format.pair (.vec S.m .bit) (.vec S.d (Perm S.m))
private abbrev statuses := Format.vec S.m (.vec S.d .bit)

private def labels (x : S.cutInput.obj) : (query S).obj :=
  (x.2, fun j i => (x.1 i).1 j)

private def emit (x : (S.cutInput.pair (statuses S)).obj) : S.cut.format.obj :=
  fun v => ((x.1.1 v).1, fun i => S.cutCode.serial ((x.1.1 v).2 i, x.1.2 v, x.2 v))

private theorem emit_net :
    Circuit F (S.cutInput.pair (statuses S)) S.cut.format (emit S)
      ((S.cutInput.pair (statuses S)).width + 2 * S.cut.format.width) := by
  obtain ⟨k, hk⟩ := serial_bits S.cutCode
  let pins (i : B S.m) (j : B S.h) : S.cutCode.pins → (S.cutInput.pair (statuses S)).pins
    | .inl a => .inl (.inl (i, .inr (j, a)))
    | .inr (.inl a) => .inl (.inr (i, a))
    | .inr (.inr a) => .inr (i, a)
  let read : S.cut.format.pins → (S.cutInput.pair (statuses S)).pins
    | (i, .inl j) => .inl (.inl (i, .inl j))
    | (i, .inr (j, a)) => pins i j (k a)
  refine Circuit.project read ?_
  rintro x ⟨i, j|⟨j, a⟩⟩
  · rfl
  · refine (hk ((x.1.1 i).2 j, x.1.2 i, x.2 i) a).trans ?_
    change _ = (S.cutInput.pair (statuses S)).code x (pins i j (k a))
    rcases k a with a | (a|a) <;> rfl

def cutCost := 4 * (10 * S.cutInput.width + 2 * S.cut.format.width + 3 * 2 ^ S.m * (100 + (S.m + 2 ^ S.d)) ^ 12)

theorem map_remove {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) :
    Map F u L S.cutInput S.cut.format (fun x => S.remove x.1 x.2) S.cutCost := by
  have a : Circuit F S.cutInput (query S) (labels S) (S.cutInput.width + 2 * (query S).width) :=
    Circuit.project (Sum.elim Sum.inr (fun z => Sum.inl (z.2.1, .inl (z.1, z.2.2))))
      (by rintro _ (i|j) <;> rfl)
  obtain ⟨m, h, hb⟩ := Cheap.neighbors F .bit S.m (S.m + 2 ^ S.d) S.d (Nat.le_add_right _ _)
    (Format.width_bit.le.trans ((Nat.two_pow_pos S.d).trans_le (Nat.le_add_left _ _))) (Nat.le_add_left _ _)
  let x := Circuit.id F S.cutInput
  have out := (x.pair (a.comp h)).comp (S.emit_net)
  simp only [Function.comp_def, id_eq] at out
  refine (Map.circuit hu out).mono ?_
  change (query S).width + (statuses S).width + m ≤ _ at hb
  rw [Format.width_pair S.cutInput (statuses S)]
  unfold cutCost
  rw [mul_assoc 3]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

/-!
# Deterministic grouping and coloring

The chosen mixer minimizes the number of splits. The affine coloring
maximizes the number of matched units for this grouping. Unused
host positions have score zero.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Packing Coloring Finset
open scoped Classical

variable {X : Type} [Fintype X] {b k d : ℕ}

def ballots (f : X ↪ B b) (s : B k → X → B d) (i : B k) (j : B b) :=
  Function.extend f (s i) (fun _ => 0) j

theorem ballots_total (f : X ↪ B b) (s : B k → X → B d) (i : B k) :
    (∑ j, (ballots f s i j).val) = ∑ x, (s i x).val := by
  rw [← sum_subset (subset_univ (univ.map f)), sum_map]
  · simp [ballots, f.injective.extend_apply]
  · intro z _ hz
    have h : z ∉ Set.range f := by simpa using hz
    simp only [ballots, Function.extend_apply' _ _ _ h, Fin.val_zero]

def splitScore (N : X → Finset X) (delay : X → X → ℕ) (l : X → Cell k → ℝ)
    (i : B k) (x : X) : B k := ⟨splits N delay l i x, splits_le _ _ _ _ _⟩

theorem elected_best (N : X → Finset X) (delay : X → X → ℕ) (l : X → Cell k → ℝ)
    (f : X ↪ B b) :
    best N delay l (elect ⊥ (ballots f (splitScore N delay l))) := by
  intro q
  simpa only [ballots_total, splitScore] using elect_min (ballots f (splitScore N delay l)) q

def colorIndex (k : ℕ) : B (k + 1) ≃ Color k :=
  Fintype.equivOfCardEq (by simp [Color, Cell, pow_succ])

namespace Scheme.Posting

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u h : ℕ}
  {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u) (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)

def colorScore (c : B (h - a + 1)) (v : G.V × Cell a) : B (h - a + S.e + 1) :=
  let row := Match.rows (p.records a ha g (colorIndex _ c) v)
  ⟨(univ.filter fun i => row.control.1 i).card, by
    refine (card_filter_le _ _).trans_lt ?_
    rw [card_univ, Fintype.card_fin, pow_succ]
    have : 0 < (2 : ℕ) ^ (h - a + S.e) := by positivity
    omega⟩

def color (f : G.V × Cell a ↪ B b) :=
  colorIndex (h - a) (elect ⊤ (ballots f (p.colorScore a ha g)))

theorem score_optimal (f : G.V × Cell a ↪ B b) (c : Color (h - a)) :
    p.score a ha g c ≤ p.score a ha g (p.color a ha g f) := by
  have he := elect_max (ballots f (p.colorScore a ha g)) ((colorIndex (h - a)).symm c)
  rw [ballots_total, ballots_total] at he
  change p.score a ha g ((colorIndex (h - a)) ((colorIndex (h - a)).symm c)) ≤ _ at he
  rw [Equiv.apply_symm_apply] at he
  exact he

theorem elected_matching (f : G.V × Cell a ↪ B b) (σ : ℝ) (hB : 0 < B')
    (bounds : G.Bounded Δ D B') (hbins : 256 * (coreBins Δ + 1) ≤ 2 ^ k)
    (slack : (2 : ℝ) ^ k * B' * (Fintype.card G.V * 2 ^ a : ℕ) ≤ σ) :
    ∃ m : Matchings a ha g, m.color = p.color a ha g f ∧ p.Controls hu a ha g m ∧
      (G.X : ℝ) / 4 - (L.Z + σ) ≤ u * (m.count : ℝ) := by
  obtain ⟨m, hm, hc⟩ := p.matching hu a ha g σ hB bounds hbins slack
  obtain ⟨t, ht, ctl⟩ := p.all_colors hu a ha g (p.color a ha g f)
  refine ⟨t, ht, ctl, hc.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  rw [Nat.cast_le, ← p.match_score hu a ha g m hm, ← p.match_score hu a ha g t ctl, ht]
  exact p.score_optimal a ha g f _

end Scheme.Posting
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! The bucket ordinal is the occurrence rank in the vector of dyadic levels. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.PackRank

open Coloring
variable {h k V l : ℕ}

def code (x : B k) : B k :=
  ⟨Nat.clog 2 x.val, (Nat.clog_le_of_le_pow x.isLt.le).trans_lt Nat.lt_two_pow_self⟩

def assign (x : B h → B k) (i : B h) := (code (x i), groupRank (code ∘ x) i)

private theorem ranked {n : ℕ} (z : B h → Fin n) (i : B h) :
    ((Fintype.orderIsoFinOfCardEq {u // z u = z i} rfl).symm ⟨i, rfl⟩).val =
      Control.rank z i := by
  let S := {u // z u = z i}
  let f (x : S) : Fin (Fintype.card S) := ⟨Control.rank z x.val, by
    rw [show Fintype.card S = Control.histogram z (z i) none by
      unfold S; rw [Fintype.card_subtype, Control.histogram_none]]
    exact (Control.rank_lt z x.val).trans_eq (congrArg (fun w => Control.histogram z w none) x.2)⟩
  have hf : StrictMono f := fun u v h => Control.rank_mono z (u.2.trans v.2.symm) h
  let e := Fintype.orderIsoFinOfCardEq S rfl
  have he := congrFun (hf.comp e.strictMono).eq_id (e.symm ⟨i, rfl⟩)
  simp only [Function.comp_apply, OrderIso.apply_symm_apply, id_eq] at he
  exact (congrArg Fin.val he).symm

theorem correct (p : Payload h V l) (x : B h → B k) (hx : ∀ i, (x i).val = p.length i)
    (i : B h) :
    (assign x i).1.val = (p.seat.write i).1.val ∧
      (assign x i).2.val = (p.seat.write i).2.val := by
  let z (j : B h) := (p.seat.write j).1
  have hz (j : B h) : (code (x j)).val = (z j).val := by
    change Nat.clog 2 (x j).val = Nat.clog 2 (max 1 (p.length j))
    rw [hx]
    rcases le_total 1 (p.length j) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, Nat.clog_of_right_le_one h, Nat.clog_of_right_le_one le_rfl]
  refine ⟨hz i, ?_⟩
  change (groupRank (code ∘ x) i).val =
    ((Fintype.orderIsoFinOfCardEq {u // z u = z i} rfl).symm ⟨i, rfl⟩).val
  rw [ranked, groupRank_val, Control.rank, Control.rank, Control.histogram_some, Control.histogram_some]
  congr 1
  ext j
  simp [Fin.ext_iff, hz]

end OAI.LinearAlgebra.MatrixExponent.Assembly.PackRank
end

/-! Near-linear circuit for assigning the ordered slots of a payload bank. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.PackRank
open Coloring

variable {k : ℕ}

private def scan (x : B k) : ℕ → B k
  | 0 => 0
  | m + 1 => if h : m < k then
      if 2 ^ m < x.val then ⟨m + 1, (Nat.succ_le_of_lt h).trans_lt Nat.lt_two_pow_self⟩ else scan x m
    else scan x m

private theorem scan_eq (x : B k) (n : ℕ) (hn : n ≤ k) (hx : x.val ≤ 2 ^ n) :
    (scan x n).val = Nat.clog 2 x.val := by
  have h := Nat.clog_le_of_le_pow hx
  induction n with
  | zero => simp only [scan, Fin.val_zero]; omega
  | succ m ih =>
    rw [scan, dif_pos (by omega)]
    by_cases hm : 2 ^ m < x.val
    · rw [if_pos hm]
      have := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hm
      change m + 1 = _
      omega
    · rw [if_neg hm]
      exact ih (by omega) (le_of_not_gt hm) (Nat.clog_le_of_le_pow (le_of_not_gt hm))

variable (F : Type) [Field F]

private abbrev Cell (k : ℕ) := Format.pair (.addr k) (.addr k)

private theorem step (key level : B k) : Cheap F 0 k (Cell k) (Cell k)
    (fun y => (y.1, if key < y.1 then level else y.2)) 12 := by
  have hi : (Cell k).width ≤ 2 ^ 0 * (100 + k) ^ 2 := by simp [Cell]; ring_nf; omega
  have hw : (Format.addr k).width ≤ 2 ^ 0 * (100 + k) ^ 2 := by simp; ring_nf; omega
  have x := Cheap.id F hi
  have lt := ((Cheap.const F hi hw key).pair x.fst).comp (Intervals.cheap_compare F le_rfl)
  have sel := (((Cheap.const F hi hw level).pair x.snd).pair lt).comp (cheap_select F k)
  convert (x.fst.pair sel).mono (d := 12) (by decide) using 1
  funext y
  by_cases h : key < y.1 <;> simp [h]

theorem cheap_code (k : ℕ) : Cheap F 0 k (.addr k) (.addr k) code 16 := by
  let C := 2 ^ 0 * (100 + k) ^ 12
  have hw : (Format.addr k).width ≤ 2 ^ 0 * (100 + k) ^ 1 := by simp
  have net (n : ℕ) (hn : n ≤ k) :
      Circuit F (.addr k) (Cell k) (fun x => (x, scan x n)) ((n + 1) * C) := by
    induction n with
    | zero =>
      obtain ⟨m, hm, hb⟩ := ((Cheap.id F hw).pair (Cheap.const F hw hw 0)).mono (d := 12) (by decide)
      change Circuit F (.addr k) (Cell k) (fun x => (x, 0)) (1 * C)
      exact hm.mono (by unfold C; omega)
    | succ n ih =>
      have hh : n < k := hn
      let a : B k := ⟨2 ^ n, Nat.pow_lt_pow_right (by decide) hh⟩
      let b : B k := ⟨n + 1, hn.trans_lt Nat.lt_two_pow_self⟩
      obtain ⟨m, hm, hb⟩ := step F a b
      have he : (fun x : B k => (x, scan x (n + 1))) =
          (fun y : (Cell k).obj => (y.1, if a < y.1 then b else y.2)) ∘ (fun x => (x, scan x n)) := by
        funext x
        rw [scan, dif_pos hh]
        rfl
      rw [he, Nat.succ_mul]
      exact ((ih hh.le).comp hm).mono (Nat.add_le_add_left (by unfold C; omega) _)
  have he : (fun x : B k => (x, scan x k)) = fun x => (x, code x) :=
    funext fun x => Prod.ext rfl (Fin.ext (scan_eq x k le_rfl x.isLt.le))
  have hn := net k le_rfl
  rw [he] at hn
  have hc : Cheap F 0 k (.addr k) (Cell k) (fun x => (x, code x)) 13 := by
    refine ⟨_, hn, ?_⟩
    simp only [Cell, Format.width_pair, Format.width_addr]
    have hk : k ≤ C := by
      unfold C
      simpa using (show k ≤ 100 + k by omega).trans (Nat.le_pow (by decide : 0 < 12))
    rw [pow_succ, ← mul_assoc (2 ^ 0)]
    change k + (k + k) + (k + 1) * C ≤ C * (100 + k)
    nlinarith
  exact hc.snd.mono (by decide)

theorem cheap (h k : ℕ) :
    Cheap F h (h + k) (.vec h (.addr k)) (.vec h (.pair (.addr k) (.addr h))) assign 110 := by
  have levels := Cheap.map _ (fun _ : B h => (cheap_code F k).widen (show k ≤ h + k by omega))
  have rank := levels.comp (cheap_groupRank F h k)
  exact (levels.pair rank).zip.mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.PackRank
end

/-!
# Distributing host records to dyadic slots

At each level, sort a one-bit key stably. The hosts of that level
come first, in increasing input order. Replace all inactive rows
by the padding value and retain the physical bucket's prefix.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Redistribute

open Coloring Transcript

variable {m w V k : ℕ}

abbrev input (m w : ℕ) (A : Format) := Format.pair (.vec m (.addr w)) (.vec m A)
abbrev output (m V k : ℕ) (A : Format) := Fmt.pi (fun _ : Slot (2 ^ m) V k => A)

def flag (l : ℕ) (x : B w) : B 1 := if (PackRank.code x).val = l then 0 else 1

def index (s : Slot (2 ^ m) V k) : B m := s.2.castLE (min_le_left _ _)

def mask (A : Format) (pad : A.obj) (x : (input m 1 A).obj) (i : B m) : A.obj :=
  if x.1 i = 0 then x.2 i else pad

def bucket (l : ℕ) (A : Format) (pad : A.obj) (x : (input m w A).obj) :=
  let f := flag l ∘ x.1
  mask A pad (f, x.2) ∘ Coloring.order f

def eval (A : Format) (pad : A.obj) (x : (input m w A).obj) : (output m V k A).obj :=
  fun s => bucket s.1.val A pad x (index s)

private theorem zero_rank (f : B m → B 1) (i : B m) (h : f i = 0) :
    ((Coloring.order f).symm i).val = Control.rank f i := by
  let a := f ∘ Coloring.order f
  let j := (Coloring.order f).symm i
  have hj : a j = 0 := by simp [a, j, h]
  have hz : a 0 = a j := le_antisymm (order_mono f (Fin.zero_le _)) (by rw [hj]; exact Fin.zero_le _)
  have hl : leader a j = 0 :=
    le_antisymm ((leader_spec a (order_mono f) j).2 0 hz) (Fin.zero_le _)
  rw [← groupRank_val]
  change j.val = (j - leader a j).val
  rw [hl, sub_zero]

private theorem position (p : Payload m V k) (x : B m → B w) (hx : ∀ i, (x i).val = p.length i)
    (s : Slot (2 ^ m) V k) (i : B m) :
    p.seat.write i = s ↔ (flag s.1.val ∘ x) i = 0 ∧ Coloring.order (flag s.1.val ∘ x) (index s) = i := by
  let f := flag s.1.val ∘ x
  have hk (j : B m) : f j = 0 ↔ (PackRank.code (x j)).val = s.1.val := by
    simp [f, flag]
  obtain ⟨hl, hr⟩ := PackRank.correct p x hx i
  change (PackRank.code (x i)).val = _ at hl
  have he : f i = 0 ↔ (p.seat.write i).1 = s.1 := by rw [hk, hl, Fin.ext_iff]
  have hpos (h : f i = 0) : ((Coloring.order f).symm i).val = (p.seat.write i).2.val := by
    rw [zero_rank f i h, ← hr]
    change _ = (groupRank (PackRank.code ∘ x) i).val
    rw [groupRank_val, Control.rank, Control.rank, Control.histogram_some, Control.histogram_some]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, h, hk, Fin.ext_iff,
      (hk i).mp h]
  change p.seat.write i = s ↔ f i = 0 ∧ Coloring.order f (index s) = i
  constructor
  · intro h
    have hf := he.mpr (congrArg Sigma.fst h)
    refine ⟨hf, (Coloring.order f).eq_symm_apply.mp (Fin.ext ?_)⟩
    rw [hpos hf, h]
    rfl
  · rintro ⟨hf, hi⟩
    have hr' := (hpos hf).symm.trans (congrArg Fin.val ((Coloring.order f).eq_symm_apply.mpr hi).symm)
    have he' := he.mp hf
    change (p.seat.write i).2.val = s.2.val at hr'
    generalize p.seat.write i = u at *
    obtain ⟨l, a⟩ := u
    obtain ⟨r, b⟩ := s
    change l = r at he'
    subst r
    exact congrArg (Sigma.mk l) (Fin.ext hr')

theorem correct (p : Payload m V k) (A : Format) (pad : A.obj) (x : (input m w A).obj)
    (hx : ∀ i, (x.1 i).val = p.length i) :
    eval A pad x = fun s => (p.seat.read s).elim pad x.2 := by
  funext s
  let f := flag s.1.val ∘ x.1
  let i := Coloring.order f (index s)
  change (if f i = 0 then x.2 i else pad) = _
  cases hr : p.seat.read s with
  | none =>
    have hf : f i ≠ 0 := by
      intro h
      have he := (p.seat.valid s i).mpr ((position p x.1 hx s i).mpr ⟨h, rfl⟩).symm
      rw [hr] at he
      contradiction
    simp [hf]
  | some j =>
    obtain ⟨hj, hi⟩ := (position p x.1 hx s j).mp ((p.seat.valid s j).mp hr).symm
    change i = j at hi
    rw [hi, if_pos hj]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Redistribute
end

/-! Only the address metadata passes through comparison sorting. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Redistribute
open Coloring
open scoped Classical

variable (F : Type) [Field F] {m w : ℕ}

private theorem cheap_flag (l w : ℕ) : Cheap F 0 (w + 1) (.addr w) (.addr 1) (flag l) 24 := by
  have hw : (Format.addr w).width ≤ 2 ^ 0 * (100 + (w + 1)) ^ 1 := by simp; omega
  have hb : (Format.addr 1).width ≤ 2 ^ 0 * (100 + (w + 1)) ^ 1 := by rw [Format.width_addr]; simp; omega
  by_cases h : l < 2 ^ w
  · let y : B w := ⟨l, h⟩
    have lev := (PackRank.cheap_code F w).widen (show w ≤ w + 1 by omega)
    have eq := (lev.pair (Cheap.const F hw hw y)).comp (cheap_eq F (show w ≤ w + 1 by omega))
    have choices := (Cheap.const F hw hb 0).pair (Cheap.const F hw hb 1)
    have send := (choices.pair eq).comp ((cheap_select F 1).widen (show 1 ≤ w + 1 by omega))
    convert send.mono (d := 24) (by decide) using 1
    funext x
    by_cases h : (PackRank.code x).val = l <;> simp [flag, Fin.ext_iff, y, h]
  · convert (Cheap.const F hw hb 1).mono (d := 24) (by decide) using 1
    funext x
    exact if_neg (ne_of_lt ((PackRank.code x).isLt.trans_le (le_of_not_gt h)))

private theorem mask_cost (A : Format) (pad : A.obj) (m : ℕ) :
    Circuit F (input m 1 A) (.vec m A) (mask A pad) (2 ^ m * (1 + 69 * A.width)) := by
  let R := input m 1 A
  let D := Format.vec m A
  have h : Install.Depends (D.code ∘ mask A pad ∘ R.code.symm) 2 := by
    rintro ⟨i, j⟩
    let fromKey (k : (Format.addr 1).pins) : R.pins := .inl (i, k)
    let out : R.pins := .inr (i, j)
    let S := Finset.univ.image fromKey
    have hS : S.card ≤ 1 := Finset.card_image_le.trans_eq (Format.width_addr 1)
    refine ⟨insert out S, (Finset.card_insert_le _ _).trans (by omega), fun x y he => ?_⟩
    let a := R.code.symm x
    let b := R.code.symm y
    have hk : a.1 i = b.1 i := by
      apply (Format.addr 1).code.injective
      funext k
      change R.code a (fromKey k) = R.code b (fromKey k)
      simpa only [a, b, Equiv.apply_symm_apply] using he (fromKey k)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem fromKey (Finset.mem_univ _)))
    have hb : A.code (a.2 i) j = A.code (b.2 i) j := by
      change R.code a out = R.code b out
      simpa only [a, b, Equiv.apply_symm_apply] using he out (Finset.mem_insert_self _ _)
    change A.code (mask A pad a i) j = A.code (mask A pad b i) j
    unfold mask
    rw [hk]
    split <;> first | exact hb | rfl
  refine (h.bnet F).mono ?_
  change R.width + 68 * D.width ≤ _
  simp only [R, D, input, Format.width_pair, Format.width_vec]
  rw [Format.width_addr]
  exact le_of_eq (by ring)

def budget (m w v : ℕ) := 2 ^ m * (v + (101 + m + w) ^ 60)

theorem bound_width {v : ℕ} (A : Format) (ha : A.width ≤ v) (m w : ℕ) :
    (input m w A).width ≤ budget m w v := by
  simp only [input, Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add, budget]
  have h := Nat.le_pow (a := 101 + m + w) (by decide : 0 < 60)
  exact Nat.mul_le_mul_left _ (by omega)

def prepare (A : Format) (l : ℕ) (pad : A.obj) (x : (input m w A).obj) : (exchangeIn A m).obj :=
  (Coloring.order (flag l ∘ x.1), mask A pad (flag l ∘ x.1, x.2))

theorem prepare_cost {v : ℕ} (A : Format) (ha : A.width ≤ v) (l : ℕ) (pad : A.obj) :
    Circuit F (input m w A) (exchangeIn A m) (prepare A l pad) (100 * budget m w v) := by
  let B := budget m w v
  have hC := Nat.le_pow (a := 101 + m + w) (by decide : 0 < 60)
  have hb (k c) (hk : k ≤ m + w + 1) (hc : c ≤ 60) : 2 ^ m * (100 + k) ^ c ≤ B := by
    unfold B budget
    exact Nat.mul_le_mul_left _ (((Nat.pow_le_pow_left (by omega : 100 + k ≤ 101 + m + w) _).trans
      (Nat.pow_le_pow_right (by omega) hc)).trans (Nat.le_add_left _ _))
  have h₀ : (input m 1 A).width ≤ B := by
    simp only [input, Format.width_pair, Format.width_vec, ← mul_add]
    exact Nat.mul_le_mul_left _ (by omega : 1 + A.width ≤ v + (101 + m + w) ^ 60)
  have h₁ : (Format.vec m A).width ≤ B := (by rw [Format.width_pair] at h₀; omega)
  have h₂ : (Column m 1).width ≤ B := (by rw [Format.width_pair] at h₀; exact (Nat.le_add_right _ _).trans h₀)
  obtain ⟨r, hr, hr'⟩ := Cheap.map _ (fun _ : Coloring.B m => cheap_flag F l w)
  obtain ⟨s, hs, hs'⟩ := cheap_order F m 1
  have pre := hr.par (Circuit.id F (.vec m A))
  have take := Circuit.project (F := F) (A := input m 1 A) (D := Column m 1) (f := Prod.fst)
    Sum.inl (fun _ _ => rfl)
  have ord := take.comp hs
  have hmask : 2 ^ m * (1 + 69 * A.width) ≤ 69 * B := by
    unfold B budget
    rw [mul_left_comm 69]
    exact Nat.mul_le_mul_left _ (by omega)
  have h := pre.comp (ord.pair (mask_cost F A pad m))
  have hr'' := hr'.trans (hb _ _ (by omega) (by decide))
  have hs'' := hs'.trans (hb _ _ (by omega) (by decide))
  exact h.mono (by omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Redistribute
end

/-! Each level uses a single controlled exchange of whole records. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Redistribute
open Coloring Transcript
open scoped Classical

variable {F : Type} [Field F] {m w V k u v c : ℕ} {L : Set (Table F)}

def cost (m k w v c : ℕ) := 10000 * (k + 1) * (c + budget m w v)

private theorem one (hu : 3 ≤ u) (ht : Radix.Tag F m v c) (A : Format) (ha : A.width ≤ v)
    (pad : A.obj) (l : ℕ) :
    Map F u L (input m w A) (.vec m A) (bucket l A pad) (4 * c + 1400 * budget m w v) := by
  have p := Map.circuit (L := L) hu (prepare_cost F A ha l pad (m := m) (w := w))
  have h := p.then_kernel (permutation_kernel A hu ht ha)
  have he (x : (input m w A).obj) (y : (Format.vec m A).obj) :
      exchange A F (prepare A l pad x) y = if bucket l A pad x = y then 1 else 0 := by
    change (if Function.Bijective (Coloring.order (flag l ∘ x.1)) ∧ y = bucket l A pad x
      then (1 : F) else 0) = _
    simp [eq_comm]
  simp only [he] at h
  have hb : 2 ^ m * (m + v + 1) ≤ budget m w v := by
    have := Nat.le_pow (a := 101 + m + w) (by decide : 0 < 60)
    exact Nat.mul_le_mul_left _ (by omega)
  have hg := h.mono (n := 4 * c + 1400 * budget m w v) (by linarith only [hb])
  unfold Map
  convert hg using 1
  funext x y
  split_ifs <;> rfl

private theorem output_width (A : Format) :
    (output m V k A).width ≤ (k + 1) * (2 ^ m * A.width) := by
  have hc : Fintype.card (Slot (2 ^ m) V k) ≤ (k + 1) * 2 ^ m := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _i : Fin (k + 1), 2 ^ m := Finset.sum_le_sum fun i _ => by
        rw [Fintype.card_fin]; exact min_le_left _ _
      _ = _ := by simp
  simp only [output, Fmt.width_pi, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hc

/-- Total redistribution, including when a bucket has too many entries.
In that case only the entries in its physical seats are retained. -/
theorem realize (hu : 3 ≤ u) (ht : Radix.Tag F m v c) (A : Format) (ha : A.width ≤ v)
    (pad : A.obj) :
    Map F u L (input m w A) (output m V k A) (eval A pad) (cost m k w v c) := by
  let I := input m w A
  let J := Fmt.pi (fun _ : Fin (k + 1) => I)
  let K := Fmt.pi (fun _ : Fin (k + 1) => Format.vec m A)
  let D := output m V k A
  have copy : Circuit F I J (fun x _ => x) (I.width + 2 * J.width) :=
    Circuit.project (fun a => a.2) (fun _ _ => rfl)
  have p := Map.family (fun i : Fin (k + 1) => one (L := L) (w := w) hu ht A ha pad i.val)
  have cut : Circuit F K D (fun x s => x s.1 (index s)) (K.width + 2 * D.width) :=
    Circuit.project (fun j => ⟨j.1.1, index j.1, j.2⟩) (fun _ _ => rfl)
  have h := ((Map.circuit hu copy).comp p).comp (Map.circuit hu cut)
  let b := budget m w v
  have hi : I.width ≤ b := bound_width A ha m w
  have hv : 2 ^ m * A.width ≤ b := Nat.mul_le_mul_left _ (ha.trans (Nat.le_add_right _ _))
  have hj : J.width ≤ (k + 1) * b := by simpa [J] using Nat.mul_le_mul_left (k + 1) hi
  have hk : K.width ≤ (k + 1) * b := by simpa [K] using Nat.mul_le_mul_left (k + 1) hv
  have hd : D.width ≤ (k + 1) * b := (output_width A).trans (Nat.mul_le_mul_left _ hv)
  refine h.mono ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  change 4 * (I.width + 2 * J.width) + (k + 1) * (4 * c + 1400 * b) + 4 * (K.width + 2 * D.width) ≤
    10000 * (k + 1) * (c + b)
  linarith only [hi, hj, hk, hd, Nat.zero_le b, Nat.zero_le c, Nat.zero_le (k * b), Nat.zero_le (k * c)]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Redistribute
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Assembly.ChannelPlan -/

/-!
# A controlled payload transfer

Local pointers gather bits from a bank into packets. A permutation
of packets at each scale pairs their ends, and the mask pins unused
output bits to zero. Only the packet indices are global addresses.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring

abbrev Fmt.raw (I : Type) [Fintype I] : Format := ⟨I → Bool, I, Equiv.refl _⟩

structure Channels (A D : Format) where
  I : Type
  [fi : Fintype I]
  localWidth : I → ℕ
  bank : ∀ i, B (localWidth i) → Option (A.pins ⊕ D.pins)
  Levels : Type
  [fl : Fintype Levels]
  count : Levels → ℕ
  size : Levels → ℕ
  tap : ∀ k, B (count k) → Fin (size k) → Option (Σ i, B (localWidth i))

attribute [instance] Channels.fi Channels.fl

namespace Channels
variable {A D : Format} (S : Channels A D)

abbrev Index := Σ i, B (S.localWidth i)

abbrev control : Format :=
  .pair (Fmt.pi (fun i => Perm (S.localWidth i)))
    (.pair (Fmt.pi (fun k => Perm (S.count k))) (Fmt.raw D.pins))

def point (q : S.control.obj) (i : S.Index) := S.bank i.1 (q.1 i.1 i.2)

def atPort (q : S.control.obj) (k : S.Levels) (i : B (S.count k)) (b : Fin (S.size k)) :=
  (S.tap k i b).bind (S.point q)

def value (x : A.obj) (y : D.obj) : Option (A.pins ⊕ D.pins) → Bool :=
  fun i => i.elim false (Sum.elim (A.code x) (D.code y))

def Carries (q : S.control.obj) (x : A.obj) (y : D.obj) : Prop :=
  (∀ i, q.2.2 i = true → D.code y i = false) ∧
    ∀ k, Function.Bijective (q.2.1 k) ∧
      ∀ i b, value x y (S.atPort q k i b) = value x y (S.atPort q k (q.2.1 k i) b)

/-- Read the named input bit, or zero for padding. Repetition of an
input name is allowed. -/
def copy (f : D.pins → Option A.pins) (x : A.obj) : D.obj :=
  D.code.symm (fun i => (f i).elim false (A.code x))

private def origin (f : D.pins → Option A.pins) : Option (A.pins ⊕ D.pins) → Option A.pins
  | none => none
  | some (.inl i) => some i
  | some (.inr i) => f i

/-- Check the controls independently of the data values. Unused
destinations are pinned, and every other destination has a source. -/
structure Covers (q : S.control.obj) (f : D.pins → Option A.pins) : Prop where
  pad : ∀ i, q.2.2 i = true ↔ f i = none
  bij : ∀ k, Function.Bijective (q.2.1 k)
  pair : ∀ k i b, origin f (S.atPort q k i b) = origin f (S.atPort q k (q.2.1 k i) b)
  covers : ∀ i j, f i = some j → ∃ k a b,
    S.atPort q k a b = some (.inr i) ∧ S.atPort q k (q.2.1 k a) b = some (.inl j)

theorem carries_iff {q : S.control.obj} {f : D.pins → Option A.pins} (h : S.Covers q f)
    (x : A.obj) (y : D.obj) : S.Carries q x y ↔ y = copy f x := by
  constructor
  · intro hh
    apply D.code.injective
    simp only [copy, Equiv.apply_symm_apply]
    funext i
    cases he : f i with
    | none => exact hh.1 i ((h.pad i).mpr he)
    | some j =>
      obtain ⟨k, a, b, hd, hs⟩ := h.covers i j he
      have := (hh.2 k).2 a b
      rwa [hd, hs] at this
  · rintro rfl
    have he (v : Option (A.pins ⊕ D.pins)) :
        value x (copy f x) v = (origin f v).elim false (A.code x) := by
      rcases v with _ | (i | i) <;> simp [value, origin, copy]
    refine ⟨?_, fun k => ⟨h.bij k, fun i b => by rw [he, he, h.pair]⟩⟩
    intro i hi
    simp [copy, (h.pad i).mp hi]

end Channels
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Channel slots at variable capacities

A slot of depth `s` participates at every packet width `2^i`
with `i ≤ s`. Each endpoint reserves at most twice its capacity at
each scale, regardless of the number of neighbors. The extra local
address bit allows padding.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring
open scoped Classical

structure Bank (A D : Format) where
  Slot : Type
  [finite : Fintype Slot]
  depth : Slot → ℕ
  atBit : ∀ i, B (depth i) → A.pins ⊕ D.pins

attribute [instance] Bank.finite

namespace Bank
variable {A D : Format} (P : Bank A D) (k d : ℕ)

abbrev AtDepth (i : ℕ) := {s // i ≤ P.depth s}
abbrev lanes (i : ℕ) (s : P.AtDepth i) := min d (2 ^ (P.depth s.val + 1 - i))
abbrev Port (i : ℕ) := Σ s : P.AtDepth i, Fin (P.lanes d i s)
abbrev Level := {i : Fin (k + 1) // Nonempty (P.Port d i)}
abbrev Endpoint := Σ i : P.Level k d, P.AtDepth i.1.val

def count (i : P.Level k d) : ℕ := Nat.clog 2 (Fintype.card (P.Port d i.1.val) + 1)

def index (i : P.Level k d) : P.Port d i.1.val ↪ B (P.count k d i) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb
    ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)))

def localWidth (i : P.Endpoint k d) := P.depth i.2.val + 1

def encode {n : ℕ} : Option (B n) → B (n + 1)
  | none => ⟨2 ^ n, by rw [pow_succ]; have := Nat.two_pow_pos n; omega⟩
  | some i => i.castLE (Nat.pow_le_pow_right (by decide) (by omega))

private def decode {n : ℕ} (i : B (n + 1)) : Option (B n) :=
  if h : i.val < 2 ^ n then some ⟨i.val, h⟩ else none

private theorem decode_encode {n : ℕ} (i : Option (B n)) : decode (encode i) = i := by
  cases i <;> simp [decode, encode, Fin.is_lt]

theorem lanes_fit (i : ℕ) (s : P.AtDepth i) :
    P.lanes d i s * 2 ^ i ≤ 2 ^ (P.depth s.val + 1) := by
  calc
    _ ≤ 2 ^ (P.depth s.val + 1 - i) * 2 ^ i := Nat.mul_le_mul_right _ (min_le_right _ _)
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel (Nat.le_succ_of_le s.2)]

def bitIndex (i : P.Endpoint k d) :
    Fin (P.lanes d i.1.1.val i.2) × B i.1.1.val ↪ B (P.localWidth k d i) :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (P.lanes_fit d i.1.1.val i.2))

def channels : Channels A D where
  I := P.Endpoint k d
  localWidth := P.localWidth k d
  bank i a := (decode a).map (P.atBit i.2.val)
  Levels := P.Level k d
  count := P.count k d
  size i := 2 ^ i.1.val
  tap i a b := Function.extend (P.index k d i)
    (fun x => some ⟨⟨i, x.1⟩, P.bitIndex k d ⟨i, x.1⟩ (x.2, b)⟩) (fun _ => none) a

/-- Pointers and peers are control data, independent of the bit values. -/
structure Plan where
  peer : ∀ i : P.Level k d, Equiv.Perm (P.Port d i.1.val)
  pointer : ∀ (i : P.Level k d) (e : P.Port d i.1.val),
    B i.1.val → Option (B (P.depth e.1.val))
  pad : D.pins → Bool

variable {P k d} (M : P.Plan k d)

def Plan.control : (P.channels k d).control.obj :=
  (fun i a => encode (Function.extend (P.bitIndex k d i)
    (fun t => M.pointer i.1 ⟨i.2, t.1⟩ t.2) (fun _ => none) a),
   fun i => ⇑((M.peer i).viaEmbedding (P.index k d i)), M.pad)

def Plan.atBit (i : P.Level k d) (e : P.Port d i.1.val) (b : B i.1.val) :=
  (M.pointer i e b).map (P.atBit e.1.val)

theorem Plan.atPort (i : P.Level k d) (e : P.Port d i.1.val) (b : B i.1.val) :
    (P.channels k d).atPort M.control i (P.index k d i e) b = M.atBit i e b := by
  have h : (P.channels k d).tap i (P.index k d i e) b =
      some ⟨⟨i, e.1⟩, P.bitIndex k d ⟨i, e.1⟩ (e.2, b)⟩ := by
    unfold channels
    dsimp only
    exact (P.index k d i).injective.extend_apply _ _ e
  change ((P.channels k d).tap i (P.index k d i e) b).bind _ = _
  rw [h, Option.bind_some]
  change (decode (encode (Function.extend (P.bitIndex k d ⟨i, e.1⟩)
    (fun t => M.pointer i ⟨e.1, t.1⟩ t.2)
    (fun _ => none) (P.bitIndex k d ⟨i, e.1⟩ (e.2, b))))).map (P.atBit e.1.val) = _
  rw [decode_encode, (P.bitIndex k d _).injective.extend_apply]
  rfl

theorem Plan.carries (x : A.obj) (y : D.obj) :
    (P.channels k d).Carries M.control x y ↔
      (∀ i, M.pad i = true → D.code y i = false) ∧
      ∀ i e b, Channels.value x y (M.atBit i e b) = Channels.value x y (M.atBit i (M.peer i e) b) := by
  have he (i : P.Level k d) (e : P.Port d i.1.val) :
      M.control.2.1 i (P.index k d i e) = P.index k d i (M.peer i e) :=
    Equiv.Perm.viaEmbedding_apply _ _ _
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, fun i e b => ?_⟩
    have h := (h₂ i).2 (P.index k d i e) b
    rwa [he, M.atPort, M.atPort] at h
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, fun i => ⟨((M.peer i).viaEmbedding _).bijective, fun e b => ?_⟩⟩
    by_cases hh : e ∈ Set.range (P.index k d i)
    · obtain ⟨a, rfl⟩ := hh
      rw [he i a, M.atPort i a b, M.atPort i (M.peer i a) b]
      exact h₂ _ _ _
    · rw [show M.control.2.1 i e = e from Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hh]

end Bank
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Packing disjoint contacts of one size

The length class and ordinal determine the physical lane. Disjoint
use of bits bounds the number of occupied lanes of each size.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Bank

open Coloring
open scoped Classical
variable {A D : Format} (P : Bank A D) (k d : ℕ)

structure Links where
  E : Type
  place : E × Bool ↪ P.Slot × Fin d
  length : E → ℕ
  pointer : ∀ e b, Fin (length e) → B (P.depth (place (e, b)).1)
  small : ∀ e b, length e ≤ 2 ^ P.depth (place (e, b)).1
  bounded : ∀ e b, P.depth (place (e, b)).1 ≤ k
  distinct : ∀ (p q : E × Bool) (i : Fin (length p.1)) (j : Fin (length q.1)),
    (place p).1 = (place q).1 → (pointer p.1 p.2 i).val = (pointer q.1 q.2 j).val →
    p = q ∧ i.val = j.val
  pad : D.pins → Bool

namespace Links
variable {P k d} (L : P.Links k d)

instance : Fintype L.E := by
  have : Finite L.E := Finite.of_injective (fun e => L.place (e, false))
    (fun _ _ h => (Prod.mk.inj (L.place.injective h)).1)
  exact Fintype.ofFinite _

def depth (e : L.E) := Nat.clog 2 (L.length e)

theorem depth_le (e : L.E) (b : Bool) : L.depth e ≤ P.depth (L.place (e, b)).1 :=
  Nat.clog_le_of_le_pow (L.small e b)

theorem fits (e : L.E) : L.length e ≤ 2 ^ L.depth e := Nat.le_pow_clog (by decide) _

def level (e : L.E) : P.Level k d := by
  have hd := (L.place (e, false)).2.isLt
  let t : P.AtDepth (L.depth e) := ⟨_, L.depth_le e false⟩
  exact ⟨⟨L.depth e, Nat.lt_succ_of_le ((L.depth_le e false).trans (L.bounded e false))⟩,
    ⟨⟨t, 0, lt_min (by omega) (by positivity)⟩⟩⟩

abbrev At (i : P.Level k d) := {e // L.level e = i ∧ 0 < L.length e}

def site (i : P.Level k d) (e : L.At i × Bool) : P.AtDepth i.1.val :=
  ⟨(L.place (e.1.val, e.2)).1,
    (congrArg (fun i : P.Level k d => i.1.val) e.1.2.1).symm.le.trans (L.depth_le _ _)⟩

variable (i : P.Level k d) (s : P.AtDepth i.1.val)

abbrev Here := {e : L.At i × Bool // L.site i e = s}

private def item (a : L.Here i s) : L.E × Bool := (a.val.1.val, a.val.2)

private theorem item_inj : Function.Injective (L.item i s) := by
  intro a b h
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2)

private theorem here_eq (a : L.Here i s) : (L.place (L.item i s a)).1 = s.val :=
  congrArg Subtype.val a.property

private def serial (a : L.Here i s) := (L.place (L.item i s a)).2

private theorem serial_inj : Function.Injective (L.serial i s) := by
  intro a b h
  exact L.item_inj i s (L.place.injective (Prod.ext ((L.here_eq _ _ _).trans (L.here_eq _ _ _).symm) h))

private theorem total_length : (∑ a : L.Here i s, L.length (L.item i s a).1) ≤ 2 ^ P.depth s.val := by
  let t := L.item i s
  let X := Σ a, Fin (L.length (t a).1)
  let f : X → B (P.depth s.val) := fun p =>
    (L.pointer (t p.1).1 (t p.1).2 p.2).cast (congrArg (fun z => 2 ^ P.depth z) (L.here_eq _ _ _))
  have hi : Function.Injective f := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    obtain ⟨he, h'⟩ := L.distinct (t a) (t b) x y ((L.here_eq _ _ a).trans (L.here_eq _ _ b).symm)
      (congrArg Fin.val h)
    have : a = b := L.item_inj i s he
    subst b
    rw [Fin.ext h']
  simpa only [X, t, Fintype.card_sigma, Fintype.card_fin] using Fintype.card_le_of_injective f hi

private theorem strict_round (t : ℕ) (ht : 0 < t) : 2 ^ (Nat.clog 2 t) < 2 * t := by
  cases he : Nat.clog 2 t with
  | zero => simp; omega
  | succ j =>
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_of_lt_clog (by omega : j < Nat.clog 2 t)) (by decide)

private theorem active_lanes : Fintype.card (L.Here i s) * 2 ^ i.1.val < 2 ^ (P.depth s.val + 1) := by
  cases isEmpty_or_nonempty (L.Here i s) with
  | inl h => simp
  | inr h =>
    rw [pow_succ']
    calc
      _ = ∑ _ : L.Here i s, 2 ^ i.1.val := by simp
      _ < ∑ a : L.Here i s, 2 * L.length (L.item i s a).1 := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => ?_
        have he : L.depth (L.item i s a).1 = i.1.val :=
          congrArg (fun j : P.Level k d => j.1.val) a.val.1.2.1
        exact he ▸ strict_round _ a.val.1.2.2
      _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left 2 (L.total_length i s)

private theorem lanes_enough : Fintype.card (L.Here i s) ≤ P.lanes d i.1.val s := by
  apply le_min
  · simpa using Fintype.card_le_of_injective _ (L.serial_inj i s)
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos i.1.val)
  rw [← pow_add, Nat.sub_add_cancel (Nat.le_succ_of_le s.2)]
  exact (L.active_lanes i s).le

private def lane : L.Here i s ↪ Fin (P.lanes d i.1.val s) :=
  letI : LinearOrder (L.Here i s) := LinearOrder.lift' _ (L.serial_inj i s)
  (Fintype.orderIsoFinOfCardEq _ rfl).symm.toEquiv.toEmbedding.trans
    (Fin.castLEEmb (L.lanes_enough i s))

def location : L.At i × Bool ↪ P.Port d i.1.val :=
  (Equiv.sigmaFiberEquiv (L.site i)).symm.toEmbedding.trans
    (Function.Embedding.sigmaMap (Function.Embedding.refl _) (L.lane i))

/-- The exclusive end of any active lane fits in the address word. -/
theorem lane_end (e : L.At i × Bool) :
    2 ^ i.1.val * ((L.location i e).2.val + 1) < 2 ^ (P.depth (L.site i e).val + 1) := by
  let s := L.site i e
  let a : L.Here i s := ⟨e, rfl⟩
  let : LinearOrder (L.Here i s) := LinearOrder.lift' _ (L.serial_inj i s)
  have h : (L.location i e).2.val < Fintype.card (L.Here i s) :=
    ((Fintype.orderIsoFinOfCardEq (L.Here i s) rfl).symm a).isLt
  rw [mul_comm]
  exact (Nat.mul_le_mul_right (2 ^ i.1.val) (Nat.succ_le_of_lt h)).trans_lt (L.active_lanes i s)

end Links
end OAI.LinearAlgebra.MatrixExponent.Assembly.Bank
end

/-!
# Reserving a packet for a pair of ports

Round the actual transmission length up to a power of two. The unused packet
positions read zero. Ports outside the pairing match themselves.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Bank

open Coloring
open scoped Classical
variable {A D : Format} (P : Bank A D) (k d : ℕ)

namespace Links
variable {P k d} (L : P.Links k d)

def opposite (i : P.Level k d) : Equiv.Perm (L.At i × Bool) :=
  (Equiv.refl _).prodCongr (Equiv.mk Bool.not Bool.not Bool.not_not Bool.not_not)

private def address (e : L.E) (b : Bool) (j : ℕ) : Option ℕ :=
  if h : j < L.length e then some (L.pointer e b ⟨j, h⟩).val else none

private def limit (w z : ℕ) : Option (B w) := if h : z < 2 ^ w then some ⟨z, h⟩ else none

def plan : P.Plan k d where
  peer i := (L.opposite i).viaEmbedding (L.location i)
  pointer i e b := (Function.extend (L.location i) (fun q => L.address q.1.val q.2 b.val)
    (fun _ => none) e).bind (limit (P.depth e.1.val))
  pad := L.pad

def atBit (e : L.E) (b : Bool) (j : Fin (L.length e)) :=
  P.atBit (L.place (e, b)).1 (L.pointer e b j)

theorem peer_at (i : P.Level k d) (e : L.At i) (b : Bool) :
    L.plan.peer i (L.location i (e, b)) = L.location i (e, !b) :=
  Equiv.Perm.viaEmbedding_apply (L.opposite i) (L.location i) (e, b)

theorem pointer_at (i : P.Level k d) (e : L.At i × Bool) (j : B i.1.val) :
    (encode (L.plan.pointer i (L.location i e) j)).val =
      if h : j.val < L.length e.1.val then (L.pointer e.1.val e.2 ⟨j.val, h⟩).val
      else 2 ^ P.depth (L.place (e.1.val, e.2)).1 := by
  unfold plan
  dsimp only
  rw [(L.location i).injective.extend_apply]
  change (encode ((L.address e.1.val e.2 j.val).bind
    (limit (P.depth (L.place (e.1.val, e.2)).1)))).val = _
  unfold address
  split
  · rename_i hj
    simp only [Option.bind_some, limit, dif_pos (L.pointer e.1.val e.2 ⟨j.val, hj⟩).isLt]
    rfl
  · rfl

theorem bit_at (i : P.Level k d) (e : L.At i) (b : Bool) (j : B i.1.val) :
    L.plan.atBit i (L.location i (e, b)) j =
      if h : j.val < L.length e.val then some (L.atBit e.val b ⟨j.val, h⟩) else none := by
  unfold Plan.atBit plan
  dsimp only
  rw [(L.location i).injective.extend_apply]
  change ((L.address e.val b j.val).bind (limit (P.depth (L.place (e.val, b)).1))).map _ = _
  unfold address
  split
  · rename_i hj
    simp only [Option.bind_some, limit, dif_pos (L.pointer e.val b ⟨j.val, hj⟩).isLt]
    rfl
  · rfl

def Matches (x : A.obj) (y : D.obj) : Prop :=
  (∀ i, L.pad i = true → D.code y i = false) ∧ ∀ e j,
    Sum.elim (A.code x) (D.code y) (L.atBit e false j) =
      Sum.elim (A.code x) (D.code y) (L.atBit e true j)

theorem carries (x : A.obj) (y : D.obj) :
    (P.channels k d).Carries L.plan.control x y ↔ L.Matches x y := by
  rw [L.plan.carries]
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun e j => ?_⟩
    let i := L.level e
    let t : L.At i := ⟨e, rfl, lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩
    let a : B i.1.val := j.castLE (L.fits e)
    have he := h i (L.location i (t, false)) a
    have hj : a.val < L.length t.val := j.isLt
    rw [L.peer_at, L.bit_at, L.bit_at, dif_pos hj, dif_pos hj] at he
    exact he
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun i t j => ?_⟩
    by_cases ht : t ∈ Set.range (L.location i)
    · obtain ⟨⟨e, b⟩, rfl⟩ := ht
      rw [L.peer_at, L.bit_at, L.bit_at]
      split
      · cases b
        · exact h _ _
        · exact (h _ _).symm
      · rfl
    · rw [show L.plan.peer i t = t from Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ ht]

end Links
end OAI.LinearAlgebra.MatrixExponent.Assembly.Bank
end

/-!
# Assigning active channel lanes

Unlike payload hosts, empty channels do not take a seat.
The largest address is never a positive length's level, so it can
serve as the bucket for every inactive or padded channel.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

namespace PackRank

variable {p w : ℕ}

def bucket (x : B w) : B w := if 0 < x then code x else ⊤

theorem code_ne_top (x : B w) (hx : 0 < x.val) : code x ≠ ⊤ := by
  have h : x.val ≤ 2 ^ (x.val - 1) := by
    have := Nat.lt_two_pow_self (n := x.val - 1)
    omega
  have he : code x < x := by
    change Nat.clog 2 x.val < x.val
    have := Nat.clog_le_of_le_pow h
    omega
  exact (he.trans_le le_top).ne

theorem bucket_eq (x y : B w) (hy : 0 < y.val) :
    bucket x = bucket y ↔ 0 < x.val ∧ (code x).val = (code y).val := by
  have hy' : 0 < y := hy
  by_cases h : 0 < x
  · simp [bucket, h, hy', show 0 < x.val from h, Fin.ext_iff]
  · simp [bucket, h, hy', show ¬ 0 < x.val from h, Ne.symm (code_ne_top y hy)]

def lanes (x : B p → B w) (i : B p) := (code (x i), groupRank (bucket ∘ x) i)

private theorem cheap_bucket (F : Type) [Field F] (w : ℕ) :
    Cheap F 0 w (.addr w) (.addr w) bucket 20 := by
  have hw : (Format.addr w).width ≤ 2 ^ 0 * (100 + w) ^ 1 := by simp
  have lt := ((Cheap.const F hw hw 0).pair (Cheap.id F hw)).comp (Intervals.cheap_compare F le_rfl)
  have h := (((cheap_code F w).pair (Cheap.const F hw hw ⊤)).pair lt).comp (cheap_select F w)
  convert h.mono (d := 20) (by decide) using 1
  funext x
  by_cases he : 0 < x <;> simp [bucket, he]

theorem cheap_lanes (F : Type) [Field F] (p w : ℕ) :
    Cheap F p (p + w) (.vec p (.addr w)) (.vec p (.pair (.addr w) (.addr p))) lanes 110 := by
  have h : w ≤ p + w := by omega
  have levels := Cheap.map _ (fun _ : B p => (cheap_code F w).widen h)
  have buckets := Cheap.map _ (fun _ : B p => (cheap_bucket F w).widen h)
  exact (levels.pair (buckets.comp (cheap_groupRank F p w))).zip.mono (by decide)

end PackRank

namespace Bank.Links

variable {A D : Format} {P : Bank A D} {k d p w : ℕ} (L : P.Links k d)

def FitsLengths (s : P.Slot) (hd : d ≤ 2 ^ p) (x : B p → B w) : Prop :=
  (∀ e : L.E × Bool, (L.place e).1 = s → (x ((L.place e).2.castLE hd)).val = L.length e.1) ∧
    ∀ i, 0 < (x i).val → ∃ e : L.E × Bool, (L.place e).1 = s ∧ (L.place e).2.castLE hd = i

theorem lanes_correct (i : P.Level k d) (e : L.At i × Bool) {hd : d ≤ 2 ^ p} {x : B p → B w}
    (h : L.FitsLengths (L.site i e).val hd x) :
    (PackRank.lanes x ((L.place (e.1.val, e.2)).2.castLE hd)).1.val = i.1.val ∧
      (PackRank.lanes x ((L.place (e.1.val, e.2)).2.castLE hd)).2.val = (L.location i e).2.val := by
  let s := L.site i e
  let S := L.Here i s
  let e₀ : S := ⟨e, rfl⟩
  let name (a : S) := (a.val.1.val, a.val.2)
  let serial (a : S) := (L.place (name a)).2
  let idx (a : S) := (serial a).castLE hd
  have slot (a : S) : (L.place (name a)).1 = s.val := congrArg Subtype.val a.2
  have length (a : S) : (x (idx a)).val = L.length a.val.1.val := h.1 _ (slot a)
  have pos (a : S) : 0 < (x (idx a)).val := (length a).symm ▸ a.val.1.property.2
  have code (a : S) : (PackRank.code (x (idx a))).val = i.1.val := by
    change Nat.clog 2 (x (idx a)).val = _
    rw [length]
    exact congrArg (fun i : P.Level k d => i.1.val) a.val.1.property.1
  refine ⟨code e₀, ?_⟩
  let z := PackRank.bucket ∘ x
  have eq (a b : S) : z (idx a) = z (idx b) :=
    (PackRank.bucket_eq _ _ (pos b)).mpr ⟨pos a, (code a).trans (code b).symm⟩
  let f (a : S) : {u // z u = z (idx e₀)} := ⟨idx a, eq a e₀⟩
  have onto : Function.Surjective f := by
    rintro ⟨u, hu⟩
    obtain ⟨hp, he⟩ := (PackRank.bucket_eq _ _ (pos e₀)).mp hu
    obtain ⟨a, ha, hidx⟩ := h.2 u hp
    have hlen : (x u).val = L.length a.1 := by rw [← hidx]; exact h.1 a ha
    have hl : L.level a.1 = i := by
      apply Subtype.ext
      apply Fin.ext
      change Nat.clog 2 (L.length a.1) = _
      rw [← hlen]
      exact he.trans (code e₀)
    let v : L.At i × Bool := (⟨a.1, hl, hlen ▸ hp⟩, a.2)
    exact ⟨⟨v, Subtype.ext ha⟩, Subtype.ext hidx⟩
  have hinj : Function.Injective serial := by
    intro a b hab
    have he := L.place.injective (Prod.ext ((slot a).trans (slot b).symm) hab)
    exact Subtype.ext (Prod.ext (Subtype.ext (Prod.mk.inj he).1) (Prod.mk.inj he).2)
  let _ : LinearOrder S := LinearOrder.lift' serial hinj
  let E := Fintype.orderIsoFinOfCardEq S rfl
  let rank (a : S) : Fin (Fintype.card S) := ⟨Control.rank z (idx a), by
    have hb := Fintype.card_le_of_surjective f onto
    rw [Fintype.card_subtype, ← Control.histogram_none] at hb
    exact (Control.rank_lt z (idx a)).trans_le ((eq a e₀) ▸ hb)⟩
  have hm : StrictMono rank := fun a b hab => Control.rank_mono z (eq a b) hab
  have he := congrFun (hm.comp E.strictMono).eq_id (E.symm e₀)
  simp only [Function.comp_apply, OrderIso.apply_symm_apply, id_eq] at he
  change (groupRank z (idx e₀)).val = (E.symm e₀).val
  rw [groupRank_val]
  exact congrArg Fin.val he

end Bank.Links
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Local gathers and global checks

The addresses of a gather refer only to the local bank. A single
hidden bit is shared by all constant-zero taps. Every other hidden
bit is the output of exactly one deterministic gather.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Channels

open Coloring Install
open scoped Classical

variable {A D : Format} (S : Channels A D)

private abbrev gatherIn (k : ℕ) := Format.pair (.vec k .bit) (Perm k)
private abbrev gatherOut (k : ℕ) := Format.vec k .bit

private def gather (k : ℕ) (x : (gatherIn k).obj) : (gatherOut k).obj := x.1 ∘ x.2

private abbrev row (k : S.Levels) := Fmt.raw (Fin (S.size k))

private abbrev Tasks := Option (S.I ⊕ S.Levels ⊕ D.pins)
private abbrev Hidden := Option S.Index
private abbrev Name := ((S.control.pins ⊕ A.pins) ⊕ D.pins) ⊕ S.Hidden

private abbrev pins : S.Tasks → Type
  | none => Unit
  | some (.inl i) => (gatherIn (S.localWidth i)).pins ⊕ (gatherOut (S.localWidth i)).pins
  | some (.inr (.inl k)) => (exchangeIn (S.row k) (S.count k)).pins ⊕ (exchangeOut (S.row k) (S.count k)).pins
  | some (.inr (.inr _)) => Bool

private instance (i : S.Tasks) : Fintype (S.pins i) := by
  rcases i with _ | (i | k | a) <;> unfold pins <;> infer_instance

private def port : Option (A.pins ⊕ D.pins) → S.Name
  | none => .inr none
  | some (.inl i) => .inl (.inl (.inr i))
  | some (.inr i) => .inl (.inr i)

private def wiring : (i : S.Tasks) → S.pins i → S.Name
  | none, _ => .inr none
  | some (.inl i), .inl (.inl (a, _)) => S.port (S.bank i a)
  | some (.inl i), .inl (.inr a) => .inl (.inl (.inl (.inl ⟨i, a⟩)))
  | some (.inl i), .inr (a, _) => .inr (some ⟨i, a⟩)
  | some (.inr (.inl k)), .inl (.inl a) => .inl (.inl (.inl (.inr (.inl ⟨k, a⟩))))
  | some (.inr (.inl k)), .inl (.inr (i, b)) => .inr (S.tap k i b)
  | some (.inr (.inl k)), .inr (i, b) => .inr (S.tap k i b)
  | some (.inr (.inr a)), true => .inl (.inl (.inl (.inr (.inr a))))
  | some (.inr (.inr a)), false => .inl (.inr a)

private def agrees : (i : S.Tasks) → (S.pins i → Bool) → Prop
  | none, z => z () = false
  | some (.inl i), z => gather _ ((gatherIn _).code.symm (z ∘ Sum.inl)) =
      (gatherOut (S.localWidth i)).code.symm (z ∘ Sum.inr)
  | some (.inr (.inl k)), z =>
    let x := (exchangeIn (S.row k) (S.count k)).code.symm (z ∘ Sum.inl)
    let y := (exchangeOut (S.row k) (S.count k)).code.symm (z ∘ Sum.inr)
    Function.Bijective x.1 ∧ y = x.2 ∘ x.1
  | some (.inr (.inr _)), z => z true = true → z false = false

private def trace (q : S.control.obj) (x : A.obj) (y : D.obj) : S.Hidden → Bool :=
  fun i => value x y (i.bind (S.point q))

variable (q : S.control.obj) (x : A.obj) (y : D.obj) (z : S.Hidden → Bool)

private def run : S.Name → Bool :=
  Sum.elim (Sum.elim ((S.control.pair A).code (q, x)) (D.code y)) z

private theorem read_port (h : z none = false) (i : Option (A.pins ⊕ D.pins)) :
    S.run q x y z (S.port i) = value x y i := by
  rcases i with _ | (i | i)
  · exact h
  · rfl
  · rfl

private theorem gather_iff (h : z none = false) (i : S.I) :
    S.agrees (some (.inl i)) (S.run q x y z ∘ S.wiring (some (.inl i))) ↔
      ∀ a, z (some ⟨i, a⟩) = S.trace q x y (some ⟨i, a⟩) := by
  let u := S.run q x y z ∘ S.wiring (some (.inl i))
  let v := (gatherIn (S.localWidth i)).code.symm (u ∘ Sum.inl)
  have hs (a) : v.1 a = value x y (S.bank i a) := S.read_port q x y z h _
  have ht (a) : v.2 a = q.1 i a := (Format.addr (S.localWidth i)).code.symm_apply_apply (q.1 i a)
  change (fun a => v.1 (v.2 a)) = (fun a => z (some ⟨i, a⟩)) ↔ _
  simp only [funext_iff, hs, ht, trace, Option.bind_some, point, eq_comm]

private theorem exchange_iff (k : S.Levels) :
    S.agrees (some (.inr (.inl k))) (S.run q x y z ∘ S.wiring (some (.inr (.inl k)))) ↔
      Function.Bijective (q.2.1 k) ∧ ∀ i b, z (S.tap k i b) = z (S.tap k (q.2.1 k i) b) := by
  let u := S.run q x y z ∘ S.wiring (some (.inr (.inl k)))
  let v := (exchangeIn (S.row k) (S.count k)).code.symm (u ∘ Sum.inl)
  have ht : v.1 = q.2.1 k := funext fun a => (Format.addr (S.count k)).code.symm_apply_apply (q.2.1 k a)
  change Function.Bijective v.1 ∧
    (fun i b => z (S.tap k i b)) = (fun i b => z (S.tap k (v.1 i) b)) ↔ _
  rw [ht]
  simp only [funext_iff]

private theorem agrees_iff :
    (∀ i, S.agrees i (S.run q x y z ∘ S.wiring i)) ↔ z = S.trace q x y ∧ S.Carries q x y := by
  constructor
  · intro h
    have h₀ : z none = false := h none
    have hz : z = S.trace q x y := by
      funext i
      rcases i with _ | ⟨i, a⟩
      · exact h₀
      · exact (S.gather_iff q x y z h₀ i).mp (h _) a
    refine ⟨hz, fun i => h (some (.inr (.inr i))), fun k => ?_⟩
    have he := (S.exchange_iff q x y z k).mp (h _)
    rw [hz] at he
    exact he
  · rintro ⟨rfl, h₀, h₁⟩ (_ | (i | k | a))
    · rfl
    · exact (S.gather_iff q x y _ rfl i).mpr (fun _ => rfl)
    · exact (S.exchange_iff q x y _ k).mpr (h₁ k)
    · exact h₀ a

variable (F : Type) [Field F]

def kernel (x : (S.control.pair A).obj) (y : D.obj) : F :=
  if S.Carries x.1 x.2 y then 1 else 0

private def check (i : S.Tasks) (z : S.pins i → Bool) : F := if S.agrees i z then 1 else 0

private theorem all_checks :
    (∏ i, S.check F i (S.run q x y z ∘ S.wiring i)) =
      if z = S.trace q x y then S.kernel F (q, x) y else 0 := by
  by_cases he : ∀ i, S.agrees i (S.run q x y z ∘ S.wiring i)
  · obtain ⟨h₁, h₂⟩ := (S.agrees_iff q x y z).mp he
    simp only [check, he, ite_true, Finset.prod_const_one, if_pos h₁, kernel, h₂]
  · have hn := mt (S.agrees_iff q x y z).mpr he
    obtain ⟨i, hi⟩ := not_forall.mp he
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (show S.check F i (S.run q x y z ∘ S.wiring i) = 0 from if_neg hi)]
    simp only [kernel, ← ite_and, hn, ite_false]

def localCost (n : ℕ) := 2 ^ n * (100 + (n + 1)) ^ 8

def globalCost (m n v : ℕ) := m + 100 * 2 ^ n * (n + v + 1)

def cost (v m : S.Levels → ℕ) :=
  8 * ((S.control.pair A).width + D.width + (∑ i, 2 ^ (S.localWidth i)) + 1) +
    36 * (16 + (∑ i, localCost (S.localWidth i)) +
      (∑ k, globalCost (m k) (S.count k) (v k)) + 32 * D.width) + 4 * D.width

/-- One tagged permutation per packet scale suffices. -/
theorem realize {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (v m : S.Levels → ℕ) (hv : ∀ k, S.size k ≤ v k)
    (ht : ∀ k, Radix.Tag F (S.count k) (v k) (m k)) :
    Kernel F u L (S.control.pair A) D (S.kernel F) (S.cost v m) := by
  let c : S.Tasks → ℕ
    | none => 16
    | some (.inl i) => localCost (S.localWidth i)
    | some (.inr (.inl k)) => globalCost (m k) (S.count k) (v k)
    | some (.inr (.inr _)) => 32
  have hc (i) : Weight F (S.check F i) (c i) := by
    rcases i with _ | (i | k | a)
    · exact Weight.dense F Unit _
    · let n := S.localWidth i
      have hg : Cheap F n (n + 1) (gatherIn n) (gatherOut n) (gather n) 8 :=
        Cheap.lookup F n (n + 1) .bit (by omega) (by rw [Format.width_bit]; omega)
      exact hg.weight
    · have he := exchange_weight (S.row k) (ht k) (by simpa [row, Fmt.raw, Format.width] using hv k)
      convert he using 1
      · funext z
        simp only [check, agrees, exchangeCheck, exchange]
        congr 1
      · rfl
    · exact Weight.dense F Bool _
  have hw := Kernel.factors (A := S.control.pair A) (B := D) (L := L) (S.check F) S.wiring
    (fun i => 4 * c i) hu (fun i => Transcript.of_weight hu (hc i))
  have he (a : (S.control.pair A).obj) (b : D.obj) :
      Transcript.weightedSum (S.check F) S.wiring (Sum.elim ((S.control.pair A).code a) (D.code b)) =
        S.kernel F a b := by
    rcases a with ⟨q, x⟩
    have eq (z : S.Hidden → Bool) :
        (∏ i, S.check F i (Sum.elim (Sum.elim ((S.control.pair A).code (q, x)) (D.code b)) z ∘ S.wiring i)) =
          if z = S.trace q x b then S.kernel F (q, x) b else 0 := S.all_checks q x b z F
    unfold Transcript.weightedSum
    simp only [eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [he] at hw
  refine hw.mono ?_
  rw [← Finset.mul_sum, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [c, cost, Hidden, Index, Fintype.card_option, Fintype.card_sigma, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  unfold Format.width
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Channels
end

/-!
# Total cost of reserving all the smaller channels

Global addresses are paid per endpoint. The bit volume, including
dummy packets in the dyadic lists, is bounded by the total capacity
times the number of levels and ports.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Bank

open Coloring
open scoped Classical

variable {A D : Format} (P : Bank A D) (k d : ℕ)

def capacity := ∑ i, 2 ^ P.depth i

theorem port_count (s : ℕ) : Fintype.card (P.Port d s) ≤ d * Fintype.card P.Slot := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : P.AtDepth s, d := Finset.sum_le_sum fun i _ => by
      rw [Fintype.card_fin]; exact min_le_left _ _
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)

theorem level_count : Fintype.card (P.Level k d) ≤ k + 1 :=
  (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)

theorem count_range {n : ℕ} (h : d * Fintype.card P.Slot < 2 ^ n) (i : P.Level k d) :
    1 ≤ P.count k d i ∧ P.count k d i ≤ n := by
  have := i.property
  have hp : 0 < Fintype.card (P.Port d i.1.val) := Fintype.card_pos
  have hc := P.port_count d i.1.val
  exact ⟨Nat.clog_pos (by decide) (by omega), Nat.clog_le_of_le_pow (by omega)⟩

private theorem count_bound (i : P.Level k d) :
    2 ^ (P.count k d i) ≤ 4 * Fintype.card (P.Port d i.1.val) := by
  have := i.property
  have hp : 0 < Fintype.card (P.Port d i.1.val) := Fintype.card_pos
  have h := Transcript.pow_clog_le_twice (x := Fintype.card (P.Port d i.1.val) + 1) (by omega)
  unfold count
  omega

private theorem slot_sum (s : ℕ) :
    (∑ i : P.AtDepth s, 2 ^ P.depth i.val) ≤ P.capacity := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i => s ≤ P.depth i)) Finset.mem_filter_univ
    (fun i => 2 ^ P.depth i)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem level_sum (f : P.Level k d → ℕ) {Q : ℕ} (h : ∀ i, f i ≤ Q) :
    ∑ i, f i ≤ (k + 1) * Q := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] using
    Nat.mul_le_mul_right Q (P.level_count k d)

theorem local_volume :
    (∑ i, 2 ^ P.localWidth k d i) ≤ (k + 1) * (2 * P.capacity) := by
  rw [Fintype.sum_sigma]
  apply P.level_sum k d
  intro i
  simp only [localWidth, pow_succ', ← Finset.mul_sum]
  exact Nat.mul_le_mul_left 2 (P.slot_sum i.1.val)

theorem packet_count :
    (∑ i, 2 ^ P.count k d i) ≤ (k + 1) * (4 * d * Fintype.card P.Slot) := by
  apply P.level_sum k d
  intro i
  rw [mul_assoc]
  exact (P.count_bound k d i).trans (Nat.mul_le_mul_left 4 (P.port_count d i.1.val))

theorem packet_volume :
    (∑ i, 2 ^ P.count k d i * 2 ^ i.1.val) ≤ (k + 1) * (8 * P.capacity) := by
  apply P.level_sum k d
  intro i
  let j := i.1.val
  have ha : Fintype.card (P.Port d j) * 2 ^ j ≤ 2 * P.capacity := by
    simp only [Port, Fintype.card_sigma, Fintype.card_fin, Finset.sum_mul]
    calc
      _ ≤ ∑ s : P.AtDepth j, 2 ^ (P.depth s.val + 1) :=
        Finset.sum_le_sum (fun s _ => P.lanes_fit d j s)
      _ ≤ _ := by simp only [pow_succ', ← Finset.mul_sum]; exact Nat.mul_le_mul_left 2 (P.slot_sum j)
  calc
    _ ≤ 4 * Fintype.card (P.Port d j) * 2 ^ j := Nat.mul_le_mul_right _ (P.count_bound k d i)
    _ ≤ _ := by linarith only [ha]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Bank
end


