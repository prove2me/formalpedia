-- Prove2me | Definitions.hex_fd.hex_42.Def_SQChunk071e
-- name    : SQChunk071e
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:24:14.4901+00:00
-- url     : https://prove2.me/theorems/fd421e1d-5998-5d67-bc42-9c1f95cd2be1
-- title:
--   SQChunk071e
-- statement:
--   SQChunk071e is a chunk in the square-exponent development, the 071 successor importing only the published Def_SQChunk070e module. It develops the station programming and relay transition bounds needed for the shipment bound, within the Assembly.Restore unit.

import Definitions.hex_e9.hex_e8.Def_SQChunk070e

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Assembly.Shipment.Bound -/

/-! # Reuse one old label to program a station or a relay -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Chain.Frame
open scoped Classical

variable {F : Type} (S : Scheme F)

abbrev terminal (e : ℕ) := Format.pair .bit (.pair .bit (.pair (.addr 3) (.addr (1 + e))))

abbrev script := Format.pair .bit (.pair (.pair (.addr S.ℓ) (.addr S.k)) (.vec (1 + S.e) (terminal S.e)))

theorem script_width : (script S).width = 1 + ((S.ℓ + S.k) + 2 ^ (1 + S.e) * (1 + (1 + (3 + (1 + S.e))))) := by
  simp only [script, terminal, Format.width_pair, Format.width_addr, Format.width_vec]
  rw [Format.width_bit, Format.width_addr]

abbrev Script := (script S).obj

namespace Script
variable {S} (a : Script S)

def vacant (S : Scheme F) : Script S := (false, (0, 0), fun _ => (false, false, 0, 0))

def dir {e : ℕ} (j : B (1 + e)) := ((pair e).symm j).1

def channel {e : ℕ} (j : B (1 + e)) := ((pair e).symm j).2

def size (i : B (1 + S.e)) :=
  if (a.2.2 i).1 then (S.decode a.2.1.1).width a.2.1.2 (channel i) else 0

def peer (i : B (1 + S.e)) : Option (B 3 × B 0 × B (1 + S.e)) :=
  if (a.2.2 i).2.1 then some ((a.2.2 i).2.2.1, 0, (a.2.2 i).2.2.2) else none

/-- A total reader lets the decoder use an ordinary integer offset. -/
def read (z : ∀ i, Fin (size a i) → Bool) (j : B (1 + S.e)) (n : ℕ) :=
  if h : n < size a j then z j ⟨n, h⟩ else false

variable [Field F]

def test (z : B (1 + S.e) → ℕ → Bool) : F :=
  let p := S.decode a.2.1.1
  let k := a.2.1.2
  if a.1 then p.value k (fun j i => z (pair S.e (p.direction k j, j)) i.val)
  else if ∀ j n, n < size a (pair S.e (true, j)) →
    z (pair S.e (true, j)) n = z (pair S.e (false, j)) n then 1 else 0

def pattern : Pattern F 3 0 (1 + S.e) where
  width _ := size a
  direction _ := dir
  peer _ := peer a
  value _ z := test a (read a z)

abbrev scheme (S : Scheme F) (m h : ℕ) : Scheme F :=
  ⟨m, 3, h, 0, 1 + S.e, (script S).width, fun i => pattern ((script S).serial.symm i)⟩

end Script

namespace Chain.Frame
variable [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]
  {C : Chain G V} (f : C.Frame) {S} {r : S.format.obj} (p : S.Presentation r G)
  (index : V → V → B 3)
local notation "H" => C.graph

def token (v : G.V) : B S.ℓ × B S.k :=
  let t := p.vertex v
  ((r t.1).2 t.2.1, t.2.2)

def entry (v : V) (j : B (1 + S.e)) : (terminal S.e).obj :=
  if h : ∃ q, f.mark p q = (v, j) then
    match (opposite H h.choose).map (f.mark p) with
    | some (w, i) => (true, true, index v w, i)
    | none => (true, false, 0, 0)
  else (false, false, 0, 0)

def encode (v : V) : Script S :=
  (decide (v ∈ Set.range C.owner), Function.extend C.owner (token p) (fun _ => (0, 0)) (f.root v),
    f.entry p index v)

theorem token_eq (v : V) (u : G.V) (hu : f.root v = C.owner u) :
    (f.encode p index v).2.1 = token p u := by
  unfold encode
  rw [hu, f.one.extend_apply]

theorem entry_eq (hd : p.Directed) (q : (H).End) :
    f.entry p index ((H).station q) (f.lane p q) =
      match (opposite H q).map (f.mark p) with
      | some (w, i) => (true, true, index ((H).station q) w, i)
      | none => (true, false, 0, 0) := by
  have h : ∃ z, f.mark p z = ((H).station q, f.lane p q) := ⟨q, rfl⟩
  rw [entry, dif_pos h, f.contacts p hd (q' := q) h.choose_spec]

theorem marked (v : V) (j : B (1 + S.e)) :
    (f.entry p index v j).1 = true ↔ ∃ q, f.mark p q = (v, j) := by
  unfold entry
  split
  · rename_i h
    split <;> exact iff_of_true rfl h
  · exact iff_of_false Bool.false_ne_true (by assumption)

theorem old_at (q : (H).End) : (f.old p q).1.1 = p.vertex (G.station (f.ref q)) := by
  unfold old
  obtain ⟨⟨u, i⟩, he⟩ := G.portEquiv.surjective (f.ref q)
  rw [← he, Scheme.Seating.ends_at, G.station_port]; rfl

theorem dir_lane (q : (H).End) : Script.dir (f.lane p q) = q.isRight :=
  congrArg Prod.fst ((pair S.e).symm_apply_apply _)

theorem length (q : (H).End) :
    Script.size (f.encode p index ((H).station q)) (f.lane p q) = S.width r (f.old p q).1 := by
  have active := (f.marked p index _ _).mpr ⟨q, rfl⟩
  change ((f.encode p index ((H).station q)).2.2 (f.lane p q)).1 = true at active
  rw [Script.size, if_pos active, f.token_eq p index _ _ (f.anchor q)]
  unfold Scheme.width Scheme.pattern token
  rw [old_at]
  simp only [Script.channel, lane, Equiv.symm_apply_apply]

theorem ordinal (q : (H).End) :
    f.offset p q < Script.size (f.encode p index ((H).station q)) (f.lane p q) := by
  rw [length]; exact (f.old p q).2.isLt

theorem used (hd : p.Directed) (v : V) (j : B (1 + S.e)) (n : ℕ)
    (hn : n < Script.size (f.encode p index v) j) :
    ∃ q, f.mark p q = (v, j) ∧ f.offset p q = n := by
  have ha : (f.entry p index v j).1 = true := by
    by_contra h
    simp [Script.size, encode, h] at hn
  obtain ⟨q, hq⟩ := (f.marked p index v j).mp ha
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
  rw [length] at hn
  exact f.covers p hd q n hn

theorem peer_used {v : V} {j : B (1 + S.e)}
    (hn : Script.peer (f.encode p index v) j ≠ none) : ∃ q, f.mark p q = (v, j) := by
  by_contra h
  simp [Script.peer, encode, entry, h] at hn

end Chain.Frame
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Checking the truth table of a restored station -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Chain.Frame
open Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]
  {C : Chain G V} (f : C.Frame) {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G)
  (index : V → V → B 3)
local notation "H" => C.graph

theorem lane_pass (t : C.Turn) (b : Bool) :
    f.lane p (C.relay t b) = pair S.e (b, (p.toSeating.ends (f.fromTurn t)).1.2) := by
  rw [lane, C.side_relay t b, old, pass]

theorem offset_pass (t : C.Turn) (b : Bool) :
    f.offset p (C.relay t b) = (p.toSeating.ends (f.fromTurn t)).2.val := by
  rw [offset, old, pass]

def listener (z : B (1 + S.e) → ℕ → Bool) (q : (H).End) := z (f.lane p q) (f.offset p q)

private theorem relay_test (hd : p.Directed) (v : V) (hv : v ∉ Set.range C.owner)
    (z : B (1 + S.e) → ℕ → Bool) :
    (∀ j n, n < Script.size (f.encode p index v) (pair S.e (true, j)) →
      z (pair S.e (true, j)) n = z (pair S.e (false, j)) n) ↔
    ∀ t, C.joint t = v → f.listener p z (C.relay t true) = f.listener p z (C.relay t false) := by
  constructor
  · intro hs t ht
    have hn := f.ordinal p index (C.relay t true)
    rw [C.station_relay, ht, lane_pass, offset_pass] at hn
    simp only [listener, lane_pass, offset_pass]
    exact hs _ _ hn
  · intro hs j n hn
    obtain ⟨q, hq, hm⟩ := f.used p index hd v _ _ hn
    obtain ⟨he, hl⟩ := Prod.mk.inj hq
    rcases C.cases_end q with ⟨i, rfl⟩|⟨t, b, rfl⟩
    · exact (hv ⟨_, (C.station_original i).symm.trans he⟩).elim
    rw [C.station_relay] at he
    rw [lane_pass] at hl
    rw [offset_pass] at hm
    obtain ⟨_, hj⟩ := Prod.mk.inj ((pair _).injective hl)
    simpa only [listener, lane_pass, offset_pass, hj, hm] using hs t he

theorem eval_script (hd : p.Directed) (v : V) (z : B (1 + S.e) → ℕ → Bool) :
    Script.test (f.encode p index v) z = value H v (f.listener p z) := by
  rw [C.test]
  by_cases hv : v ∈ Set.range C.owner
  · obtain ⟨u, rfl⟩ := hv
    have no (t : C.Turn) : C.joint t ≠ C.owner u := by
      intro he; exact f.away t (he.symm ▸ f.fix u)
    have empty (t : C.Turn) (ht : C.joint t = C.owner u) :
        f.listener p z (C.relay t true) = f.listener p z (C.relay t false) := (no t ht).elim
    rw [if_pos empty, mul_one, prod_eq_single (⟨u, rfl⟩ : {w // C.owner w = C.owner u})]
    · have yes : (f.encode p index (C.owner u)).1 = true := decide_eq_true ⟨u, rfl⟩
      rw [Script.test, if_pos yes, token_eq _ _ _ _ _ (f.fix u)]
      let a : S.LocalPin r (p.vertex u) → Bool := fun i =>
        z (pair S.e (S.direction r (p.vertex u, i.1), i.1)) i.2.val
      change S.table r (p.vertex u) a = _
      rw [p.sample]
      apply congrArg (Transcript.sample (G.table u))
      funext i
      change a (p.pin u i) = f.listener p z (C.original (G.portEquiv ⟨u, i⟩))
      rw [listener, lane, offset, C.side_original, old, orig, ← hd, Scheme.Seating.ends_at]
      rfl
    · exact fun i _ hi => (hi (Subtype.ext (f.one i.property))).elim
    · simp
  · have no : ¬(f.encode p index v).1 = true := by simpa [encode] using hv
    have eq : (∏ w : {w // C.owner w = v}, value G w (f.listener p z ∘ C.original)) = 1 :=
      prod_eq_one fun i _ => (hv ⟨i.val, i.property⟩).elim
    rw [eq, one_mul, Script.test, if_neg no]
    exact if_congr (f.relay_test p index hd v hv z) rfl rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Chain.Frame
end

/-! # Reading the directed chains from their local records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]
  {C : Chain G V} (f : C.Frame) {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G)
  {m h : ℕ} (out : (Script.scheme S m h).format.obj)
local notation "H" => C.graph
local notation "U" => Script.scheme S m h

structure Written where
  vertex : V ↪ (U).Vtx
  index : V → V → B 3
  dir : p.Directed
  code : ∀ v, (U).pattern out (vertex v) = Script.pattern (f.encode p index v)
  idle : ∀ v ∉ Set.range vertex, (U).pattern out v = Script.pattern (Script.vacant S)
  nav : ∀ (i : C.Edge) (b : Bool),
    let v := endpoint H i b
    let w := endpoint H i (!b)
    ((out (vertex v).1).1 (index v w), (vertex v).2.1, 0) = vertex w

namespace Written
variable {f p out} (a : Written f p out)

def span (q : (H).End) : (U).Span := (a.vertex ((H).station q), f.lane p q)

theorem width (v : V) (j : B (1 + S.e)) :
    (U).width out (a.vertex v, j) = Script.size (f.encode p a.index v) j := by
  unfold Scheme.width; rw [a.code]; rfl

theorem size (q : (H).End) : (U).width out (a.span q) = S.width r (f.old p q).1 := by
  unfold span; rw [width, Chain.Frame.length]

theorem side (q : (H).End) : (U).direction out (a.span q) = q.isRight := by
  unfold span Scheme.direction; rw [a.code]
  exact f.dir_lane p q

def address (v : V) (i : (H).Port v) : (U).LocalPin out (a.vertex v) :=
  let e := (H).portEquiv ⟨v, i⟩
  ⟨f.lane p e, ⟨f.offset p e, by
    rw [a.width]
    exact (f.ordinal p a.index e).trans_eq (congrArg (fun w => Script.size (f.encode p a.index w) (f.lane p e)) ((H).station_port ⟨v, i⟩))⟩⟩

theorem bijective (v : V) : Function.Bijective (a.address v) := by
  constructor
  · intro i j he
    have ht : (H).portEquiv ⟨v, i⟩ = (H).portEquiv ⟨v, j⟩ := by
      apply f.mark_inj p _ (congrArg (fun z => z.2.val) he)
      refine Prod.ext ?_ (congrArg Sigma.fst he)
      exact ((H).station_port ⟨v, i⟩).trans ((H).station_port ⟨v, j⟩).symm
    exact eq_of_heq (Sigma.mk.inj ((H).portEquiv.injective ht)).2
  · rintro ⟨j, n⟩
    obtain ⟨e, he, hn⟩ := f.used p a.index a.dir v j n.val (n.isLt.trans_eq (a.width v j))
    obtain ⟨hv, hj⟩ := Prod.mk.inj he
    obtain ⟨⟨u, i⟩, rfl⟩ := (H).portEquiv.surjective e
    rw [Diagram.station_port] at hv
    change u = v at hv
    subst u
    exact ⟨i, Sigma.ext hj ((Fin.heq_ext_iff (congrArg (fun j => (U).width out (a.vertex v, j)) hj)).mpr hn)⟩

private theorem eval_pattern (b : Script S) (q : Pattern F 3 0 (1 + S.e)) (hq : q = Script.pattern b)
    (j : B 0) (x : ∀ i, Fin (q.width j i) → Bool) :
    q.value j x = Script.test b (fun i n => if h : n < q.width j i then x i ⟨n, h⟩ else false) :=
  by subst q; rfl

def seating : (U).Seating out H where
  vertex := a.vertex
  pin v := Equiv.ofBijective _ (a.bijective v)
  cover q := by
    by_contra hv
    have hn := Nat.zero_lt_of_lt q.2.isLt
    unfold Scheme.width at hn
    rw [a.idle _ hv] at hn
    exact Nat.not_lt_zero _ hn
  sample v x := by
    let z (i : B (1 + S.e)) (n : ℕ) :=
      if t : n < (U).width out (a.vertex v, i) then x ⟨i, ⟨n, t⟩⟩ else false
    have hw : (U).table out (a.vertex v) x = Script.test (f.encode p a.index v) z :=
      eval_pattern _ _ (a.code v) _ (fun i j => x ⟨i, j⟩)
    rw [hw, f.eval_script p a.index a.dir]
    apply congrArg (Transcript.sample ((H).table v))
    funext i
    change z (a.address v i).1 (a.address v i).2.val = x (a.address v i)
    unfold z
    rw [dif_pos (a.address v i).2.isLt]
  vacant v hv x := by
    unfold Scheme.table
    rw [eval_pattern _ _ (a.idle v hv)]
    simp [Script.test, Script.vacant, Script.size]

theorem ends (q : (H).End) :
    (a.seating.ends q).1 = a.span q ∧ (a.seating.ends q).2.val = f.offset p q := by
  obtain ⟨⟨v, i⟩, rfl⟩ := (H).portEquiv.surjective q
  rw [Scheme.Seating.ends_at, span, Diagram.station_port]
  exact ⟨rfl, rfl⟩

end Written
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Recovering all internal and exposed spans from the short record -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Written
open Coloring Chain.Frame
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {V : Type} [Fintype V]
  {C : Chain G V} {f : C.Frame} {S : Scheme F} {r : S.format.obj} {p : S.Presentation r G}
  {m h : ℕ} {out : (Script.scheme S m h).format.obj} (a : Written f p out)
local notation "H" => C.graph
local notation "U" => Script.scheme S m h

theorem peer (q : (H).End) : (U).peer out (a.span q) = (opposite H q).map a.span := by
  unfold Scheme.peer span
  rw [a.code]
  change (Script.peer (f.encode p a.index ((H).station q)) (f.lane p q)).map _ = _
  let pin (v : (terminal S.e).obj) : Option (B 3 × B 0 × B (1 + S.e)) :=
    if v.2.1 then some (v.2.2.1, 0, v.2.2.2) else none
  change (pin (f.entry p a.index ((H).station q) (f.lane p q))).map _ = _
  rw [f.entry_eq p a.index a.dir q]
  rcases either q with ⟨i, rfl⟩|⟨e, b, rfl⟩
  · cases i <;> rfl
  rw [opposite_tip]
  change some (((out (a.vertex ((H).station (tip H e b))).1).1
      (a.index ((H).station (tip H e b)) ((H).station (tip H e (!b)))),
      (a.vertex ((H).station (tip H e b))).2.1, 0), _) =
      some (a.vertex ((H).station (tip H e (!b))), _)
  rw [station_tip, station_tip, a.nav]
  rfl

private theorem source {q : (U).Span} (he : (U).peer out q ≠ none) :
    ∃ z, a.span z = q := by
  obtain ⟨v, j⟩ := q
  unfold Scheme.peer at he
  by_cases hv : v ∈ Set.range a.vertex
  · obtain ⟨z, rfl⟩ := hv
    rw [a.code] at he
    have hj : Script.peer (f.encode p a.index z) j ≠ none := by
      intro ht
      apply he
      change (Script.peer (f.encode p a.index z) j).map _ = none
      rw [ht]; rfl
    obtain ⟨q, hq⟩ := f.peer_used p a.index hj
    exact ⟨q, congrArg (fun t => (a.vertex t.1, t.2)) hq⟩
  · rw [a.idle _ hv] at he
    exact (he rfl).elim

theorem internal_size (e : C.Edge) (b : Bool) :
    (U).width out (a.span (tip H e b)) = S.width r (p.wirePin e.1 false).1 := by
  rw [a.size, old_tip]
  cases f.leg e b
  · rfl
  · exact (p.proper _ _ (p.internal _).1).2.1.symm

theorem offset_tip (e : C.Edge) (b : Bool) :
    f.offset p (tip H e b) = (p.wirePin e.1 false).2.val := by
  rw [offset, old_tip]
  cases f.leg e b
  · rfl
  · exact (p.internal _).2.symm

include a in
theorem proper : (U).Proper out := by
  intro i j he
  obtain ⟨q, rfl⟩ := a.source (q := i) (by rw [he]; simp)
  rw [peer] at he
  rcases either q with ⟨k, rfl⟩|⟨e, b, rfl⟩
  · cases k <;> cases he
  rw [opposite_tip, Option.map_some, Option.some.injEq] at he
  subst j
  rw [peer, opposite_tip, Bool.not_not, a.internal_size, a.internal_size, a.side, a.side, side_tip, side_tip]
  exact ⟨rfl, rfl, by cases b <;> decide⟩

def presentation : (U).Presentation out H where
  toSeating := a.seating
  proper := a.proper
  internal e := by
    change (U).Joins out (a.seating.ends (tip H e false)) (a.seating.ends (tip H e true))
    constructor
    · rw [(a.ends _).1, (a.ends _).1, peer, opposite_tip]; rfl
    · rw [(a.ends _).2, (a.ends _).2, offset_tip, offset_tip]
  input i := by rw [(a.ends _).1, peer]; rfl
  output i := by rw [(a.ends _).1, peer]; rfl

theorem directed : a.presentation.Directed := by
  intro t
  exact (congrArg ((U).direction out) (a.ends t).1).trans (a.side t)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Written
end

section
/-!
# Cost scales for payload movement

The address length occurs in the cost per host and contact.
The charges per span and per payload bit use only short widths.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Shipment
open BatchDescent.Phase

structure Size where
  m : ℕ
  V : ℕ
  k : ℕ
  m' : ℕ
  V' : ℕ
  k' : ℕ
  p : ℕ
  l : ℕ
  n : ℕ
  W : ℕ
  w : ℕ
  v : ℕ

namespace Size
variable (i : Size)
abbrev outer := 1000 + i.W + i.k + i.k'
abbrev short := 1000 + i.W + i.k + i.k' + i.p + i.l + i.n
abbrev long := i.short + i.m + i.m' + i.w + i.v
abbrev hosts := 2 ^ i.m + 2 ^ i.m'
abbrev links := i.hosts * 2 ^ i.p
abbrev slots := i.links * 2 ^ i.n
abbrev volume := i.V + i.V'
abbrev q := max i.k i.k'
abbrev height := PeerLayout.height i.m i.k i.m' i.k' i.p
abbrev bound (s : ℕ) := i.links * i.long ^ s + i.slots * i.short ^ s

theorem outer_two : 2 ≤ i.outer := by unfold outer; omega
theorem outer_le : i.outer ≤ i.short := by unfold outer short; omega
theorem two : 2 ≤ i.short := by unfold short; omega
theorem le_long : i.short ≤ i.long := by unfold long; omega
theorem two_long : 2 ≤ i.long := i.two.trans i.le_long

end Size

abbrev Short := Poly Size.short
abbrev Long := Poly Size.long
def Work (f : Size → ℕ) := ∃ s : ℕ, ∀ i, f i ≤ i.bound s

variable {f g : Size → ℕ}
theorem Short.long (h : Short f) : Long f := h.grow Size.le_long

theorem num (s : ℕ) : Short (fun _ => s) := OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Poly.const Size.two s
theorem k : Short Size.k := Poly.of_le Size.two (fun i => by unfold Size.short; omega)
theorem k' : Short Size.k' := Poly.of_le Size.two (fun i => by unfold Size.short; omega)
theorem q : Short Size.q := (k.add k').mono (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))
theorem p : Short Size.p := Poly.of_le Size.two (fun i => by unfold Size.short; omega)
theorem l : Short Size.l := Poly.of_le Size.two (fun i => by unfold Size.short; omega)
theorem n : Short Size.n := Poly.of_le Size.two (fun i => by unfold Size.short; omega)
theorem rate : Short Size.W := Poly.of_le Size.two (fun i => by unfold Size.short; omega)
theorem m : Long Size.m := Poly.of_le Size.two_long (fun i => by unfold Size.long; omega)
theorem m' : Long Size.m' := Poly.of_le Size.two_long (fun i => by unfold Size.long; omega)
theorem w : Long Size.w := Poly.of_le Size.two_long (fun i => by unfold Size.long; omega)
theorem v : Long Size.v := Poly.of_le Size.two_long (fun i => by unfold Size.long; omega)

namespace Work

theorem mono (hf : Work f) (h : ∀ i, g i ≤ f i) : Work g :=
  let ⟨s, hs⟩ := hf
  ⟨s, fun i => (h i).trans (hs i)⟩

theorem add (hf : Work f) (hg : Work g) : Work (fun i => f i + g i) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨max s t + 1, fun i => (Nat.add_le_add (hs i) (ht i)).trans ?_⟩
  unfold Size.bound
  rw [add_add_add_comm, ← mul_add, ← mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Poly.pow_sum i.two_long ..))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.two ..))

theorem mul (hf : Work f) (hg : Short g) : Work (fun i => f i * g i) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg.bound
  refine ⟨s + t, fun i => (Nat.mul_le_mul (hs i) (ht i)).trans ?_⟩
  unfold Size.bound
  rw [add_mul, mul_assoc i.links, mul_assoc i.slots, pow_add, pow_add]
  gcongr
  exact i.le_long

theorem scale (hf : Work f) (hg : Short g) : Work (fun i => g i * f i) :=
  (hf.mul hg).mono fun _ => (mul_comm ..).le

theorem links (hf : Long f) : Work (fun i => i.links * f i) :=
  let ⟨s, hs⟩ := hf.bound
  ⟨s, fun i => (Nat.mul_le_mul_left _ (hs i)).trans (Nat.le_add_right ..)⟩

theorem slots : Work Size.slots := ⟨0, fun i => by simp only [Size.bound, pow_zero, mul_one]; omega⟩
end Work

/-- An exterior bit only pays for the two payload depths and the routing price. -/
abbrev Outer := Poly Size.outer

theorem outer_num (s : ℕ) : Outer (fun _ => s) := OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Poly.const Size.outer_two s
theorem outer_k : Outer Size.k := Poly.of_le Size.outer_two (fun i => by unfold Size.outer; omega)
theorem outer_k' : Outer Size.k' := Poly.of_le Size.outer_two (fun i => by unfold Size.outer; omega)
theorem outer_q : Outer Size.q :=
  (outer_k.add outer_k').mono fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)
theorem outer_rate : Outer Size.W := Poly.of_le Size.outer_two (fun i => by unfold Size.outer; omega)

def Heavy (f : Size → ℕ) := ∃ s : ℕ, ∀ i, f i ≤ i.bound s + i.volume * i.outer ^ s

theorem Work.heavy (h : Work f) : Heavy f :=
  let ⟨s, hs⟩ := h
  ⟨s, fun i => (hs i).trans (Nat.le_add_right ..)⟩

namespace Heavy
theorem mono (hf : Heavy f) (h : ∀ i, g i ≤ f i) : Heavy g :=
  let ⟨s, hs⟩ := hf
  ⟨s, fun i => (h i).trans (hs i)⟩

theorem add (hf : Heavy f) (hg : Heavy g) : Heavy (fun i => f i + g i) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨max s t + 1, fun i => (Nat.add_le_add (hs i) (ht i)).trans ?_⟩
  unfold Size.bound
  rw [add_add_add_comm, add_add_add_comm (i.links * _ ^ s), ← mul_add, ← mul_add, ← mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Poly.pow_sum i.two_long ..))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.two ..)))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.outer_two ..))

theorem mul (hf : Heavy f) (hg : Outer g) : Heavy (fun i => f i * g i) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg.bound
  refine ⟨s + t, fun i => (Nat.mul_le_mul (hs i) (ht i)).trans ?_⟩
  unfold Size.bound
  rw [add_mul, add_mul]
  simp only [mul_assoc, pow_add]
  gcongr
  · exact i.outer_le.trans i.le_long
  · exact i.outer_le

theorem scale (hf : Heavy f) (hg : Outer g) : Heavy (fun i => g i * f i) :=
  (hf.mul hg).mono fun _ => (mul_comm ..).le

theorem volume : Heavy Size.volume := ⟨0, fun i => by rw [pow_zero, mul_one]; exact Nat.le_add_left ..⟩
end Heavy
end OAI.LinearAlgebra.MatrixExponent.Assembly.Shipment
end

/-! # Counting the endpoint tables and fragment records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Shipment
open Coloring Finset
open scoped Classical

namespace Size
variable (i : Size)
abbrev bank := payloadBank i.m i.V i.k i.m' i.V' i.k'
abbrev channels := i.bank.channels i.q (2 ^ i.p)
abbrev endpts := i.bank.Endpoint i.q (2 ^ i.p)
abbrev gates := 2 ^ i.p * 2 ^ i.n

theorem levels : ∀ a, i.bank.depth a ≤ i.q := by
  rintro (a|a)
  · exact (Nat.lt_succ_iff.mp a.1.isLt).trans (le_max_left ..)
  · exact (Nat.lt_succ_iff.mp a.1.isLt).trans (le_max_right ..)

theorem rows : Fintype.card i.endpts ≤ (i.q + 1) ^ 2 * i.hosts := by
  change Fintype.card (Σ j : i.bank.Level i.q (2 ^ i.p), i.bank.AtDepth j.1.val) ≤ _
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : i.bank.Level i.q (2 ^ i.p), Fintype.card i.bank.Slot :=
      sum_le_sum fun _ _ => Fintype.card_subtype_le _
    _ = Fintype.card (i.bank.Level i.q (2 ^ i.p)) * Fintype.card i.bank.Slot := by simp
    _ ≤ (i.q + 1) * ((i.q + 1) * i.hosts) := Nat.mul_le_mul (i.bank.level_count ..) (bank_slots ..)
    _ = _ := by rw [pow_two, mul_assoc]

theorem sends : 2 ^ i.p ≤ i.gates := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
theorem receives : 2 ^ i.n ≤ i.gates := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
theorem gate_pos : 0 < i.gates := (Nat.two_pow_pos _).trans_le i.sends

theorem fragment : (Fragments.Input i.l i.p i.n).width ≤ i.gates * (i.l + (i.p + 3 * i.l)) := by
  simp only [Fragments.Input, Fragments.Entry, Intervals.span, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [mul_add i.gates]
  refine Nat.add_le_add (Nat.mul_le_mul_right _ i.sends) (Nat.mul_le_mul i.receives ?_)
  omega

theorem item : (Payload.Script.item i.l i.p i.n).width ≤ i.gates * (i.l + (i.p + 3 * i.l) + i.l) := by
  rw [Payload.Script.item, Format.width_pair, Format.width_addr, mul_add i.gates]
  exact Nat.add_le_add i.fragment (Nat.le_mul_of_pos_left _ i.gate_pos)
end Size

theorem host_gates : Work (fun i => i.hosts * i.gates) :=
  Work.slots.mono (fun _ => (mul_assoc ..).symm.le)

theorem slot_gates : Work (fun i => Fintype.card i.bank.Slot * i.gates) :=
  (host_gates.scale (q.add (num 1))).mono fun _ =>
    (Nat.mul_le_mul_right _ (bank_slots ..)).trans_eq (mul_assoc ..)

theorem end_gates : Work (fun i => Fintype.card i.endpts * i.gates) :=
  (host_gates.scale ((q.add (num 1)).pow 2)).mono fun i =>
    (Nat.mul_le_mul_right _ i.rows).trans_eq (mul_assoc ..)

private theorem fixed_width {J : Type} [Fintype J] (A : Format) :
    (Fmt.pi (fun _ : J => A)).width = Fintype.card J * A.width := by simp

private theorem packed {f : Size → ℕ} (hf : Work (fun i => f i * i.gates)) :
    Work (fun i => f i * (Fragments.Input i.l i.p i.n).width) :=
  (hf.mul (l.add (p.add ((num 3).mul l)))).mono fun i =>
    (Nat.mul_le_mul_left _ i.fragment).trans_eq (mul_assoc ..).symm

theorem distribution :
    Work (fun i => i.bank.distributionCost i.q (2 ^ i.p) i.l i.p i.n) := by
  have ha : Work (fun i => (i.bank.records i.l i.p i.n).width) :=
    (packed slot_gates).mono (fun _ => (fixed_width _).le)
  have hb : Work (fun i => (i.bank.copies i.q (2 ^ i.p) i.l i.p i.n).width) :=
    (packed end_gates).mono (fun _ => (fixed_width _).le)
  have hc : Short (fun i => (100 + (i.n + 4 * i.l + 2 * i.p + i.q + 2)) ^ 118) :=
    ((num 100).add ((((n.add ((num 4).mul l)).add ((num 2).mul p)).add q).add (num 2))).pow 118
  refine ((ha.add (hb.scale (num 2))).scale (num 4)).add ?_
  refine ((end_gates.mul hc).scale (num 4)).mono fun i => ?_
  have e : 2 ^ max i.p i.n ≤ i.gates := by
    change 2 ^ max i.p i.n ≤ 2 ^ i.p * 2 ^ i.n
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (max_le (Nat.le_add_right ..) (Nat.le_add_left ..))
  rw [mul_left_comm _ 4, mul_assoc (Fintype.card i.endpts)]
  gcongr

end OAI.LinearAlgebra.MatrixExponent.Assembly.Shipment
end

/-! # Bounding the dyadic routing commands -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Shipment
open Coloring Finset
open scoped Classical

theorem height : Long Size.height := by
  have hm : Long (fun i => max i.m i.m') := (m.add m').mono fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)
  exact ((hm.add (Short.long (q.add (num 1)).clog)).add p.long).add (num 2).long

private theorem pow_height (i : Size) : 2 ^ i.height ≤ i.links * (8 * (i.q + 1)) := by
  have hm : 2 ^ max i.m i.m' ≤ i.hosts := by
    rcases max_choice i.m i.m' with h|h
    · rw [h]; exact Nat.le_add_right ..
    · rw [h]; exact Nat.le_add_left ..
  calc
    _ = 2 ^ max i.m i.m' * 2 ^ Nat.clog 2 (i.q + 1) * 2 ^ i.p * 4 := by
      unfold Size.height PeerLayout.height PeerLayout.bits; rw [pow_add, pow_add, pow_add]; rfl
    _ ≤ i.hosts * (2 * (i.q + 1)) * 2 ^ i.p * 4 := by gcongr; exact Transcript.pow_clog_le_twice (by omega)
    _ = _ := by unfold Size.links; ring

private theorem addresses {f : Size → ℕ} (hf : Long f) : Work (fun i => 2 ^ i.height * f i) :=
  (Work.links ((Short.long ((num 8).mul (q.add (num 1)))).mul hf)).mono fun i =>
    (Nat.mul_le_mul_right _ (pow_height i)).trans_eq (mul_assoc ..)

private theorem peers : Work (fun i => PeerLayout.size i.m i.k i.m' i.k' i.p i.l) := by
  have h := (((num 101).long.add ((num 5).long.mul height)).add l.long).pow 134
  exact (addresses h).scale ((num 16).mul (q.add (num 2)))

private theorem columns : Heavy (fun i => (Fmt.payload i.m i.V i.k).width) := by
  refine ((Heavy.volume.scale (outer_num 2)).scale (outer_k.add (outer_num 1))).mono fun i => ?_
  exact (Fmt.width_payload ..).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right ..)))

private theorem columns' : Heavy (fun i => (Fmt.payload i.m' i.V' i.k').width) := by
  refine ((Heavy.volume.scale (outer_num 2)).scale (outer_k'.add (outer_num 1))).mono fun i => ?_
  exact (Fmt.width_payload ..).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left ..)))

private theorem cap : Heavy (fun i => i.bank.capacity) :=
  (columns.add columns').mono (fun _ => (bank_capacity ..).le)

private theorem locals : Heavy (fun i => ∑ a, 2 ^ i.channels.localWidth a) :=
  ((cap.scale (outer_num 2)).scale (outer_q.add (outer_num 1))).mono fun i => i.bank.local_volume i.q (2 ^ i.p)

private theorem labels : Work (fun i => ∑ a, 2 ^ i.channels.count a * i.channels.count a) := by
  refine ((addresses height).scale (q.add (num 1))).mono fun i => ?_
  calc
    _ ≤ ∑ _a : i.bank.Level i.q (2 ^ i.p), 2 ^ i.height * i.height := by
      refine sum_le_sum fun j _ => ?_
      have h := PeerLayout.count_bound le_rfl j
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) h
    _ = Fintype.card (i.bank.Level i.q (2 ^ i.p)) * (2 ^ i.height * i.height) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (i.bank.level_count ..)

/-- Charge a pointer to the larger of the requested and local widths.
Only the latter branch can involve the exterior-bit count. -/
private theorem split_bound {A D : Format} (S : Channels A D) (j k : ℕ)
    (hk : ∀ i, S.localWidth i ≤ k) :
    S.expandCost (fun _ => j) ≤ 4 * (Fintype.card S.I * 2 ^ j * (100 + 4 * j) ^ 101 +
      (∑ i, 2 ^ S.localWidth i) * (100 + 4 * k) ^ 101 + (∑ i, 2 ^ S.count i * S.count i) + D.width) := by
  have step (i : S.I) : Channels.pointerCost j (S.localWidth i) ≤
      4 * (2 ^ j * (100 + 4 * j) ^ 101 + 2 ^ S.localWidth i * (100 + 4 * k) ^ 101) := by
    unfold Channels.pointerCost
    apply Nat.mul_le_mul_left
    rcases le_total (S.localWidth i) j with h|h
    · rw [max_eq_left h]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans (Nat.le_add_right ..)
    · rw [max_eq_right h]
      have := hk i
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans (Nat.le_add_left ..)
  have ht := sum_le_sum (s := univ) (fun i _ => step i)
  simp only [← mul_sum, sum_add_distrib, ← sum_mul, sum_const, card_univ, smul_eq_mul] at ht
  rw [← mul_assoc (2 ^ j), mul_comm (2 ^ j) (Fintype.card S.I)] at ht
  let U := Format.pair (Fmt.pi (fun i => Perm (S.count i))) (Fmt.raw D.pins)
  change (∑ i, Channels.pointerCost j (S.localWidth i)) + 4 * U.width ≤ _
  rw [show U.width = (∑ i, 2 ^ S.count i * S.count i) + D.width by simp [U]]
  omega

private theorem expand : Heavy (fun i => i.channels.expandCost (fun _ => i.n)) := by
  have ha : Work (fun i => Fintype.card i.channels.I * 2 ^ i.n) :=
    end_gates.mono fun i => Nat.mul_le_mul_left _ i.receives
  have hj := ha.mul (((num 100).add ((num 4).mul n)).pow 101)
  have ht := ((outer_num 100).add ((outer_num 4).mul (outer_q.add (outer_num 1)))).pow 101
  refine ((((hj.heavy.add (locals.mul ht)).add labels.heavy).add columns').scale (outer_num 4)).mono fun i => ?_
  exact split_bound i.channels _ _ (fun j => Nat.succ_le_succ (i.levels j.2.val))

theorem command : Heavy (fun i => Payload.Script.commandCost i.m i.V i.k i.m' i.V' i.k' (2 ^ i.p) i.p i.l i.n) :=
  (distribution.heavy.add (peers.heavy.add (columns'.scale ((outer_num 8000).mul
    (outer_k'.add (outer_num 2)))))).add expand

end OAI.LinearAlgebra.MatrixExponent.Assembly.Shipment
end

/-!
# Uniform cost of moving exterior payloads

The cost per payload bit is polynomial in the short widths. The
full host addresses occur only in a term charged per contact.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Shipment
open Coloring

namespace Size
variable (i : Size)
abbrev cap := (Payload.Script.item i.l i.p i.n).width + i.v
def control := Payload.Script.cost i.m i.k i.m' i.k' i.p i.l i.cap
  (i.W * (2 ^ i.m * i.cap)) (i.W * (2 ^ i.m' * i.cap))
def payload := 500000 * ((102 + i.q) ^ 8 + i.W) * (i.q + 1) ^ 2*
  (1 + i.volume + 2 ^ i.p * i.hosts * (i.v + i.w + 1))

theorem links_pos : 0 < i.links := by unfold links hosts; positivity
theorem host_links : i.hosts ≤ i.links := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

end Size

private theorem names {f : Size → ℕ} (h : Long f) : Work (fun i => i.hosts * f i) :=
  (Work.links h).mono fun i => Nat.mul_le_mul_right _ i.host_links

private theorem threshold : Work (fun i => i.hosts * i.cap) := by
  have g := ((l.add (p.add ((num 3).mul l))).add l)
  refine ((host_gates.mul g).add (names v)).mono fun i => ?_
  unfold Size.cap
  rw [mul_add]
  exact Nat.add_le_add_right ((Nat.mul_le_mul_left _ i.item).trans_eq (mul_assoc ..).symm) _

private theorem control : Work Size.control := by
  have mail : Work (fun i => i.W * (2 ^ i.m * i.cap) + i.W * (2 ^ i.m' * i.cap)) :=
    (threshold.scale rate).mono fun i => by unfold Size.hosts; rw [add_mul, mul_add i.W]
  have cost := (((((num 101).long.add m).add m').add l.long).add k'.long).pow 60
  have prep : Work (fun i => i.hosts * (i.cap + (101 + i.m + i.m' + i.l + i.k') ^ 60)) :=
    (threshold.add (names cost)).mono fun _ => by rw [mul_add]
  have shift : Work (fun i => 2 ^ (i.m + i.p) * (i.m' + i.p)) := by
    refine (Work.links (m'.add p.long)).mono fun i => ?_
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  exact ((mail.add prep).add shift).scale ((num 50000).mul ((k.add k').add (num 2)))

private theorem payload : Heavy Size.payload := by
  have one : Work (fun _ => 1) := (Work.links (num 1).long).mono (fun i => by rw [mul_one]; exact i.links_pos)
  have long : Work (fun i => 2 ^ i.p * i.hosts * (i.v + i.w + 1)) := by
    refine (Work.links ((v.add w).add (num 1).long)).mono fun i => ?_
    rw [mul_comm (2 ^ i.p) i.hosts]
  exact ((one.heavy.add Heavy.volume).add long.heavy).scale
    (((outer_num 500000).mul ((((outer_num 102).add outer_q).pow 8).add outer_rate)).mul
      ((outer_q.add (outer_num 1)).pow 2))

theorem total : Heavy (fun i => i.control +
    Payload.Script.commandCost i.m i.V i.k i.m' i.V' i.k' (2 ^ i.p) i.p i.l i.n + i.payload) :=
  (control.heavy.add command).add payload

end OAI.LinearAlgebra.MatrixExponent.Assembly.Shipment

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Prices
open Assembly

theorem shipment_le : ∃ K : ℕ, ∀ (F : Type) [Field F] (W : Prices F)
    (size m V k m' V' k' p l n : ℕ),
    let s := 1000 + W.W + k + k' + p + l + n
    let t := s + m + m' + W.w + W.w ^ W.power
    W.shipment size m V k m' V' k' p l n ≤
      4 * size + (2 ^ m + 2 ^ m') * 2 ^ p * (t ^ K + 2 ^ n * s ^ K) + (V + V') * (1000 + W.W + k + k') ^ K := by
  obtain ⟨j, h⟩ := Shipment.total
  refine ⟨j, ?_⟩
  intro F _ W size m V k m' V' k' p l n s t
  let i : Shipment.Size := ⟨m, V, k, m', V', k', p, l, n, W.W, W.w, W.w ^ W.power⟩
  change 4 * size + (i.control + Payload.Script.commandCost m V k m' V' k' (2 ^ p) p l n) + i.payload ≤ _
  rw [add_assoc]
  refine (Nat.add_le_add_left (h i) _).trans_eq ?_
  change 4 * size + (i.links * t ^ j + i.links * 2 ^ n * s ^ j + (V + V') * i.outer ^ j) = 4 * size + i.links * (t ^ j + 2 ^ n * s ^ j) + (V + V') * i.outer ^ j
  ring

theorem shipment_bound : ∃ K : ℕ, ∀ (F : Type) [Field F] (W : Prices F)
    (size m V k m' V' k' p l n : ℕ),
    let s := 1000 + W.W + k + k' + p + l + n
    let t := s + m + m' + W.w + W.w ^ W.power
    W.shipment size m V k m' V' k' p l n ≤
      4 * size + (2 ^ m + 2 ^ m') * 2 ^ p * (t ^ K + 2 ^ n * s ^ K) + (V + V') * s ^ K := by
  obtain ⟨K, h⟩ := shipment_le
  refine ⟨K, ?_⟩
  intro F _ W size m V k m' V' k' p l n s t
  have he : 1000 + W.W + k + k' ≤ s := by unfold s; omega
  exact (h F W size m V k m' V' k' p l n).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he K)) _)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Prices
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Assembly.Prepare -/

/-!
# Payload orders for a child host

Within a contact the old block and span number give a common
pairing key. Each side also displays its own spans in the physical
order of that side's payload bank.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring Packing BatchDescent
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)
local notation "S" => D.scheme
local notation "U" => b.target

abbrev suffixBits (_ : D.Binning a H T R θ) := (D.scheme.h - a) + 1
abbrev rowBits (V : Scheme F) := V.h + (V.k + V.e)
abbrev width := max (rowBits S) (rowBits U)

variable (w : ℕ)
local notation "z" => b.suffixBits
local notation "n" => b.width
abbrev Ticket := SpanPlan.header w z n
abbrev Reply (V : Scheme F) := Format.vec V.k (.vec V.e (b.Ticket w))
abbrev Grid (V : Scheme F) (A : Format) := Format.vec V.m (.vec V.h A)
abbrev Replies (V : Scheme F) := Grid V (b.Reply w V)
abbrev Question := Format.pair (.addr D.scheme.ℓ) (.pair (.addr D.scheme.h) (.addr z))

def ordinal {N : ℕ} (V : Scheme F) (hv : rowBits V ≤ N) (s : V.Span) : B N :=
  (V.spanOrd s).castLE (Nat.pow_le_pow_right (by decide) hv)

abbrev left := ordinal S (le_max_left (rowBits S) (rowBits U))
abbrev right := ordinal U (le_max_right (rowBits S) (rowBits U))

def border (V : Scheme F) (l : B V.ℓ) (t : B V.k) (q : B V.e) :=
  if (V.decode l).peer t q = none then (V.decode l).width t q else 0

def putLen (w j : ℕ) : B w := if h : j < 2 ^ w then ⟨j, h⟩ else 0

def send (v : b.Question.obj) : (b.Reply w S).obj := fun t q =>
  (v.2.2, putLen w (border S v.1 t q), b.left ((0, v.2.1, t), q))

def take (v : b.Fields.obj) : (b.Reply w U).obj := fun t q =>
  let s := (v.2 t q).2.2
  (0, putLen w (border U v.1 t q), b.left (Trail.locate 0 s))

def split (t : B D.scheme.h) : B a × B (D.scheme.h - a) :=
  let j := splitCell a b.ha.le ((cellIndex _).symm t)
  (cellIndex _ j.1, cellIndex _ j.2)

omit [Field F] in
theorem position_split (t : B D.scheme.h) : D.position a b.ha.le (b.split t).1 (b.split t).2 = t := by
  simp [split, position]

omit [Field F] in
theorem split_position (i : B a) (j : B (D.scheme.h - a)) : b.split (D.position a b.ha.le i j) = (i, j) := by
  simp [split, position]

def ask (x : b.Bank.obj) : (Grid S b.Question).obj := fun v l =>
  let j := b.split l
  let c := (x v).2 j.1 j.2
  (c.1, l, c.2.2)

def respond (x : b.Output.obj) : (Grid U b.Fields).obj := fun v l => ((x.1 v).2 l, x.2 v l)

def line (V : Scheme F) (s : (b.Replies w V).obj) : SpanPlan.Entries V.m w z n := fun v j =>
  if h : j.val < 2 ^ rowBits V then
    let i := V.spanItem v ⟨j.val, h⟩
    s v i.1.2.1 i.1.2.2 i.2
  else (0, 0, 0)

abbrev sources (r : D.format.obj) := b.line w S (fun v l => b.send w (b.ask (b.bank r) v l))
abbrev targets (r : D.format.obj) := b.line w U (fun v l => b.take w (b.respond (b.result r) v l))
abbrev child := Match.rowIndex D.scheme.m z
def peer (i : B (D.scheme.m + z)) := (Match.rowIndex b.target.m z).symm (i, 0)
abbrev Script := Payload.Script D.scheme.m b.target.m z w n
def script (r : D.format.obj) : (b.Script w).obj := SpanPlan.emit b.peer (b.sources w r, b.targets w r)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

/-! # Computing both sides of a span transfer with two local tables -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring Packing BatchDescent
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)
local notation "S" => D.scheme
local notation "U" => b.target


variable (w : ℕ)
local notation "z" => b.suffixBits
local notation "n" => b.width

abbrev Input := (b.Bank.pair b.Remote).pair b.Output
abbrev Jobs := (Grid S b.Question).pair (Grid U b.Fields)
abbrev Posted := (b.Replies w S).pair (b.Replies w U)
abbrev Lines (V : Scheme F) := Format.vec V.m (SpanPlan.entries w z n)
abbrev Both := (b.Lines w S).pair (b.Lines w U)

def jobs (s : b.Input.obj) : b.Jobs.obj := (b.ask s.1.1, b.respond s.2)

private theorem jobs_net : Circuit F b.Input b.Jobs b.jobs (b.Input.width + 34 * b.Jobs.width) := by
  apply Window.Tile.project_const
  rintro (⟨i, j, h|h|h⟩ | ⟨i, j, h|h⟩)
  · exact .inl ⟨.inl (.inl (i, .inr ((b.split j).1, (b.split j).2, .inl h))), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr D.scheme.h).code j h, fun _ => rfl⟩
  · exact .inl ⟨.inl (.inl (i, .inr ((b.split j).1, (b.split j).2, .inr (.inr h)))), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inl (i, .inr (j, h))), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inr (i, j, h)), fun _ => rfl⟩

private theorem line_net (V : Scheme F) :
    Circuit F (b.Replies w V) (b.Lines w V) (b.line w V)
      ((b.Replies w V).width + 34 * (b.Lines w V).width) := by
  apply Window.Tile.project_const
  rintro ⟨i, j, h⟩
  by_cases hj : j.val < 2 ^ rowBits V
  · let q := V.spanItem i ⟨j.val, hj⟩
    refine .inl ⟨(i, q.1.2.1, q.1.2.2, q.2, h), fun x => ?_⟩
    change (b.Ticket w).code (b.line w V x i j) h = _
    rw [line, dif_pos hj]
    rfl
  · refine .inr ⟨(b.Ticket w).code (0, 0, 0) h, fun x => ?_⟩
    change (b.Ticket w).code (b.line w V x i j) h = _
    rw [line, dif_neg hj]

def sendGate : Table F := weightTable (b.send w) (fun _ => 1)
def takeGate : Table F := weightTable (b.take w) (fun _ => 1)
def programKeys := insert (b.sendGate w) (insert (b.takeGate w) b.keys)

theorem few : (b.programKeys w).card ≤ 5 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ b.card_keys)))

def sendArity := b.Question.width + (b.Reply w S).width
def takeArity := b.Fields.width + (b.Reply w U).width
def programArity := 3 + b.arity + b.sendArity w + b.takeArity w

def answer (x : b.Jobs.obj) : (b.Posted w).obj :=
  (fun i j => b.send w (x.1 i j), fun i j => b.take w (x.2 i j))

def work := 2 ^ D.scheme.m * (2 ^ D.scheme.h * (1 + b.sendArity w)) + 2 ^ b.target.m * (2 ^ b.target.h * (1 + b.takeArity w))

variable {u p t : ℕ} {L : Set (Table F)}
  (ha : b.programArity w ≤ u) (hk : (b.programKeys w : Set _) ⊆ L)

include ha hk in
private theorem answers : Map F u L b.Jobs (b.Posted w) (b.answer w) (b.work w) := by
  have hs : Map F u L b.Question (b.Reply w S) (b.send w) (1 + b.sendArity w) := by
    rw [sendArity, ← add_assoc]
    exact Kernel.lookup (by unfold programArity sendArity at ha; omega) (hk (Finset.mem_insert_self _ _))
  have ht : Map F u L b.Fields (b.Reply w U) (b.take w) (1 + b.takeArity w) := by
    rw [takeArity, ← add_assoc]
    exact Kernel.lookup (by unfold programArity takeArity at ha; omega)
      (hk (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  exact (Map.vec _ fun _ : B D.scheme.m => Map.vec _ fun _ : B D.scheme.h => hs).par
    (Map.vec _ fun _ : B b.target.m => Map.vec _ fun _ : B b.target.h => ht)

def issueCost :=
  4 * (b.Input.width + 34 * b.Jobs.width) + b.work w +
    4 * ((b.Posted w).width + 34 * (b.Both w).width) +
    4 * SpanPlan.emitCost D.scheme.m b.target.m w z n

def programCost (p t : ℕ) :=
  20 * D.format.width + b.bankCost p t + b.cost p t +
    24 * b.Input.width + 8 * b.target.format.width + b.issueCost w

private def compile : b.Input.obj → (b.Script w).obj :=
  SpanPlan.emit b.peer ∘ (Prod.map (b.line w S) (b.line w U) ∘ (b.answer w ∘ b.jobs))

private theorem compile_eq (r : D.format.obj) :
    b.compile w (b.banks r, b.result r) = b.script w r := by
  simp only [compile, Function.comp_apply, answer, jobs, banks, Prod.map, script, sources, targets]

include ha hk in
private theorem compile_net (hu : 3 ≤ u) :
    Map F u L b.Input (b.Script w) (b.compile w) (b.issueCost w) := by
  have both : Circuit F (b.Posted w) (b.Both w) (Prod.map (b.line w S) (b.line w U))
      ((b.Posted w).width + 34 * (b.Both w).width) := by
    refine ((b.line_net w S).par (b.line_net w U)).mono ?_
    unfold Posted Both
    simp only [Format.width_pair]
    omega
  exact (((Map.circuit hu b.jobs_net).comp (b.answers w ha hk)).comp (Map.circuit hu both)).comp
    (Map.circuit hu (SpanPlan.emit_net (w := w) («n» := n) b.peer F))

private theorem pair_keep {I : Type*} {X Y Z C Q : Format}
    {x : I → X.obj} {y : I → Y.obj} {z' : I → Z.obj} {c : I → C.obj} {q : I → Q.obj}
    {f : (Y.pair (Z.pair C)).obj → Q.obj} {j k l : ℕ}
    (hu : 3 ≤ u) (hy : Computes F u L X Y x y (fun _ => 1) j)
    (hz : Computes F u L X (Z.pair C) x (fun i => (z' i, c i)) (fun _ => 1) k)
    (hf : Map F u L (Y.pair (Z.pair C)) Q f l) (he : ∀ i, f (y i, z' i, c i) = q i) :
    Computes F u L X (Z.pair Q) x (fun i => (z' i, q i)) (fun _ => 1)
      (20 * X.width + j + k + 24 * (Y.pair (Z.pair C)).width + 8 * Z.width + l) := by
  let A := Y.pair (Z.pair C)
  let s i := (y i, z' i, c i)
  have pr : Circuit F A Z (fun x => x.2.1) (A.width + 2 * Z.width) :=
    Circuit.project (fun i => .inr (.inl i)) (fun _ _ => rfl)
  have keep := Computes.of_map (L := L) (x := s) (y := z') (Map.circuit hu pr) (fun _ => rfl)
  have send := Computes.of_map (x := s) (y := q) hf he
  have hh := (hy.pair hu hz).comp (keep.pair hu send)
  simp only [one_mul] at hh
  refine hh.mono ?_
  unfold A
  omega

include ha hk in
theorem programs {I : Type*} (hg : Access F u L b.tagDepth b.tagCap p)
    (hs : Access F u L b.sheetDepth b.stack.width t)
    (X : I → D.format.obj) (hr : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (X i).1) :
    Computes F u L D.format (b.target.format.pair (b.Script w)) X
      (fun i => (b.data (X i), b.script w (X i))) (fun _ => 1) (b.programCost w p t) := by
  have hu : 3 ≤ u := by unfold programArity at ha; omega
  have hw : b.arity ≤ u := by unfold programArity at ha; omega
  have hl : (b.keys : Set _) ⊆ L := fun _ h => hk (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have hb := b.banks_net hu hg hs (by unfold arity at hw; omega) (fun _ h => hl (Finset.mem_insert_of_mem h)) X hr
  have hc := b.computes hu hg hs hw hl X hr
  exact pair_keep (Z := b.target.format) (C := Trail.controls D.scheme b.target 0)
    (z' := b.data ∘ X) (c := fun i => (b.move (X i)).commands)
    hu hb hc (b.compile_net w ha hk hu) (fun i => b.compile_eq w (X i))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

/-! # Widths for transfer commands at the source and destination -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
open Coloring
abbrev Case.w (i : Case) := i.t + 1

theorem length : Short Case.w := payload.add (short_const 1)

theorem oldCount : Short (fun i => 2 ^ (i.D.scheme.k + i.D.scheme.e)) := stations.exp_add spans

theorem newCount : Short (fun i => 2 ^ (i.b.target.k + i.b.target.e)) := childStations.exp_add childSpans

theorem width : Short (fun i => i.b.width) := by
  refine ((height.add oldCount.of_exp).add (groupHeight.add newCount.of_exp)).mono fun i => ?_
  exact max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

theorem widthPow : Row (fun i => 2 ^ i.b.width) := by
  refine (oldCount.blocks.add newCount.groups).mono fun i => ?_
  change 2 ^ max (i.h + _) (i.a + _) ≤ _
  rw [← pow_add, ← pow_add]
  rcases le_total (rowBits i.D.scheme) (rowBits i.b.target) with h | h
  · exact (congrArg (2^·) (max_eq_right h)).le.trans (Nat.le_add_left ..)
  · exact (congrArg (2^·) (max_eq_left h)).le.trans (Nat.le_add_right ..)

theorem ticket : Short (fun i => (i.b.Ticket i.w).width) := by
  refine (suffix.of_exp.add (length.add width)).mono fun i => ?_
  rw [Ticket, SpanPlan.header, Format.width_pair, Format.width_pair,
    Format.width_addr, Format.width_addr, Format.width_addr]

theorem question : Short (fun i => i.b.Question.width) := by
  refine (labels.add (height.add suffix.of_exp)).mono fun i => ?_
  rw [Question, Format.width_pair, Format.width_pair, Format.width_addr, Format.width_addr, Format.width_addr]

variable {V : (i : Case) → Scheme i.F}

private theorem reply (h : Short (fun i => 2 ^ ((V i).k + (V i).e))) :
    Short (fun i => (i.b.Reply i.w (V i)).width) := by
  refine (h.mul ticket).mono fun i => ?_
  rw [Reply, Format.width_vec, Format.width_vec, pow_add, mul_assoc]

theorem sendArity : Short (fun i => i.b.sendArity i.w) := question.add (reply oldCount)
theorem takeArity : Short (fun i => i.b.takeArity i.w) := fields.add (reply newCount)

theorem programArity : Short (fun i => i.b.programArity i.w) :=
  (((short_const 3).add arity).add sendArity).add takeArity

theorem input : Cost (fun i => i.b.Input.width) := pair_cost (pair_cost bank remote) output

variable {A : Case → Format}

private theorem source (h : Short (fun i => (A i).width)) :
    Cost (fun i => (Grid i.D.scheme (A i)).width) :=
  h.blocks.hosts.mono fun i => by rw [Grid, Format.width_vec, Format.width_vec]

private theorem dest (h : Short (fun i => (A i).width)) :
    Cost (fun i => (Grid i.b.target (A i)).width) :=
  h.groups.children.mono fun i => by rw [Grid, Format.width_vec, Format.width_vec]

theorem jobs : Cost (fun i => i.b.Jobs.width) := pair_cost (source question) (dest fields)

theorem posted : Cost (fun i => (i.b.Posted i.w).width) :=
  pair_cost (source (reply oldCount)) (dest (reply newCount))

theorem both : Cost (fun i => (i.b.Both i.w).width) := by
  have h : Row (fun i => (SpanPlan.entries i.w i.b.suffixBits i.b.width).width) :=
    (widthPow.mul ticket).mono fun i => by rw [SpanPlan.entries, Format.width_vec]
  exact pair_cost (h.hosts.mono fun i => by rw [Lines, Format.width_vec])
    (h.children.mono fun i => by rw [Lines, Format.width_vec])

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
end

/-! # Total cost of the controller for a grouped span transfer -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate

theorem work : Cost (fun i => i.b.work i.w) :=
  (Short.blocks ((short_const 1).add sendArity)).hosts.add
    (Short.groups ((short_const 1).add takeArity)).children

theorem emitCost : Cost (fun i => SpanPlan.emitCost i.m i.b.target.m i.w i.b.suffixBits i.b.width) := by
  have hp : Short (fun i => i.b.suffixBits) := suffix.of_exp
  have he : Row (fun i => 2 ^ (i.b.width + i.b.suffixBits)) :=
    (widthPow.mul suffix).mono fun i => (pow_add ..).le
  have hc := ((short_const 100).add ((((short_const 2).mul width).add hp).add length)).pow 140
  have hrow := ((he.mul hc).add (((Long.row (Short.long (length.add (suffix.mul length)))).add
    (widthPow.mul (hp.add ((short_const 3).mul length)))).scale 35))
  have haddr := (Long.row (childHosts.add hp.long)).expand suffix
  refine (((Row.hosts hrow).add (Row.children hrow)).add (haddr.scale 34)).mono fun i => ?_
  rw [SpanPlan.emit_price, add_mul, mul_assoc 34]

theorem issueCost : Cost (fun i => i.b.issueCost i.w) :=
  (((((input.add (jobs.scale 34)).scale 4).add work).add
    ((posted.add (both.scale 34)).scale 4)).add (emitCost.scale 4))

theorem programCost : Cost (fun i => i.b.programCost i.w i.tagFee i.sheetFee) :=
  (((((format.scale 20).add bankCost).add charge).add (input.scale 24)).add
    (targetFormat.scale 8)).add issueCost

/-- One exponent works simultaneously for both bounds and all fields. -/
theorem uniform : ∃ k : ℕ, ∀ i : Case,
    i.b.programArity i.w ≤ i.short ^ k ∧
    i.b.programCost i.w i.tagFee i.sheetFee ≤ 2 ^ i.m * i.long ^ k + 2 ^ (i.m + i.h) * i.short ^ k := by
  obtain ⟨j, hj⟩ := programArity.bound
  obtain ⟨k, hk⟩ := programCost
  refine ⟨max j k, fun i => ?_⟩
  have hs : 0 < i.short := lt_of_lt_of_le (by decide) i.short_two
  have hl := hs.trans_le i.short_long
  exact ⟨(hj i).trans (Nat.pow_le_pow_right hs (le_max_left ..)), (hk i).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (le_max_right ..)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (le_max_right ..))))⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
end

/-!
# Preparation including shipment

The coefficient of the exterior-bit count involves only the routing
price and the payload depths.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate

namespace Case
variable (i : Case)

abbrev bitBase := 1000 + i.p.W + i.t + i.t
private def lengths := i.bitBase + i.b.suffixBits + (i.t + 1) + i.b.width
private def address := i.lengths + i.m + i.b.target.m + i.p.w + i.p.w ^ i.p.power

private def setup (K : ℕ) :=
  i.b.programCost i.w i.tagFee i.sheetFee + 4 * i.b.target.format.width +
    (2 ^ i.m + 2 ^ i.b.target.m) * (2 ^ i.b.suffixBits * (i.address ^ K + 2 ^ i.b.width * i.lengths ^ K) + i.bitBase ^ K)

theorem bitBase_two : 2 ≤ i.bitBase := by unfold bitBase; omega
end Case

theorem bitBase : Short Case.bitBase :=
  (((short_const 1000).add weights).add payload).add payload

private theorem lengths : Short Case.lengths := ((bitBase.add suffix.of_exp).add length).add width

private theorem address : Long Case.address := by
  have w : Long (fun i => i.p.w) :=
    BatchDescent.Phase.Poly.of_le Case.long_two fun i => by unfold Case.long; omega
  exact (((lengths.long.add hosts).add childHosts).add w).add threshold

private theorem setup (K : ℕ) : Cost (fun i => i.setup K) := by
  have hrow := (((Long.row (address.pow K)).add (widthPow.mul (lengths.pow K))).left suffix).add
    (Long.row (bitBase.long.pow K))
  refine ((programCost.add (targetFormat.scale 4)).add
    ((Row.hosts hrow).add (Row.children hrow))).mono fun i => ?_
  rw [Case.setup, add_mul]

theorem total : ∃ k : ℕ, ∀ (i : Case) (N : ℕ),
    i.b.programArity i.w ≤ i.short ^ k ∧
    i.b.programCost i.w i.tagFee i.sheetFee + i.p.shipment i.b.target.format.width
      i.m (2 ^ i.m + N) i.t i.b.target.m (2 ^ i.b.target.m + N) i.t i.b.suffixBits i.w i.b.width ≤
    2 ^ i.m * i.long ^ k + 2 ^ (i.m + i.h) * i.short ^ k + N * i.bitBase ^ k := by
  obtain ⟨K, hK⟩ := Rounds.Contraction.Prices.shipment_le
  obtain ⟨s, hs⟩ := setup K
  obtain ⟨a, ha⟩ := programArity.bound
  let k := max a (max s (K + 1))
  refine ⟨k, fun i N => ?_⟩
  have hpos : 0 < i.short := lt_of_lt_of_le (by decide) i.short_two
  have hl := hpos.trans_le i.short_long
  have hb : 0 < i.bitBase := lt_of_lt_of_le (by decide) i.bitBase_two
  refine ⟨(ha i).trans (Nat.pow_le_pow_right hpos (le_max_left ..)), ?_⟩
  have h := hK i.F i.p i.b.target.format.width
    i.m (2 ^ i.m + N) i.t i.b.target.m (2 ^ i.b.target.m + N) i.t i.b.suffixBits i.w i.b.width
  have hmix : i.setup K ≤ 2 ^ i.m * i.long ^ k + 2 ^ (i.m + i.h) * i.short ^ k := by
    have he : s ≤ k := (le_max_left ..).trans (le_max_right ..)
    exact (hs i).trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl he))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos he)))
  have hbit : i.bitBase ^ K * 2 ≤ i.bitBase ^ k := calc
    _ ≤ i.bitBase ^ K * i.bitBase := Nat.mul_le_mul_left _ i.bitBase_two
    _ = i.bitBase ^ (K + 1) := (pow_succ ..).symm
    _ ≤ _ := Nat.pow_le_pow_right hb ((le_max_right ..).trans (le_max_right ..))
  calc
    _ ≤ i.b.programCost i.w i.tagFee i.sheetFee + (4 * i.b.target.format.width +
        (2 ^ i.m + 2 ^ i.b.target.m) * 2 ^ i.b.suffixBits * (i.address ^ K + 2 ^ i.b.width * i.lengths ^ K) +
        ((2 ^ i.m + N) + (2 ^ i.b.target.m + N)) * i.bitBase ^ K) := Nat.add_le_add_left h _
    _ = i.setup K + N * (i.bitBase ^ K * 2) := by unfold Case.setup; ring
    _ ≤ _ := Nat.add_le_add hmix (Nat.mul_le_mul_left N hbit)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning.Rate
end

/-! # Checking the two orders on active exterior spans -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring Packing BatchDescent
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {a H T R : ℕ} {θ : ℝ} (b : D.Binning a H T R θ)
local notation "S" => D.scheme
local notation "U" => b.target
variable {w : ℕ} (V : Scheme F)

theorem line_at (h : rowBits V ≤ b.width) (t : (b.Replies w V).obj) (s : V.Span) :
    b.line w V t s.1.1 (ordinal V h s) = t s.1.1 s.1.2.1 s.1.2.2 s.2 := by
  have e : (ordinal V h s).val < 2 ^ rowBits V := (V.spanOrd s).isLt
  rw [line, dif_pos e, show (⟨(ordinal V h s).val, e⟩ : B (rowBits V)) = V.spanOrd s from rfl, V.spanItem_spanOrd]

theorem line_cover (h : rowBits V ≤ b.width) (t : (b.Replies w V).obj) (v : B V.m) (j : B b.width)
    (hj : 0 < (b.line w V t v j).2.1.val) : ∃ s, s.1.1 = v ∧ ordinal V h s = j := by
  unfold line at hj
  split at hj
  · rename_i hi
    refine ⟨V.spanItem v ⟨j.val, hi⟩, rfl, ?_⟩
    unfold ordinal
    rw [V.spanOrd_spanItem]
    rfl
  · exact (lt_irrefl _ hj).elim

omit [Field F] in
theorem border_eq (r : V.format.obj) (s : V.Span) :
    border V ((r s.1.1).2 s.1.2.1) s.1.2.2 s.2 = V.borderLen r s := by
  simp only [border, Scheme.borderLen, Scheme.width, Scheme.pattern, Scheme.peer, Option.map_eq_none_iff]

omit [Field F] in
private theorem put_at {r : V.format.obj} {k l : ℕ} (hf : V.Fits r l k) (h : k < w) (s : V.Span) :
    (putLen w (V.borderLen r s)).val = V.borderLen r s := by
  have ht := ((V.border_le r s).trans (hf.2 _)).trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) h)
  rw [putLen, dif_pos ht]

variable (r : D.format.obj)

def channel (s : (S).Span) := (b.ask (b.bank r) s.1.1 s.1.2.1).2.2

theorem source_at (s : (S).Span) :
    b.sources w r s.1.1 (b.left s) = (b.channel r s, putLen w ((S).borderLen r.1 s), b.left s) := by
  rw [sources, left, b.line_at]
  unfold send channel
  have hx : (b.ask (b.bank r) s.1.1 s.1.2.1).1 = (r.1 s.1.1).2 s.1.2.1 := by
    simp only [ask, bank, sheet, b.position_split]
  rw [hx, border_eq]
  rfl

theorem target_at (s : (U).Span) :
    b.targets w r s.1.1 (b.right s) = (0, putLen w ((U).borderLen (b.data r) s),
      b.left (Trail.locate 0 (Trail.point D.scheme ((b.move r).read s)).2.2)) := by
  rw [targets, right, b.line_at]
  change (0, putLen _ (border _ _ _ _), _) = _
  rw [← border_eq]
  rfl

namespace Trial
variable {b r} {x y : Wire} {P : Rounds.Board F x y D.scheme.h} {p : D.Presents r P}
    {L : ℝ} (t : b.Trial p L)
local notation "old" => p.pres.boundary
local notation "new" => t.order.boundary

def shift (s : (S).Span) : (U).Span :=
  if h : ∃ i, (old i).val.1 = s then (new h.choose).val.1 else ((0, 0, 0), 0)

theorem shifted (i : slots x ⊕ slots y) : t.shift (old i).val.1 = (new i).val.1 := by
  have h : ∃ j, (old j).val.1 = (old i).val.1 := ⟨i, rfl⟩
  rw [shift, dif_pos h]
  exact t.follows.same h.choose_spec

theorem channel_eq (i : slots x ⊕ slots y) : b.channel r (old i).val.1 = (b.child (new i).val.1.1.1).2 := by
  have hv : (old i).val.1.1 = p.pres.vertex (portEnd P.diagram i) := by
    cases i
    · exact p.pres.end_station _
    · exact p.pres.end_station _
  rw [t.outer_span]
  change (b.ask (b.bank r) _ _).2.2 = (b.child (t.plan.addr (portEnd P.diagram i)).1).2
  rw [hv, Presents.Plan.given (ha := b.ha)]
  simp only [ask, bank, b.split_position, child, Presents.Plan.addr, Presents.Plan.cell_parts, Equiv.apply_symm_apply]
  exact t.plan.row_interval _

theorem return_order (i : slots x ⊕ slots y) :
    b.left (Trail.locate 0 (Trail.point D.scheme ((b.move r).read (new i).val.1)).2.2) =
      b.left (old i).val.1 := by
  obtain ⟨s, he, hp⟩ := Option.map_eq_some_iff.mp (t.follows.mapped i).1
  rw [he, ← hp]
  rfl

theorem spec {V k V' k' : ℕ} (hx : D.scheme.Fits r.1 V k) (hy : b.target.Fits (b.data r) V' k')
    (hw : k < w) (hw' : k' < w) :
    SpanPlan.Spec p.pres t.order b.child t.shift (fun _ => 0) b.left (b.right ∘ t.shift)
      (b.sources w r) (b.targets w r) where
  parent s hs := by
    obtain ⟨i, rfl⟩ := (p.pres.border_pos _).mp hs
    rw [t.shifted]
    exact t.ancestor_owner i
  bits i := ⟨(t.shifted i).symm, (t.follows.mapped i).2.2.trans (Nat.zero_add _).symm⟩
  ordered _ _ _ _ _ h := h
  merged _ _ _ _ _ h := Or.inl h
  source s hs := by
    obtain ⟨i, rfl⟩ := (p.pres.border_pos _).mp hs
    rw [source_at, t.shifted]
    exact ⟨t.channel_eq i, put_at _ hx hw _, rfl⟩
  target s hs := by
    obtain ⟨i, rfl⟩ := (p.pres.border_pos _).mp hs
    rw [Function.comp_apply, t.shifted, target_at]
    refine ⟨rfl, (put_at _ hy hw' _).trans ?_, t.return_order i⟩
    rw [Scheme.len_at, Scheme.len_at]
    exact (t.follows.mapped i).2.1
  sourceCover v j hj := by
    obtain ⟨s, rfl, rfl⟩ := b.line_cover S (le_max_left ..) _ v j hj
    refine ⟨s, ?_, rfl, rfl⟩
    change 0 < (b.sources _ _ _ (b.left _)).2.1.val at hj
    rw [source_at] at hj
    exact hj.trans_eq (put_at _ hx hw s)
  targetCover v j hj := by
    obtain ⟨s, rfl, rfl⟩ := b.line_cover U (le_max_right ..) _ v j hj
    change 0 < (b.targets _ _ _ (b.right _)).2.1.val at hj
    rw [target_at] at hj
    obtain ⟨i, rfl⟩ := (t.order.border_pos s).mp (hj.trans_eq (put_at _ hy hw' s))
    refine ⟨(old i).val.1, (p.pres.border_pos _).mpr ⟨i, rfl⟩, ?_, ?_⟩
    · rw [t.shifted]
    · rw [Function.comp_apply, t.shifted]

end Trial
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

/-! # Carrying the payload while grouping a layer -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Coloring Packing

variable {F : Type} [Field F] {x y : Wire} {a H T R : ℕ} {θ L : ℝ}
    (P : Layer F x y) (b : P.template.Binning a H T R θ)
    (t : ∀ i, b.Trial (P.presents i) L) (W : Contraction.Prices F)

local notation "m" => P.template.scheme.m
local notation "m'" => b.target.m
local notation "w" => (P.height + 1)
local notation "r" => (P.template.scheme.h - a)

def groupCost :=
  b.programCost w (W.fee b.tagDepth b.tagCap) (W.fee b.sheetDepth b.stack.width) +
    W.shipment b.target.format.width m P.volume P.height m' (P.groupedVolume b) P.height
      b.suffixBits w b.width

private theorem room (size : m + 5 * r + P.height + 4 ≤ W.w) :
    2 ^ b.suffixBits * ((max P.height P.height + 1) * (2 ^ m + 2 ^ m')) < 2 ^ W.w := by
  have hm : m ≤ m' := Nat.le_add_right ..
  have hq : P.height + 1 ≤ 2 ^ P.height := Nat.lt_two_pow_self
  rw [max_self]
  calc
    _ ≤ 2 ^ b.suffixBits * (2 ^ P.height * (2 ^ m' + 2 ^ m')) := by gcongr; omega
    _ = 2 ^ (b.suffixBits + P.height + (m' + 1)) := by rw [pow_add, pow_add, pow_succ]; ring
    _ < _ := Nat.pow_lt_pow_right (by decide) (by
      change r + 1 + P.height + (m + (r + 1) + 1) < _; omega)

theorem grouped_compute (q : ℕ) (hd : P.template.scheme.d ≤ 4) (hm : 1 ≤ m)
    (size : m + 5 * r + P.height + 4 ≤ W.w) :
    Assembly.Computes F (b.programArity w) (b.programKeys w) P.snapshot.port (P.grouped b t q).port
      (fun i : P.State × Val x × Val y => P.snapshot.encode i.1 i.2.1 i.2.2)
      (fun i => (P.grouped b t q).encode i.1 i.2.1 i.2.2) (fun _ => 1) (P.groupCost b W) := by
  have ok (i : P.State) : (P.presents i).pres.Supplies (t i).order (P.fits i) ((t i).fits (P.fits i))
      (b.script w (P.data i)) := by
    have hx := P.fits i
    have hy := (t i).fits hx
    have hl := Nat.lt_succ_self P.height
    have h := ((t i).spec hx hy hl hl).supplies hx hy hl hl
    simp only [Template.Binning.child, Equiv.symm_apply_apply] at h
    exact h
  let u := b.programArity w
  let L : Set (Table F) := b.programKeys w
  have hu : 3 ≤ u := by unfold u Template.Binning.programArity; omega
  have hs : b.tagDepth ≤ W.w := by
    have hj := Nat.mul_le_mul_right r (show P.template.scheme.d + 1 ≤ 5 by omega)
    unfold Template.Binning.tagDepth
    omega
  have hc : b.sheetDepth ≤ W.w := by unfold Template.Binning.sheetDepth; omega
  have send := W.access (L := L) hu (hm.trans (Nat.le_add_right ..)) hs b.tagCap
  have take := W.access (L := L) hu (hm.trans (Nat.le_add_right ..)) hc b.stack.width
  have h := b.programs w le_rfl (Set.Subset.rfl : L ⊆ L) send take P.data (fun i => (P.presents i).reciprocal)
  let X := P.State × Val x × Val y
  let src (i : X) := (P.snapshot.encode i.1 i.2.1 i.2.2).2
  let dst (i : X) := ((P.grouped b t q).encode i.1 i.2.1 i.2.2).2
  have move := W.ship (f := src) (g := dst) hu hm (hm.trans (Nat.le_add_right ..))
    (P.room b W size) (h.restrict (fun i : X => i.1)) (fun i v => (ok i.1).carries _ _ v)
  exact move

theorem grouped_transfer (q : ℕ) (hd : P.template.scheme.d ≤ 4) (hm : 1 ≤ m)
    (size : m + 5 * r + P.height + 4 ≤ W.w) :
    Transforms F (b.programArity w) (b.programKeys w) P.snapshot (P.grouped b t q) (P.groupCost b W) := by
  exact Transforms.deterministic (fun i => i) (fun i => ((t i).eval q).symm)
    (P.grouped_compute b t W q hd hm size)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

/-! # The transfer budget also covers carrying direct adjacency flags -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Coloring Packing
open Template.Binning

variable {F : Type} [Field F] {x y : Wire} {a H T R : ℕ} {θ : ℝ}
    (P : Layer F x y) (b : P.template.Binning a H T R θ) (W : Contraction.Prices F)

private theorem core_budget {D : Template F} (b : D.Binning a H T R θ) (w p t : ℕ) :
    D.format.width + b.target.format.width + b.Flags.width + D.navCost a b.target.d ≤ b.programCost w p t := by
  have he := b.flags_bound
  change D.format.width + b.target.format.width + b.Flags.width + D.navCost a (D.childD a 5) ≤ _
  change b.Flags.width ≤ D.navCost a (D.childD a 5) at he
  unfold programCost Template.Binning.cost linkCost
  omega

private theorem payload_budget (size m V k m' V' p l n : ℕ) :
    (Fmt.payload m V k).width + (Fmt.payload m' V' k).width ≤ W.shipment size m V k m' V' k p l n := by
  refine le_trans ?_ (Nat.le_add_left (W.transferCost m V k m' V' k p) _)
  have h : 2 ≤ 500000 * ((102 + k) ^ 8 + W.W) :=
    (by decide : 2 ≤ 500000).trans (Nat.le_mul_of_pos_right _ (by positivity))
  unfold Contraction.Prices.transferCost
  rw [max_self]
  dsimp only
  calc
    _ ≤ (k + 1) * (2 * V) + (k + 1) * (2 * V') := Nat.add_le_add (Fmt.width_payload ..) (Fmt.width_payload ..)
    _ = 2 * (k + 1) * (V + V') := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h (Nat.le_self_pow (by decide) _))
      ((Nat.le_add_left _ _).trans (Nat.le_add_right ..))

theorem group_budget : P.template.format.width + b.target.format.width + b.Flags.width +
    P.template.navCost a b.target.d + (Fmt.payload P.template.scheme.m P.volume P.height).width +
    (Fmt.payload b.target.m (P.groupedVolume b) P.height).width ≤ P.groupCost b W := by
  rw [add_assoc]
  exact Nat.add_le_add (core_budget b _ _ _) (payload_budget W _ _ _ _ _ _ _ _ _)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

/-! # Retaining direct adjacency with the regrouped inputs -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Coloring Packing

variable {F : Type} [Field F]

private theorem with_status {I : Type*} {X Y C D E : Format}
    {x : I → X.obj} {y : I → Y.obj} {c : I → C.obj} {d : I → D.obj} {f : X.obj → E.obj}
    {w k u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (h : Assembly.Computes F u L (X.pair Y) (C.pair D) (fun i => (x i, y i)) (fun i => (c i, d i)) (fun _ => 1) w)
    (g : Circuit F X E f (200 * k))
    (hw : X.width + C.width + E.width + k + Y.width + D.width ≤ w) :
    Assembly.Computes F u L (X.pair Y) (C.pair (E.pair D)) (fun i => (x i, y i))
      (fun i => (c i, f (x i), d i)) (fun _ => 1) (1000 * w) := by
  have pr : Circuit F (X.pair Y) X Prod.fst ((X.pair Y).width + 2 * X.width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  let A := (C.pair D).pair E
  let B := C.pair (E.pair D)
  have post : Circuit F A B (fun i => (i.1.1, i.2, i.1.2)) (A.width + 2 * B.width) := by
    let q : B.pins → A.pins
      | .inl i => .inl (.inl i)
      | .inr (.inl i) => .inr i
      | .inr (.inr i) => .inl (.inr i)
    refine Circuit.project q ?_
    rintro v (i|j|l) <;> rfl
  have status := Computes.of_map (L := L) (x := fun i => (x i, y i)) (y := f ∘ x)
    (Map.circuit hu (pr.comp g)) (fun _ => rfl)
  have h' := (h.pair hu status).comp
    (Computes.of_map (y := fun i => (c i, f (x i), d i)) (Map.circuit hu post) (fun _ => rfl))
  simp only [one_mul] at h'
  refine h'.mono ?_
  simp only [A, B, Format.width_pair]
  omega

variable {x y : Wire} {a H T R : ℕ} {θ L : ℝ}
    (P : Layer F x y) (b : P.template.Binning a H T R θ)
    (t : ∀ i, b.Trial (P.presents i) L) (W : Contraction.Prices F)

abbrev maskedCost := 1000 * P.groupCost b W

theorem masked_transfer (q : ℕ) (hd : P.template.scheme.d ≤ 4) (hm : 1 ≤ P.template.scheme.m)
    (size : P.template.scheme.m + 5 * (P.template.scheme.h - a) + P.height + 4 ≤ W.w) :
    Transforms F (b.programArity (P.height + 1)) (b.programKeys (P.height + 1))
      P.snapshot (P.masked b t q) (P.maskedCost b W) := by
  have hu : 3 ≤ b.programArity (P.height + 1) := by unfold Template.Binning.programArity; omega
  let I := P.State × Val x × Val y
  have h := with_status (I := I) (x := fun i => P.data i.1)
    (y := fun i => (P.snapshot.encode i.1 i.2.1 i.2.2).2)
    (c := fun i => b.data (P.data i.1))
    (d := fun i => ((P.grouped b t q).encode i.1 i.2.1 i.2.2).2)
    hu (P.grouped_compute b t W q hd hm size) b.status_net (P.group_budget b W)
  exact Transforms.deterministic (fun i => i) (fun i => ((t i).eval q).symm) h

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

/-! # Uniform arity and size of the complete initial grouping step -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Assembly Assembly.Template
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {a H T R : ℕ} {θ : ℝ}

theorem Assembly.Template.Binning.key_arity {D : Template F} (b : D.Binning a H T R θ) (w : ℕ)
    {t : Table F} (ht : t ∈ b.programKeys w) : Processor.arity t ≤ b.programArity w := by
  simp only [programKeys, keys, Finset.mem_insert] at ht
  rcases ht with rfl|rfl|rfl|ht
  · simp only [Processor.arity, sendGate, weightTable, lookup, wd_word, programArity, sendArity]; omega
  · simp only [Processor.arity, takeGate, weightTable, lookup, wd_word, programArity, takeArity]; omega
  · simp only [Processor.arity, gate, weightTable, lookup, wd_word, programArity, arity]; omega
  · have h : Processor.arity t ≤ b.tagArity := Group.arity_keys F ht
    unfold programArity arity; omega

namespace Rounds.Layer

abbrev grouping (P : Layer F x y) (b : P.template.Binning a H T R θ) (W : Contraction.Prices F)
    (hd : P.template.scheme.d ≤ 4) (hk : P.template.scheme.k = 0) : Binning.Rate.Case :=
  ⟨F, P.template, a, H, T, R, θ, b, W, P.height, hd, hk⟩

theorem grouped_bound : ∃ k : ℕ, ∀ (F : Type) [Field F] (x y : Wire) (a H T R : ℕ) (θ : ℝ)
    (P : Layer F x y) (b : P.template.Binning a H T R θ) (W : Contraction.Prices F)
    (hd : P.template.scheme.d ≤ 4) (hk : P.template.scheme.k = 0),
    P.volume = 2 ^ P.template.scheme.m + wd x + wd y →
    let i := P.grouping b W hd hk
    b.programArity (P.height + 1) ≤ i.short ^ k ∧
      P.groupCost b W ≤ 2 ^ i.m * i.long ^ k + 2 ^ (i.m + i.h) * i.short ^ k + (wd x + wd y) * i.bitBase ^ k := by
  obtain ⟨k, h⟩ := Binning.Rate.total
  refine ⟨k, ?_⟩
  intro F _ x y a H T R θ P b W hd hk hv i
  unfold groupCost groupedVolume
  rw [hv, add_assoc (2 ^ P.template.scheme.m), add_assoc (2 ^ b.target.m)]
  have hj := h i (wd x + wd y)
  simp only [i, grouping] at hj
  exact hj

private theorem enlarge (n k : ℕ) (h : 2 ≤ n) : 1000 * n ^ k ≤ n ^ (k + 10) := by
  rw [pow_add, mul_comm (n ^ k)]
  exact Nat.mul_le_mul_right _ ((by decide : 1000 ≤ 2 ^ 10).trans (Nat.pow_le_pow_left h 10))

theorem masked_bound : ∃ k : ℕ, ∀ (F : Type) [Field F] (x y : Wire) (a H T R : ℕ) (θ : ℝ)
    (P : Layer F x y) (b : P.template.Binning a H T R θ) (W : Contraction.Prices F)
    (hd : P.template.scheme.d ≤ 4) (hk : P.template.scheme.k = 0),
    P.volume = 2 ^ P.template.scheme.m + wd x + wd y →
    let i := P.grouping b W hd hk
    b.programArity (P.height + 1) ≤ i.short ^ k ∧
      P.maskedCost b W ≤ 2 ^ i.m * i.long ^ k + 2 ^ (i.m + i.h) * i.short ^ k + (wd x + wd y) * i.bitBase ^ k := by
  obtain ⟨k, h⟩ := grouped_bound
  refine ⟨k + 10, ?_⟩
  intro F _ x y a H T R θ P b W hd hk hv i
  obtain ⟨ha, hc⟩ := h F x y a H T R θ P b W hd hk hv
  refine ⟨ha.trans (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) i.short_two) (Nat.le_add_right ..)), ?_⟩
  calc
    _ ≤ 1000 * (2 ^ i.m * i.long ^ k + 2 ^ (i.m + i.h) * i.short ^ k + (wd x + wd y) * i.bitBase ^ k) :=
      Nat.mul_le_mul_left _ hc
    _ = 2 ^ i.m * (1000 * i.long ^ k) + 2 ^ (i.m + i.h) * (1000 * i.short ^ k) + (wd x + wd y) * (1000 * i.bitBase ^ k) := by ring
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (enlarge _ k i.long_two))
      (Nat.mul_le_mul_left _ (enlarge _ k i.short_two))) (Nat.mul_le_mul_left _ (enlarge _ k i.bitBase_two))

end Rounds.Layer
end OAI.LinearAlgebra.MatrixExponent
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Answer -/

/-!
# Assigning canonical slots and outlets

An arbitrary feasible assignment proves the two capacity bounds.
Renumber using the displayed station slots and neighbor indices.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Encloses
open Coloring Packing History.Reset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {a b x y : Wire} {u N r s : ℕ}
    {L : Fringe x y T} {D : Template F} {A : Attachment D} {raw : A.format.obj}
    {G : HostNet F L D.scheme.h u} {B' : Border F T a b x y} (q : A.Encloses raw G B')
    (e : G.Restore N r s)

abbrev Members (z : G.V × Cell D.scheme.h) := {t // G.park t = z}

def memberKey (z : G.V × Cell D.scheme.h) : Members z ↪ B A.k where
  toFun t := q.slot t
  inj' i j he := Subtype.ext (q.distinct (i.property.trans j.property.symm) he)

omit [Field F] in
include e in
private theorem members_le (z : G.V × Cell D.scheme.h) : Fintype.card (Members z) ≤ r := by
  let f : Members z → Fin r := fun t => e.slot t.val
  have hf : Function.Injective f := fun i j h =>
    Subtype.ext (e.unique (Prod.ext (i.property.trans j.property.symm) h))
  simpa using Fintype.card_le_of_injective f hf

def number (t : T) : Fin r := rank (q.memberKey (G.park t)) (members_le e _) ⟨t, rfl⟩

theorem number_at (t : T) (z : G.V × Cell D.scheme.h) (h : G.park t = z) :
    q.number e t = rank (q.memberKey z) (members_le e z) ⟨t, h⟩ := by subst z; rfl

abbrev Rack (G : HostNet F L D.scheme.h u) (t : T) :=
  {v // ∃ i, L.tensor i = t ∧ (G.far i).1 = v}

omit [Field F] [Fintype T] in
theorem rack_near {t : T} (v : Rack G t) : v.val ∈ G.N (G.park t).1 := by
  obtain ⟨i, hf, he⟩ := v.property
  rw [← he, ← hf]
  exact G.ns _ _ (G.tether i).2.2

abbrev chart := q.core.fullChart q.full

def rackKey (t : T) : Rack G t ↪ Option (B D.scheme.d) where
  toFun v := q.chart.label (G.park t).1 v.val
  inj' i j h := Subtype.ext (q.chart.inj _ (Finset.mem_insert_of_mem (rack_near i))
    (Finset.mem_insert_of_mem (rack_near j)) h)

omit [Field F] [Fintype T] in
include e in
private theorem rack_le (t : T) : Fintype.card (Rack G t) ≤ s := by
  let f : Rack G t → Fin s := fun v => e.pin v.property.choose
  have hf : Function.Injective f := by
    intro v w h
    have hv := v.property.choose_spec
    have hw := w.property.choose_spec
    have he := (e.outlet _ _ (hv.1.trans hw.1.symm)).mp h
    exact Subtype.ext (hv.2.symm.trans ((congrArg Prod.fst he).trans hw.2))
  simpa using Fintype.card_le_of_injective f hf

def pin (i : slots x ⊕ slots y) : Fin s :=
  rank (q.rackKey (L.tensor i)) (rack_le e _) ⟨(G.far i).1, i, rfl, rfl⟩

theorem pin_at (i : slots x ⊕ slots y) (t : T) (h : L.tensor i = t) :
    q.pin e i = rank (q.rackKey t) (rack_le e _) ⟨(G.far i).1, i, h, rfl⟩ := by subst t; rfl

abbrev canonical : G.Restore N r s where
  degree := e.degree
  slot := q.number e
  unique := by
    intro i j h
    obtain ⟨hv, ht⟩ := Prod.mk.inj h
    rw [number_at q e _ _ hv, number_at q e j _ rfl] at ht
    exact congrArg Subtype.val ((rank (q.memberKey _) _).injective ht)
  pin := q.pin e
  outlet := by
    intro i j h
    rw [pin_at q e _ _ h, pin_at q e j _ rfl, (rank (q.rackKey _) _).injective.eq_iff, Subtype.ext_iff]
    have he : (G.far i).2 = (G.far j).2 :=
      (G.tether i).2.1.trans ((congrArg (fun t => (G.park t).2) h).trans (G.tether j).2.1.symm)
    exact ⟨fun k => Prod.ext k he, congrArg Prod.fst⟩
  pins := Restore.pins q.chart e.degree

include q in
theorem place_inj : Function.Injective G.units.place := by
  intro i j h
  apply Sum.inl.inj (β := T)
  apply q.pres.vertex.injective
  rw [q.internal, q.internal, h]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Encloses
end

/-!
# Template and load codes on a restored board

At a site with ports, round the arity up to the existing positive
floor. This only lowers the charge and makes it computable from the
same record as the tensor.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing Finset
open scoped Classical

def amount (u n : ℕ) : ℝ := if n = 0 then 0 else max (n : ℝ) u

theorem amount_ge (u n : ℕ) : (n : ℝ) ≤ amount u n := by
  unfold amount; split <;> simp_all

theorem amount_le (u n : ℕ) {c : ℝ} (hc : (n : ℝ) ≤ c) (hs : c = 0 ∨ (u : ℝ) ≤ c) :
    amount u n ≤ c := by
  by_cases hn : n = 0
  · simpa [amount, hn] using hc
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  exact (if_neg hn).le.trans (max_le hc (hs.resolve_left (ne_of_gt (hp.trans_le hc))))

variable {F : Type} [Field F] (S : Scheme F)

abbrev template (m h u : ℕ) : Template F where
  scheme := Script.scheme S m h
  count := (script S).width
  load j := amount u (∑ s, Script.size ((script S).serial.symm j) s)
  park _ := 0
  past _ := 0
  order := .refl _

variable {S} {T : Type} [Fintype T] {a b x y : Wire} {u N r s m : ℕ}
    {L : Fringe x y T} {D : Template F} {A : Attachment D} {raw : A.format.obj}
    {G : HostNet F L D.scheme.h u} {B' : Border F T a b x y} (q : A.Encloses raw G B')
    (e : G.Restore N r s) (hl : ∀ i, G.src i ≠ G.dst i) (E : Directory e.adj m)

local notation "C" => e.route B' q.tether
local notation "f" => e.frame B' q.tether q.place_inj hl
local notation "U" => template A.scheme m D.scheme.h u

abbrev board : Rounds.Board F a b D.scheme.h where
  V := e.Space
  diagram := (C).graph
  place := Prod.swap
  one := Prod.swap_injective
  adj := e.adj
  sym := Tether.adj_symm e.sw G.C G.cs
  edge := e.route_support B' q.tether
  charge v := amount u ((C).graph.arity v)
  cover _ := amount_ge _ _

def name : Cell D.scheme.h × e.Space ↪ B m × B D.scheme.h × B 0 where
  toFun z := (E.host z.2, cellIndex _ z.1, 0)
  inj' _ _ he := Prod.ext ((cellIndex _).injective (congrArg (fun v => v.2.1) he))
    (E.host.injective (congrArg Prod.fst he))

def dataAt (v : Cell D.scheme.h × e.Space) := (f).encode q.pres (fun i j => E.index i.2 j.2) v

def tape (i : B m) (j : B D.scheme.h) : Script A.scheme :=
  Function.extend (name e E) (dataAt q e hl E) (fun _ => Script.vacant A.scheme) (i, j, 0)

def display : (U).format.obj :=
  let label i j := (script A.scheme).serial (tape q e hl E i j)
  (fun i => (E.nav i, label i), fun i =>
    ((decide (i ∈ Set.range E.host), false), fun j => (E.flags i j, E.flags i j), label i))

theorem tape_at (v : Cell D.scheme.h × e.Space) :
    tape q e hl E (E.host v.2) (cellIndex _ v.1) = dataAt q e hl E v :=
  (name e E).injective.extend_apply _ _ v

theorem show_label (v : (U).scheme.Vtx) :
    (U).scheme.pattern (display q e hl E).1 v = Script.pattern (tape q e hl E v.1 v.2.1) :=
  congrArg (fun i => Script.pattern i) ((script A.scheme).serial.symm_apply_apply _)

def written : Written (f) q.pres (display q e hl E).1 where
  vertex := name e E
  index i j := E.index i.2 j.2
  dir := q.directed
  code v := by
    rw [show_label]
    exact congrArg (fun i => Script.pattern i) (tape_at q e hl E v)
  idle v hv := by
    obtain ⟨i, j, k⟩ := v
    have : k = 0 := Fin.eq_zero k
    subst k
    rw [show_label]
    exact congrArg (fun a => Script.pattern a)
      (Function.extend_apply' (dataAt q e hl E) (fun _ => Script.vacant A.scheme) _ hv)
  nav i b := by
    have hi := e.route_support B' q.tether i
    cases b
    · exact Prod.ext (E.nav_link _ _ hi.2) (Prod.ext (congrArg (cellIndex _) hi.1.symm) rfl)
    · exact Prod.ext (E.nav_link _ _ (Tether.adj_symm _ _ G.cs _ _ hi.2))
        (Prod.ext (congrArg (cellIndex _) hi.1) rfl)

def presents : (U).Presents (display q e hl E) (board (D := D) q e) where
  pres := (written q e hl E).presentation
  host := E.host
  vertex _ := rfl
  directed := (written q e hl E).directed
  live _ := decide_eq_true_iff
  closed := E.closed
  reciprocal := E.reciprocal
  edge := E.marks
  core := E.marks
  load v i := by
    change amount u (∑ j, Script.size ((script A.scheme).serial.symm
      ((script A.scheme).serial (tape q e hl E (E.host v) (cellIndex _ i)))) j) = _
    rw [Equiv.symm_apply_apply, tape_at q e hl E (i, v)]
    have ht {X Y : Type} [Fintype X] (l : X → ℝ) (g : X → Y) (hg : Function.Injective g) (x : X) :
        push g l (g x) = l x := by simp [push, hg.eq_iff]
    have hi := ht (board (D := D) q e).charge (board (D := D) q e).place (board (D := D) q e).one (i, v)
    refine Eq.trans ?_ hi.symm
    let w := written q e hl E
    have hc := Fintype.card_congr (w.seating.pin (i, v))
    simp only [Diagram.Port, Scheme.LocalPin, Fintype.card_sigma, Fintype.card_sum, card_slots, Fintype.card_fin] at hc
    refine congrArg (amount u) (Eq.trans ?_ hc.symm)
    exact sum_congr rfl fun j _ => (w.width _ j).symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Data at the end of a wire-saving beat -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {D : Template F}

structure Data (A : Attachment D) (N r s u : ℕ) (a b : Wire) where
  T : Type
  [finite : Fintype T]
  x : Wire
  y : Wire
  L : Fringe x y T
  G : HostNet F L D.scheme.h u
  border : Border F T a b x y
  raw : A.format.obj
  q : A.Encloses raw G border
  allocation : G.Restore N r s
  core : ∀ v, (G.C v).card ≤ 3
  loopless : ∀ i, G.src i ≠ G.dst i

attribute [instance] Data.finite

namespace Data
variable {A : Attachment D} {N r s u : ℕ} {a b : Wire} (X Y : Data A N r s u a b)

abbrev e := X.q.canonical X.allocation
abbrev old := X.border.attach X.G.diagram
abbrev p := X.q.pres
abbrev host := X.q.core.post.host
abbrev route := X.e.route X.border X.q.tether
abbrev f := X.e.frame X.border X.q.tether X.q.place_inj X.loopless
abbrev Space := Cell D.scheme.h × X.e.Space

def location : X.old.V → X.G.V × Cell D.scheme.h := Sum.elim X.G.units.place X.G.park
def seat : X.old.V → B A.k := Sum.elim (fun _ => 0) X.q.slot
def letter (v : X.G.V) (k : Cell D.scheme.h) := X.raw.2 (X.host v) (cellIndex _ k)

theorem vertex (w : X.old.V) : X.p.vertex w =
    (X.host (X.location w).1, cellIndex _ (X.location w).2, X.seat w) := by
  cases w
  · exact (X.q.internal _).trans (Prod.ext rfl (Prod.ext (X.q.core.block _) rfl))
  · exact (X.q.frozen _).trans (Prod.ext rfl (Prod.ext (X.q.core.block _) rfl))

theorem token (w : X.old.V) :
    Chain.Frame.token X.p w = (X.letter (X.location w).1 (X.location w).2, X.seat w) := by
  unfold Chain.Frame.token
  rw [X.vertex]
  rfl

theorem exists_iff (v : X.G.V) (k : Cell D.scheme.h) (j : B A.k) :
    (∃ w, X.location w = (v, k) ∧ X.seat w = j) ↔ A.live (X.letter v k) j = true := by
  have eq := X.q.occupied (X.host v, cellIndex _ k, j)
  change A.live (X.letter v k) j = true ↔ _ at eq
  rw [eq]
  constructor
  · rintro ⟨w, he, hs⟩
    exact ⟨w, by rw [X.vertex, he, hs]⟩
  · rintro ⟨w, hw⟩
    rw [X.vertex] at hw
    obtain ⟨ha, hb⟩ := Prod.mk.inj hw
    exact ⟨w, Prod.ext (X.host.injective ha) ((cellIndex _).injective (Prod.mk.inj hb).1), (Prod.mk.inj hb).2⟩

theorem seat_core (w : X.old.V) : X.seat w = 0 ↔ w.isLeft := by
  cases w
  · exact iff_of_true rfl rfl
  · exact iff_of_false (X.q.positive _) Bool.false_ne_true

theorem map_member {v : X.G.V} {v' : Y.G.V} {k : Cell D.scheme.h}
    (he : X.letter v k = Y.letter v' k) (i : Attachment.Encloses.Members (G := X.G) (v, k)) :
    ∃ j : Attachment.Encloses.Members (G := Y.G) (v', k),
      X.q.memberKey _ i = Y.q.memberKey _ j := by
  have hi := (X.exists_iff v k (X.q.slot i.val)).mp ⟨.inr i.val, i.property, rfl⟩
  rw [he] at hi
  obtain ⟨w, hw, hs⟩ := (Y.exists_iff _ _ _).mpr hi
  cases w with
  | inl w => exact (X.q.positive _ hs.symm).elim
  | inr j => exact ⟨⟨j, hw⟩, hs.symm⟩

theorem number_eq {v : X.G.V} {v' : Y.G.V} {k : Cell D.scheme.h}
    (he : X.letter v k = Y.letter v' k) {i : X.T} {j : Y.T}
    (hi : X.G.park i = (v, k)) (hj : Y.G.park j = (v', k)) (h : X.q.slot i = Y.q.slot j) :
    X.e.slot i = Y.e.slot j := by
  change X.q.number X.allocation i = Y.q.number Y.allocation j
  rw [X.q.number_at X.allocation i _ hi, Y.q.number_at Y.allocation j _ hj]
  exact History.Reset.rank_eq (X.map_member Y he) (Y.map_member X he.symm) h

theorem owner_base (w : X.old.V) : (cells (X.route.owner w).2).1 = (X.location w).1 := by
  cases w <;> rfl

theorem owner_block (w : X.old.V) : (X.route.owner w).1 = (X.location w).2 := by cases w <;> rfl

theorem owner_eq {v : X.G.V} {v' : Y.G.V} {k : Cell D.scheme.h} {w : X.old.V} {w' : Y.old.V}
    (he : X.letter v k = Y.letter v' k) (hw : X.location w = (v, k)) (hw' : Y.location w' = (v', k))
    (h : X.seat w = Y.seat w') : (cells (X.route.owner w).2).2 = (cells (Y.route.owner w').2).2 := by
  rcases w with w|i <;> rcases w' with w'|j
  · rfl
  · exact (Y.q.positive _ h.symm).elim
  · exact (X.q.positive _ h).elim
  · exact congrArg (fun t => (Tether.member ((), t) : Tether.Host Unit r s (Tether.width N r s)))
      (X.number_eq Y he hw hw' h)

end Data
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Matching ports and neighbors from equal short labels -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X Y : Data A N r s u a b)

abbrev tag := Chain.Frame.token X.p
abbrev endAt := endpoint X.old
abbrev plug (e : X.old.E) (b : Bool) := (X.p.wirePin e b).1.2
abbrev base (w : X.old.V) := (X.location w).1
abbrev block (w : X.old.V) := (X.location w).2
abbrev port (q : X.old.End) := (X.p.toSeating.ends q).1.2

theorem span_at (q : X.old.End) :
    (X.p.toSeating.ends q).1 = (X.p.vertex (X.old.station q), X.port q) := by
  obtain ⟨⟨w, i⟩, rfl⟩ := X.old.portEquiv.surjective q
  rw [Scheme.Seating.ends_at, Diagram.station_port]
  unfold port
  rw [Scheme.Seating.ends_at]
  rfl

theorem join (e : X.old.E) (t : Bool) :
    ∃ j, (A.decode (X.tag (X.endAt e t)).1).peer (X.tag (X.endAt e t)).2 (X.plug e t) =
        some (j, X.seat (X.endAt e (!t)), X.plug e (!t)) ∧
      X.q.core.post.nav (X.base (X.endAt e t)) j = X.base (X.endAt e (!t)) ∧
      X.block (X.endAt e t) = X.block (X.endAt e (!t)) := by
  have h := X.p.wirePin_peer e t
  have hs (u : Bool) : (X.p.wirePin e u).1 = (X.p.vertex (X.endAt e u), X.plug e u) :=
    Prod.ext (X.p.wirePin_at _ _) rfl
  rw [hs, hs, Scheme.peer] at h
  change ((A.decode (X.tag (X.endAt e t)).1).peer (X.tag (X.endAt e t)).2 (X.plug e t)).map _ = _ at h
  cases hv : (A.decode (X.tag (X.endAt e t)).1).peer (X.tag (X.endAt e t)).2 (X.plug e t) with
  | none => rw [hv] at h; cases h
  | some z =>
    rw [hv, Option.map_some, Option.some.injEq, X.vertex, X.vertex] at h
    obtain ⟨w, he⟩ := Prod.mk.inj h
    obtain ⟨hn, w⟩ := Prod.mk.inj w
    obtain ⟨hb, ht⟩ := Prod.mk.inj w
    refine ⟨z.1, congrArg some (Prod.ext rfl (Prod.ext ht he)), ?_, (cellIndex _).injective hb⟩
    exact X.host.injective ((X.q.core.host_nav _ _).trans hn)

private theorem incident (w : X.old.V) (j : B A.e)
    (hw : 0 < (A.decode (X.tag w).1).width (X.tag w).2 j) :
    ∃ p, X.old.station p = w ∧ X.port p = j := by
  let k : A.scheme.Pin (A.rows X.raw) := ⟨(X.p.vertex w, j), ⟨0, hw⟩⟩
  obtain ⟨p, hp⟩ := X.p.toSeating.ends.surjective k
  have he := congrArg Sigma.fst hp
  rw [X.span_at] at he
  obtain ⟨hv, hs⟩ := Prod.mk.inj he
  exact ⟨p, X.p.vertex.injective hv, hs⟩

theorem map_port {q : X.old.End} {w : Y.old.V} (he : X.tag (X.old.station q) = Y.tag w) :
    ∃ q' : Y.old.End, Y.old.station q' = w ∧ X.port q = Y.port q' ∧ q.isRight = q'.isRight ∧
      (q ∈ Set.range (boundaryEnd X.old) ↔ q' ∈ Set.range (boundaryEnd Y.old)) := by
  have hw := (X.p.toSeating.ends q).2.pos
  rw [X.span_at] at hw
  change 0 < (A.decode (X.tag (X.old.station q)).1).width (X.tag (X.old.station q)).2 (X.port q) at hw
  rw [he] at hw
  obtain ⟨q', hv, hs⟩ := Y.incident w (X.port q) hw
  subst w
  refine ⟨q', rfl, hs.symm, ?_, ?_⟩
  · rw [← X.q.directed q, ← Y.q.directed q', X.span_at, Y.span_at]
    exact congrArg₂ (fun t j => (A.decode t.1).direction t.2 j) he hs.symm
  · rw [← X.p.no_peer, ← Y.p.no_peer, X.span_at, Y.span_at]
    unfold Scheme.peer
    simp only [Option.map_eq_none_iff]
    exact Iff.of_eq (congrArg₂ (fun (t : B A.ℓ × B A.k) j => (A.decode t.1).peer t.2 j = none) he hs.symm)

theorem map_edge (e : X.old.E) (t : Bool) {w : Y.old.V} (he : X.tag (X.endAt e t) = Y.tag w) :
    ∃ (g : Y.old.E) (j : B D.scheme.d),
      Y.endAt g t = w ∧ X.q.core.post.nav (X.base (X.endAt e t)) j = X.base (X.endAt e (!t)) ∧
      Y.q.core.post.nav (Y.base w) j = Y.base (Y.endAt g (!t)) ∧
      X.seat (X.endAt e (!t)) = Y.seat (Y.endAt g (!t)) ∧ ∀ b, X.plug e b = Y.plug g b := by
  obtain ⟨i, hi, hp, ht, hh⟩ := X.map_port Y (q := tip X.old e t) ((congrArg X.tag (station_tip _ _)).trans he)
  rcases Chain.Frame.either i with ⟨v, hv⟩|⟨g, b, rfl⟩
  · obtain ⟨z, hz⟩ := hh.mpr ⟨v, hv.symm⟩
    cases t <;> cases z <;> cases hz
  rw [side_tip, side_tip] at ht
  subst b
  rw [station_tip] at hi
  subst w
  change X.plug e t = Y.plug g t at hp
  obtain ⟨j, hj, ha, _⟩ := X.join e t
  obtain ⟨k, hk, hb, _⟩ := Y.join g t
  rw [he, hp, hk] at hj
  obtain ⟨rfl, hz⟩ := Prod.mk.inj (Option.some.inj hj)
  obtain ⟨hs, hl⟩ := Prod.mk.inj hz.symm
  exact ⟨g, k, rfl, ha, hb, hs, fun b => by cases t <;> cases b <;> assumption⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

/-! # Computing tether outlet numbers from displayed neighbors -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X Y : Data A N r s u a b)

abbrev nav := X.q.core.post.nav
abbrev Edge := slots X.x ⊕ slots X.y

theorem near_side (i : X.Edge) :
    X.endAt (.inr i) i.isRight = .inl (portEnd X.G.diagram i) := by cases i <;> rfl

theorem far_side (i : X.Edge) :
    X.endAt (.inr i) (!i.isRight) = .inr (X.L.tensor i) := by rw [X.q.tether]; cases i <;> rfl

theorem frozen_end (e : X.old.E) (t : Bool) (v : X.T) (h : X.endAt e t = .inr v) :
    ∃ i, e = .inr i ∧ t = !i.isRight ∧ X.L.tensor i = v := by
  rw [X.q.tether]
  rcases e with e|i|j <;> cases t <;>
    first | exact ⟨_, rfl, rfl, Sum.inr.inj h⟩ | exact (Sum.inl_ne_inr h).elim

def SameLabels (v : X.G.V) (w : Y.G.V) :=
  ∀ j, X.q.chart.label v (X.nav v j) = Y.q.chart.label w (Y.nav w j)

theorem SameLabels.symm {v : X.G.V} {w : Y.G.V} (h : X.SameLabels Y v w) :
    Y.SameLabels X w v := fun j => (h j).symm

theorem rack_map {t : X.T} {t' : Y.T} (ht : X.tag (.inr t) = Y.tag (.inr t'))
    (h : X.SameLabels Y (X.G.park t).1 (Y.G.park t').1)
    (v : Attachment.Encloses.Rack X.G t) :
    ∃ w : Attachment.Encloses.Rack Y.G t', X.q.rackKey t v = Y.q.rackKey t' w := by
  obtain ⟨i, hi, he⟩ := v.property
  have hp : X.endAt (.inr i) (!i.isRight) = .inr t := (X.far_side i).trans (congrArg Sum.inr hi)
  obtain ⟨g, j, hg, ha, hb, _⟩ := X.map_edge Y (.inr i) (!i.isRight) ((congrArg X.tag hp).trans ht)
  obtain ⟨q, rfl, hs, hv⟩ := Y.frozen_end g _ _ hg
  rw [hp, Bool.not_not, X.near_side] at ha
  rw [hs, Bool.not_not, Y.near_side] at hb
  refine ⟨⟨(Y.G.far q).1, q, hv, rfl⟩, ?_⟩
  change X.nav (X.G.park t).1 j = (X.G.far i).1 at ha
  change Y.nav (Y.G.park t').1 j = (Y.G.far q).1 at hb
  exact (congrArg _ (ha.trans he).symm).trans ((h j).trans (congrArg _ hb))

theorem outlet_eq (i : X.Edge) (j : Y.Edge)
    (hh : X.tag (.inr (X.L.tensor i)) = Y.tag (.inr (Y.L.tensor j)))
    (hl : X.SameLabels Y (X.G.park (X.L.tensor i)).1 (Y.G.park (Y.L.tensor j)).1)
    (he : X.q.chart.label (X.G.park (X.L.tensor i)).1 (X.G.far i).1 =
      Y.q.chart.label (Y.G.park (Y.L.tensor j)).1 (Y.G.far j).1) :
    X.e.pin i = Y.e.pin j := by
  change X.q.pin X.allocation i = Y.q.pin Y.allocation j
  unfold Attachment.Encloses.pin
  exact History.Reset.rank_eq (X.rack_map Y hh hl) (Y.rack_map X hh.symm (SameLabels.symm _ _ hl)) he

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

/-! # The parent of each site of a directed path -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing Coloring Chain.Frame
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X : Data A N r s u a b)
local notation "W" => Tether.width N r s
local notation "H" => X.route.graph

abbrev part (v : X.Space) := (cells v.2).2
abbrev home (v : X.Space) := (cells v.2).1

def which (e : X.old.E) (k : ℕ) :=
  match e with
  | .inl _ => decide (k ≠ 0)
  | .inr i =>
    if (if i.isRight then Tether.Plan.length W s - k else k) ≤ Nat.clog 2 W + 1 then i.isRight else !i.isRight

theorem node_home (e : X.old.E) (k : ℕ) : X.home (X.route.node e k) = X.base (X.endAt e (X.which e k)) := by
  rcases e with e|i
  · change X.home (if k = 0 then _ else _) = X.base (X.endAt _ (decide (k ≠ 0)))
    by_cases h : k = 0
    · rw [if_pos h, decide_eq_false (not_not.mpr h)]; rfl
    · rw [if_neg h, decide_eq_true h]; rfl
  · change (cells (X.e.travel i k).2).1 = _
    rw [travel_base, which]
    by_cases h : (if i.isRight then Tether.Plan.length W s - k else k) ≤ Nat.clog 2 W + 1
    · rw [if_pos h, if_pos h, X.near_side]; rfl
    · rw [if_neg h, if_neg h, X.far_side]; rfl

theorem node_block (e : X.old.E) (k : ℕ) (z : Bool) :
    (X.route.node e k).1 = X.block (X.endAt e z) := by
  obtain ⟨_, _, _, hg⟩ := X.join e false
  have eq : X.block (X.endAt e false) = X.block (X.endAt e true) := hg
  have hb (t : Bool) : X.block (X.endAt e t) = X.block (X.endAt e z) := by
    cases z <;> cases t <;> first | rfl | exact eq | exact eq.symm
  rcases e with e|i
  · change (if k = 0 then (X.e.oldCore e).1 else (X.e.oldCore e).2).1 = _
    split <;> first | exact hb false | exact hb true
  · refine Eq.trans ?_ (hb i.isRight)
    rw [X.near_side]
    change (X.e.travel i k).1 = (X.G.far i).2
    unfold HostNet.Restore.travel Tether.Plan.walk
    split_ifs <;> rfl

theorem distinct (e : X.old.E) : Function.Injective (fun z => X.base (X.endAt e z)) := by
  have hn : X.base (X.endAt e false) ≠ X.base (X.endAt e true) := by
    rcases e with e|q
    · change (X.G.units.place (X.G.diagram.source e)).1 ≠ (X.G.units.place (X.G.diagram.target e)).1
      rw [X.G.units.left, X.G.units.right]
      exact X.loopless _
    · have hc : X.base (X.endAt (.inr q) q.isRight) ≠ X.base (X.endAt (.inr q) (!q.isRight)) := by
        rw [X.near_side, X.far_side]
        intro hh
        exact (X.G.tether q).1 ((congrArg X.G.frozen hh).mpr (X.G.kept _))
      cases q <;> first | exact hc | exact hc.symm
  intro t z h
  cases t <;> cases z <;> first | rfl | exact (hn h).elim | exact (hn h.symm).elim

theorem root_home (z : X.Space) : X.home (X.f.root z) = X.home z := by
  rcases z with ⟨k, (w|⟨⟨w, t⟩, p⟩)|⟨w|⟨⟨w, t⟩, p⟩, j⟩⟩ <;> rfl

theorem leg_eq (i : X.route.Edge) (b : Bool) : X.f.leg i b = X.which i.1 (point i b) := by
  apply X.distinct
  have h := congrArg X.home (X.f.anchor (tip H i b))
  rw [X.root_home, station_tip, endpoint_node, ref_tip, station_tip] at h
  exact ((X.owner_base _).symm.trans h.symm).trans (X.node_home i.1 _)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

/-! # Matching a path between two local computations -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X Y : Data A N r s u a b)

structure Link (e : X.old.E) (g : Y.old.E) : Prop where
  tags : ∀ z, X.tag (X.endAt e z) = Y.tag (Y.endAt g z)
  group : ∀ z, X.block (X.endAt e z) = Y.block (Y.endAt g z)
  port : ∀ z, X.plug e z = Y.plug g z
  labels : ∀ z, X.SameLabels Y (X.base (X.endAt e z)) (Y.base (Y.endAt g z))
  paired : ∀ z, LocalPair X.q.chart Y.q.chart (X.base (X.endAt e z)) (X.base (X.endAt e (!z)))
    (Y.base (Y.endAt g z)) (Y.base (Y.endAt g (!z)))

theorem seat_tag (w : X.old.V) : X.seat w = (X.tag w).2 := (congrArg Prod.snd (X.token w)).symm

variable {X Y} {e : X.old.E} {g : Y.old.E}

theorem Link.kind (h : X.Link Y e g) (z : Bool) : (X.endAt e z).isLeft = (Y.endAt g z).isLeft := by
  have ht : X.seat (X.endAt e z) = Y.seat (Y.endAt g z) := by rw [X.seat_tag, Y.seat_tag, h.tags]
  have hh : (X.endAt e z).isLeft = true ↔ (Y.endAt g z).isLeft = true := by
    rw [← X.seat_core, ← Y.seat_core, ht]
  exact Bool.eq_iff_iff.mpr hh

theorem Link.cases (h : X.Link Y e g) :
    (∃ i j, e = .inl i ∧ g = .inl j) ∨ (∃ i j, e = .inr i ∧ g = .inr j ∧ i.isRight = j.isRight) := by
  have ha := h.kind false
  have hb := h.kind true
  rcases e with e|i|j <;> rcases g with e'|i'|j' <;>
    first | exact .inl ⟨_, _, rfl, rfl⟩ | exact .inr ⟨_, _, rfl, rfl, rfl⟩ | cases ha <;> cases hb

theorem Link.turns (h : X.Link Y e g) : X.route.turns e = Y.route.turns g := by
  rcases h.cases with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl, eq⟩ <;> rfl

theorem Link.which (h : X.Link Y e g) (k : ℕ) : X.which e k = Y.which g k := by
  rcases h.cases with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl, eq⟩
  · rfl
  · simp only [Data.which, eq]

theorem Link.part (h : X.Link Y e g) (k : ℕ) : X.part (X.route.node e k) = Y.part (Y.route.node g k) := by
  rcases h.cases with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl, dir⟩
  · change X.part (if k = 0 then _ else _) = Y.part (if k = 0 then _ else _)
    split_ifs <;> rfl
  · have ht := h.tags (!i.isRight)
    have hg := h.group (!i.isRight)
    have ha := h.labels (!i.isRight)
    have hf := h.paired i.isRight
    have hb := h.paired (!i.isRight)
    rw [Bool.not_not] at hb
    rw [X.near_side, X.far_side, dir, Y.near_side, Y.far_side] at hf hb
    rw [X.far_side, dir, Y.far_side] at ht hg ha
    have hp := X.outlet_eq Y i j ht ha hb.label
    have eq : X.e.slot (X.L.tensor i) = Y.e.slot (Y.L.tensor j) := by
      simp only [Data.tag, X.token, Y.token] at ht
      obtain ⟨hc, hs⟩ := Prod.mk.inj ht
      change (X.G.park (X.L.tensor i)).2 = (Y.G.park (Y.L.tensor j)).2 at hg
      change X.letter _ (X.G.park (X.L.tensor i)).2 = Y.letter _ (Y.G.park (Y.L.tensor j)).2 at hc
      rw [← hg] at hc
      exact X.number_eq Y hc rfl (Prod.ext rfl hg.symm) hs
    exact travel_suffix X.e Y.e X.q.chart Y.q.chart rfl rfl i j hf hb eq hp dir k

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

/-! # A local view sufficient for restoration -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X Y : Data A N r s u a b)

structure View (v : X.G.V) (w : Y.G.V) (k : Cell D.scheme.h) where
  sees : X.G.V → Y.G.V → Prop
  self : sees v w
  nav : ∀ j, sees (X.nav v j) (Y.nav w j)
  letter : ∀ x y, sees x y → X.letter x k = Y.letter y k
  labels : ∀ x y, sees x y → X.SameLabels Y x y
  pair : ∀ x y t l, sees x y → sees t l → LocalPair X.q.chart Y.q.chart x t y l

namespace View
variable {X Y} {v : X.G.V} {w : Y.G.V} {k : Cell D.scheme.h} (h : X.View Y v w k)

def symm : Y.View X w v k where
  sees x y := h.sees y x
  self := h.self
  nav := h.nav
  letter _ _ he := (h.letter _ _ he).symm
  labels _ _ he := SameLabels.symm _ _ (h.labels _ _ he)
  pair _ _ _ _ he ht :=
    let t := h.pair _ _ _ _ he ht
    ⟨t.same.symm, t.full.symm, t.label.symm, t.back, t.forth⟩

def sites (x : X.Space) (y : Y.Space) : Prop :=
  x.1 = k ∧ y.1 = k ∧ h.sees (X.home x) (Y.home y) ∧ X.part x = Y.part y

theorem sites_unique {x : X.Space} {y z : Y.Space} (ha : h.sites x y) (hb : h.sites x z) : y = z :=
  Prod.ext (ha.2.1.trans hb.2.1.symm)
    (cells.injective (Prod.ext ((h.pair _ _ _ _ ha.2.2.1 hb.2.2.1).same.mp rfl)
      (ha.2.2.2.symm.trans hb.2.2.2)))

def related (x : X.old.V) (y : Y.old.V) : Prop :=
  X.block x = k ∧ Y.block y = k ∧ h.sees (X.base x) (Y.base y) ∧ X.seat x = Y.seat y

theorem tags {x : X.old.V} {y : Y.old.V} (he : h.related x y) : X.tag x = Y.tag y := by
  simp only [Data.tag, X.token, Y.token]
  change (X.letter (X.base x) (X.block x), _) = (Y.letter (Y.base y) (Y.block y), _)
  rw [he.1, he.2.1, h.letter _ _ he.2.2.1, he.2.2.2]

theorem owners {x : X.old.V} {y : Y.old.V} (he : h.related x y) :
    h.sites (X.route.owner x) (Y.route.owner y) := by
  refine ⟨(X.owner_block _).trans he.1, (Y.owner_block _).trans he.2.1, ?_, ?_⟩
  · change h.sees (cells _).1 (cells _).1
    rw [X.owner_base, Y.owner_base]; exact he.2.2.1
  · exact X.owner_eq Y (h.letter _ _ he.2.2.1) (Prod.ext rfl he.1) (Prod.ext rfl he.2.1) he.2.2.2

theorem vertex {x : X.old.V} (hv : X.base x = v) (hk : X.block x = k) :
    ∃ y : Y.old.V, Y.base y = w ∧ h.related x y := by
  have hh := (X.exists_iff v k (X.seat x)).mp ⟨x, Prod.ext hv hk, rfl⟩
  rw [h.letter _ _ h.self] at hh
  obtain ⟨y, hy, hs⟩ := (Y.exists_iff w k _).mpr hh
  have hy₁ : Y.base y = w := congrArg Prod.fst hy
  exact ⟨y, hy₁, hk, congrArg Prod.snd hy, by rw [hv, hy₁]; exact h.self, hs.symm⟩

theorem link (e : X.old.E) (t : Bool) (hv : X.base (X.endAt e t) = v) (hk : X.block (X.endAt e t) = k) :
    ∃ g : Y.old.E, X.Link Y e g ∧ ∀ b, h.related (X.endAt e b) (Y.endAt g b) := by
  obtain ⟨y, hy, hh⟩ := h.vertex hv hk
  obtain ⟨g, j, hg, hx, hy', hs, hp⟩ := X.map_edge Y e t (h.tags hh)
  subst y
  have ht : h.related (X.endAt e (!t)) (Y.endAt g (!t)) := by
    obtain ⟨_, _, _, hx'⟩ := X.join e t
    obtain ⟨_, _, _, hz⟩ := Y.join g t
    refine ⟨hx'.symm.trans hh.1, hz.symm.trans hh.2.1, ?_, hs⟩
    rw [← hx, ← hy', hv, hy]
    exact h.nav j
  have hr (b : Bool) : h.related (X.endAt e b) (Y.endAt g b) := by cases t <;> cases b <;> assumption
  exact ⟨g, ⟨fun z => h.tags (hr z), fun z => (hr z).1.trans (hr z).2.1.symm, hp,
    fun z => h.labels _ _ (hr z).2.2.1, fun z => h.pair _ _ _ _ (hr z).2.2.1 (hr (!z)).2.2.1⟩, hr⟩

theorem node {e : X.old.E} {g : Y.old.E} (l : X.Link Y e g)
    (hr : ∀ b, h.related (X.endAt e b) (Y.endAt g b)) (i : ℕ) :
    h.sites (X.route.node e i) (Y.route.node g i) := by
  refine ⟨(X.node_block e i false).trans (hr false).1, (Y.node_block g i false).trans (hr false).2.1, ?_, l.part _⟩
  rw [X.node_home, Y.node_home, l.which]
  exact (hr _).2.2.1

end View
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

/-! # Comparing the original stations and visible relays of two boards -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing Coloring Chain.Frame
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} {X Y : Data A N r s u a b}
  {v : X.G.V} {w : Y.G.V} {k : Cell D.scheme.h}
  {x : X.Space} {y : Y.Space}
local notation "W" => Tether.width N r s

private def trunk (x : Tether.Host Unit r s W) : Tether.Host Unit r s W :=
  (Detour.owner x).elim Tether.core (fun p => Tether.member p.1)

private theorem root_part (x : X.Space) : X.part (X.f.root x) = trunk (X.part x) := by
  rcases x with ⟨i, (v|⟨⟨v, t⟩, p⟩)|⟨v|⟨⟨v, t⟩, p⟩, j⟩⟩ <;> rfl

namespace View
variable (h : X.View Y v w k)

theorem flip (hs : h.sites x y) : h.symm.sites y x :=
  ⟨hs.2.1, hs.1, hs.2.2.1, hs.2.2.2.symm⟩

theorem homes (hs : h.sites x y) : X.home x = v ↔ Y.home y = w :=
  (h.pair _ _ _ _ hs.2.2.1 h.self).same

theorem roots (hs : h.sites x y) : h.sites (X.f.root x) (Y.f.root y) := by
  refine ⟨hs.1, hs.2.1, ?_, ?_⟩
  · rw [root_home, root_home]; exact hs.2.2.1
  · rw [root_part, root_part, hs.2.2.2]

theorem member (hs : h.sites x y) (hv : X.home x = v) {i : X.old.V} (he : X.route.owner i = x) :
    ∃ j, Y.route.owner j = y ∧ X.tag i = Y.tag j := by
  have hg : X.base i = v := (X.owner_base i).symm.trans ((congrArg X.home he).trans hv)
  have hk : X.block i = k := (X.owner_block i).symm.trans ((congrArg Prod.fst he).trans hs.1)
  obtain ⟨j, _, hj⟩ := h.vertex hg hk
  exact ⟨j, h.sites_unique (he ▸ h.owners hj) hs, h.tags hj⟩

theorem occupies (hs : h.sites x y) (hv : X.home x = v) :
    x ∈ Set.range X.route.owner ↔ y ∈ Set.range Y.route.owner := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj, _⟩ := h.member hs hv hi
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi, _⟩ := h.symm.member (h.flip hs) ((h.homes hs).mp hv) hj
    exact ⟨i, hi⟩

theorem initial (hs : h.sites x y) (hv : X.home x = v) :
    Function.extend X.route.owner X.tag (fun _ => (0, 0)) (X.f.root x) =
    Function.extend Y.route.owner Y.tag (fun _ => (0, 0)) (Y.f.root y) := by
  have eq := h.roots hs
  have hr := (X.root_home x).trans hv
  by_cases he : X.f.root x ∈ Set.range X.route.owner
  · obtain ⟨i, hi⟩ := he
    obtain ⟨j, hj, hp⟩ := h.member eq hr hi
    rw [← hi, ← hj, X.f.one.extend_apply, Y.f.one.extend_apply, hp]
  · rw [Function.extend_apply' _ _ _ he, Function.extend_apply' _ _ _ (mt (h.occupies eq hr).mpr he)]

theorem segment (i : X.route.Edge) (b : Bool) (hv : X.home (endpoint X.route.graph i b) = v)
    (hk : (endpoint X.route.graph i b).1 = k) :
    ∃ j : Y.route.Edge, ∀ t,
      h.sites (endpoint X.route.graph i t) (endpoint Y.route.graph j t) ∧
      X.f.lane X.p (tip X.route.graph i t) = Y.f.lane Y.p (tip Y.route.graph j t) := by
  have ha := X.node_home i.1 (point i b)
  have hb := X.node_block i.1 (point i b) (X.which i.1 (point i b))
  rw [endpoint_node] at hv hk
  obtain ⟨g, hg, hr⟩ := h.link i.1 _ (ha.symm.trans hv) (hb.symm.trans hk)
  let j : Y.route.Edge := ⟨g, i.2.cast (congrArg (· + 1) hg.turns)⟩
  refine ⟨j, fun t => ?_⟩
  have ht : point i t = point j t := rfl
  have hl : X.f.leg i t = Y.f.leg j t := by rw [X.leg_eq, Y.leg_eq, ← ht, hg.which]
  constructor
  · rw [endpoint_node, endpoint_node, ← ht]
    exact h.node hg hr _
  · rw [lane, lane, old_tip, old_tip, side_tip, side_tip, hl]
    exact congrArg (fun q => Chain.Frame.pair A.e (t, q)) (hg.port _)

theorem exterior (i : slots a ⊕ slots b) (hs : h.sites x y) (hv : X.home x = v)
    (hi : X.route.graph.station (boundaryEnd X.route.graph i) = x) :
    ∃ j, Y.route.graph.station (boundaryEnd Y.route.graph j) = y ∧
      X.f.lane X.p (boundaryEnd X.route.graph i) = Y.f.lane Y.p (boundaryEnd Y.route.graph j) := by
  have hx : X.route.owner (X.old.station (boundaryEnd X.old i)) = x := by cases i <;> exact hi
  obtain ⟨z, hz, ht⟩ := h.member hs hv hx
  obtain ⟨_, he, ha, hb, hm⟩ := X.map_port Y ht
  obtain ⟨j, rfl⟩ := hm.mp ⟨i, rfl⟩
  refine ⟨j, ?_, ?_⟩
  · have he := (congrArg Y.route.owner he).trans hz
    cases j <;> exact he
  · rw [lane, lane, old_boundary, old_boundary]
    apply congrArg (Chain.Frame.pair A.e)
    exact Prod.ext (by cases i <;> cases j <;> exact hb) ha

end View
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

/-! # Independence of a restored record from remote names -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data.View
open Packing Coloring Chain.Frame
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} {X Y : Data A N r s u a b}
  {v : X.G.V} {w : Y.G.V} {k : Cell D.scheme.h}
  {x : X.Space} {y : Y.Space} (h : X.View Y v w k)
  (l : X.Space → X.Space → B 3) (t : Y.Space → Y.Space → B 3)

def Aligned (x : X.Space) (y : Y.Space) : Prop :=
  ∀ z z', h.sites z z' → z.2 ∈ X.e.adj x.2 → z'.2 ∈ Y.e.adj y.2 → l x z = t y z'

theorem reverse (a : h.Aligned l t x y) : h.symm.Aligned t l y x :=
  fun z z' hs ha hb => (a z' z (h.symm.flip hs) hb ha).symm

private theorem adjacent (i : X.route.Edge) (b : Bool) :
    (endpoint X.route.graph i (!b)).2 ∈ X.e.adj (endpoint X.route.graph i b).2 := by
  have he := (X.e.route_support X.border X.q.tether i).2
  cases b
  · exact he
  · exact Tether.adj_symm _ _ X.G.cs _ _ he

theorem reply (hs : h.sites x y) (hv : X.home x = v) (ha : h.Aligned l t x y)
    (q : X.route.graph.End) (hq : X.route.graph.station q = x) :
    X.f.entry X.p l x (X.f.lane X.p q) = Y.f.entry Y.p t y (X.f.lane X.p q) := by
  rcases either q with ⟨i, rfl⟩|⟨e, b, rfl⟩
  · obtain ⟨j, hj, he⟩ := h.exterior i hs hv hq
    rw [← hq, X.f.entry_eq X.p l X.q.directed, he, ← hj, Y.f.entry_eq Y.p t Y.q.directed]
    cases i <;> cases j <;> rfl
  · have hx := (station_tip e b).symm.trans hq
    obtain ⟨g, hg⟩ := h.segment e b ((congrArg X.home hx).trans hv) ((congrArg Prod.fst hx).trans hs.1)
    have hy := h.sites_unique (hx ▸ (hg b).1) hs
    have ht := ha _ _ (hg (!b)).1 (hx ▸ adjacent e b) (hy ▸ adjacent g b)
    rw [← hq, X.f.entry_eq X.p l X.q.directed, (hg b).2, ← (station_tip (G := Y.route.graph) g b).trans hy,
      Y.f.entry_eq Y.p t Y.q.directed, opposite_tip, opposite_tip]
    change (true, true, l _ (X.route.graph.station (tip X.route.graph e (!b))), _) =
      (true, true, t _ (Y.route.graph.station (tip Y.route.graph g (!b))), _)
    simp only [station_tip, hx, hy, ht, (hg (!b)).2]

theorem answer (hs : h.sites x y) (hv : X.home x = v) (ha : h.Aligned l t x y) :
    X.f.encode X.p l x = Y.f.encode Y.p t y := by
  apply Prod.ext
  · exact decide_eq_decide.mpr (h.occupies hs hv)
  refine Prod.ext (h.initial hs hv) ?_
  funext j
  change X.f.entry X.p l x j = Y.f.entry Y.p t y j
  by_cases a : ∃ q, X.f.mark X.p q = (x, j)
  · obtain ⟨q, hq⟩ := a
    obtain ⟨hx, rfl⟩ := Prod.mk.inj hq
    exact h.reply l t hs hv ha q hx
  by_cases b : ∃ q, Y.f.mark Y.p q = (y, j)
  · obtain ⟨q, hq⟩ := b
    obtain ⟨hy, rfl⟩ := Prod.mk.inj hq
    exact (h.symm.reply t l (h.flip hs) ((h.homes hs).mp hv) (h.reverse l t ha) q hy).symm
  rw [entry, entry, dif_neg a, dif_neg b]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data.View
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Exterior -/

/-! # Computing the restoration masks once per host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Neighborhood

abbrev Raw (m d : ℕ) := Format.pair (Rows m d) (.vec m (Group.Flags d))

variable {m d t : ℕ}

def inspect (r : (Raw m d).obj) (v : B m) : (Preview d).obj :=
  let walk := walks 2 r.1 v
  (fun i j => decide (walk i = walk j), fun i => r.2 (walk i))

private theorem flags_width : (Group.Flags d).width = 2 ^ (d + 1) := by
  rw [Group.Flags, Format.width_vec, Format.width_pair, Format.width_bit, pow_succ]

private theorem scales (h : m + 2 ^ radius d ≤ t) : m ≤ t ∧ 2 ^ d ≤ t ∧ (Group.Flags d).width ≤ t := by
  have hh : 2 ^ (d + 1) ≤ t := (Nat.pow_le_pow_right (by decide : 0 < 2) (show d + 1 ≤ radius d by unfold radius; omega)).trans
    ((Nat.le_add_left _ _).trans h)
  rw [flags_width]
  exact ⟨(Nat.le_add_right _ _).trans h, (Nat.pow_le_pow_right (by decide) (by omega)).trans hh, hh⟩

theorem rawWidth (h : m + 2 ^ radius d ≤ t) : (Raw m d).width ≤ 2 ^ m * (100 + t) ^ 3 := by
  obtain ⟨hm, hd, hf⟩ := scales h
  simp only [Raw, Format.width_pair, Format.width_vec, Neighborhood.Rows, Format.width_addr, ← mul_add]
  apply Nat.mul_le_mul_left
  rw [Format.width_bit]
  have := Nat.mul_le_mul hd hm
  ring_nf at this ⊢
  omega

variable (F : Type) [Field F]

theorem cheap_preview (h : m + 2 ^ radius d ≤ t) :
    Cheap F m t (Raw m d) (.vec m (Preview d)) inspect 60 := by
  obtain ⟨hm, _, hf⟩ := scales h
  let q := radius d
  have hq : 2 ^ q ≤ t := (Nat.le_add_left _ _).trans h
  have base := Cheap.id F (rawWidth h)
  have route := base.fst.comp ((cheap_walks F m d 2 (by decide)).widen h)
  have bits := route.comp (cheap_equal F hm hq)
  have take := Cheap.lookup F m t (Group.Flags d) hm hf
  have all := Cheap.share _ (fun i => (base.snd.pair (route.comp (column F hm hq i))).comp take) hq
  let X := Format.vec q (.vec m (Group.Flags d))
  let Y := Format.vec m (.vec q (Group.Flags d))
  have hb : Y.width ≤ 2 ^ m * (100 + t) ^ 2 := by
    rw [show Y.width = 2 ^ m * (2 ^ q * (Group.Flags d).width) by unfold Y; rw [Format.width_vec, Format.width_vec]]
    apply Nat.mul_le_mul_left
    nlinarith only [Nat.mul_le_mul hq hf]
  have hc : X.width = Y.width := by simp only [X, Y, Format.width_vec]; ring
  have copy : Cheap F m t X Y (fun a x i => a i x) 3 :=
    Cheap.project F (hc.le.trans hb) hb (fun z => (z.2.1, z.1, z.2.2)) fun _ _ => rfl
  exact (bits.pair (all.comp copy)).zip.mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Extracting a matched view from the masks and nearby letters -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D)
local notation "d" => D.scheme.d

abbrev Letters := Window.Walks 2 d (.addr A.ℓ)
abbrev Question := Format.pair .bit (.pair (Preview d) (Letters A))

def query (raw : A.format.obj) (v : B D.scheme.m) (k : B D.scheme.h) : (Question A).obj :=
  (D.live raw.1 v, preview D raw.1 v, (Window.reads 2 (A.rows raw) v).2 k)

namespace Data
variable {A} {N r s u : ℕ} {a b : Wire} (X Y : Data A N r s u a b)
  {v : X.G.V} {w : Y.G.V} {k : Cell D.scheme.h}

abbrev word (v : X.G.V) (k : Cell D.scheme.h) := query A X.raw (X.host v) (cellIndex _ k)

theorem letter_at (i : Option (B d)) :
    (X.word v k).2.2 (address i none) = X.letter (hop X.q.core v i) k := by
  change X.raw.2 (Neighborhood.walks 2 (D.nav X.raw.1) (X.host v) (address i none)) _ = _
  rw [follows]; rfl

theorem agree_at (hh : X.word v k = Y.word w k) : Agree X.q.core Y.q.core v w :=
  agree _ _ _ _ (congrArg (fun t => t.2.1) hh)

def observe (hh : X.word v k = Y.word w k) : X.View Y v w k where
  sees x y := ∃ i, hop X.q.core v i = x ∧ hop Y.q.core w i = y
  self := ⟨none, rfl, rfl⟩
  nav j := ⟨some j, rfl, rfl⟩
  letter := by
    rintro _ _ ⟨i, rfl, rfl⟩
    rw [← X.letter_at, ← Y.letter_at, hh]
  labels := by
    rintro _ _ ⟨i, rfl, rfl⟩ j
    exact (X.agree_at Y hh).code X.q.full i i (some j)
  pair := by
    rintro _ _ _ _ ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩
    exact (X.agree_at Y hh).pair X.q.full i j

end Data
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-!
# Canonical numbering of restored neighbors

A neighbor is described by a parent channel, possibly stationary,
and the suffix in the other parent's hardware. Rank these pairs
inside the set of at most four actual neighbors.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X Y : Data A N r s u a b)
local notation "W" => Tether.width N r s
local notation "Z" => Tether.Host Unit r s W

abbrev parent (v : X.e.Space) := (cells v).1
abbrev seatAt (v : X.e.Space) := (cells v).2
abbrev child (v : X.G.V) (t : Z) : X.e.Space := cells.symm (v, t)
abbrev shell (v : X.e.Space) := X.e.adj v

theorem child_parent (v : X.G.V) (t : Z) : X.parent (X.child v t) = v :=
  congrArg Prod.fst (cells.apply_symm_apply (v, t))

theorem child_seat (v : X.G.V) (t : Z) : X.seatAt (X.child v t) = t :=
  congrArg Prod.snd (cells.apply_symm_apply (v, t))

theorem eq_child (v : X.e.Space) : X.child (X.parent v) (X.seatAt v) = v := cells.symm_apply_apply _

theorem project_edge {v y : X.e.Space} (h : y ∈ X.shell v) :
    X.parent y ∈ insert (X.parent v) (X.G.N (X.parent v)) :=
  project X.q.chart X.G.ns X.e.degree X.G.sub h

abbrev Key (d t : ℕ) := Option (B d) × B t

def key (v y : X.e.Space) : Key D.scheme.d (bits r s W) :=
  (X.q.chart.label (X.parent v) (X.parent y), suffix r s W (X.seatAt y))

def keys (v : X.e.Space) : ↥(X.shell v) ↪ Key D.scheme.d (bits r s W) where
  toFun y := X.key v y
  inj' y z he := by
    obtain ⟨hh, hr⟩ := Prod.mk.inj he
    have eq := X.q.chart.inj _ (X.project_edge y.property) (X.project_edge z.property) hh
    exact Subtype.ext (cells.injective (Prod.ext eq ((suffix ..).injective hr)))

def rank (v : X.e.Space) : ↥(X.shell v) ↪ B 3 :=
  History.Reset.rank (X.keys v) (by
    rw [Fintype.card_coe]; exact (Tether.adj_degree X.e.sw X.G.C X.core v).trans (by decide : 4 ≤ 2 ^ 3))

def index (v w : X.e.Space) := if h : w ∈ X.shell v then X.rank v ⟨w, h⟩ else 0

theorem decode {v w : X.e.Space} (h : w ∈ X.shell v) :
    hop X.q.core (X.parent v) (X.key v w).1 = X.parent w := by
  apply History.Reset.label_spec
  rcases mem_insert.mp (X.project_edge h) with he|he
  · exact .inl he
  right
  have hh : X.parent w ∈ D.adj X.G (X.parent v) := by simp [Template.adj, X.q.full, he]
  obtain ⟨j, hj, _⟩ := (X.q.core.edge _ _).mp hh
  exact ⟨j, X.host.injective ((X.q.core.host_nav _ _).trans hj)⟩

variable {X Y} {v : X.e.Space} {w : Y.e.Space}
    (h : Agree X.q.core Y.q.core (X.parent v) (Y.parent w))
    (eq : X.seatAt v = Y.seatAt w)

include h eq in
theorem neighbors (z : ↥(X.shell v)) : ∃ t : ↥(Y.shell w), X.keys v z = Y.keys w t := by
  let j := (X.key v z.val).1
  let w' := hop Y.q.core (Y.parent w) j
  let t := Y.child w' (X.seatAt z.val)
  have hv : hop X.q.core (X.parent v) j = X.parent z.val := X.decode z.property
  have l := h.pair X.q.full none j
  have l' := h.pair X.q.full j none
  have c := h.core none j
  rw [hv] at l l' c
  have mem := links_eq X.q.chart X.G.ns X.e.degree Y.q.chart Y.G.ns Y.e.degree l l' c
    (X.seatAt v) (X.seatAt z.val)
  change X.child (X.parent z.val) (X.seatAt z.val) ∈ X.shell (X.child (X.parent v) (X.seatAt v)) ↔
    t ∈ Y.shell (Y.child (Y.parent w) (X.seatAt v)) at mem
  rw [X.eq_child, X.eq_child, eq, Y.eq_child] at mem
  refine ⟨⟨t, mem.mp z.property⟩, ?_⟩
  change X.key v z.val = Y.key w t
  unfold key t
  rw [Y.child_parent, Y.child_seat]
  exact Prod.ext l.label rfl

include h eq in
theorem index_eq {z : X.e.Space} {t : Y.e.Space} (hz : z ∈ X.shell v) (ht : t ∈ Y.shell w)
    (same : X.key v z = Y.key w t) : X.index v z = Y.index w t := by
  simp only [index, dif_pos hz, dif_pos ht]
  exact History.Reset.rank_eq (neighbors h eq) (neighbors h.symm eq.symm) same

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

/-! # Choosing a single response table for all restored records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X Y : Data A N r s u a b)
local notation "W" => Tether.width N r s
local notation "L" => bits r s W
local notation "m" => D.scheme.m
local notation "Z" => Tether.Host Unit r s W

abbrev hostOut := Restore.host X.host r s W

def directory : Directory X.e.adj (m + L) :=
  Directory.numbered X.e.adj (Tether.adj_symm X.e.sw X.G.C X.G.cs) X.hostOut X.rank

abbrev frame := display X.q X.e X.loopless X.directory
abbrev pres := presents X.q X.e X.loopless X.directory
abbrev record := tape X.q X.e X.loopless X.directory

def combine (i : B m) (j : B L) := (Match.rowIndex m L).symm (i, j)

theorem child_address (v : X.G.V) (j : Z) :
    X.hostOut (X.child v j) = combine (X.host v) (suffix r s W j) := by
  unfold combine
  apply (Match.rowIndex m L).eq_symm_apply.mpr
  rw [hostOut, host_parts, cells.apply_symm_apply]

theorem child_active (v : B m) (j : B L) :
    combine v j ∈ Set.range X.hostOut ↔ D.live X.raw.1 v = true ∧ j ∈ Set.range (suffix r s W) := by
  rw [X.q.core.live]
  constructor
  · rintro ⟨y, hy⟩
    rw [← X.eq_child y, X.child_address] at hy
    obtain ⟨hv, hj⟩ := Prod.mk.inj ((Match.rowIndex m L).symm.injective hy)
    exact ⟨⟨_, hv⟩, _, hj⟩
  · rintro ⟨⟨v, rfl⟩, ⟨j, rfl⟩⟩
    exact ⟨X.child v j, X.child_address ..⟩

theorem record_idle (v : B (m + L)) (k : B D.scheme.h) (hv : v ∉ Set.range X.hostOut) :
    X.record v k = Script.vacant A.scheme := by
  have hh : (v, k, 0) ∉ Set.range (name X.e X.directory) := by
    rintro ⟨z, hz⟩; exact hv ⟨z.2, congrArg Prod.fst hz⟩
  exact Function.extend_apply' (dataAt X.q X.e X.loopless X.directory) (fun _ => Script.vacant A.scheme) _ hh

theorem directory_index : X.directory.index = X.index := by
  funext v w
  unfold directory Directory.numbered index
  dsimp only
  split_ifs <;> rfl

theorem record_at (v : X.G.V) (j : Z) (k : Cell D.scheme.h) :
    X.record (combine (X.host v) (suffix r s W j)) (cellIndex _ k) =
    X.f.encode X.p (fun i j => X.index i.2 j.2) (k, X.child v j) := by
  rw [← X.child_address]
  rw [← X.directory_index]
  exact tape_at X.q X.e X.loopless X.directory (k, X.child v j)

theorem agree_record {v : X.G.V} {w : Y.G.V} (k : Cell D.scheme.h)
    (h : X.word v k = Y.word w k) (j : Z) :
    X.record (combine (X.host v) (suffix r s W j)) (cellIndex _ k) =
      Y.record (combine (Y.host w) (suffix r s W j)) (cellIndex _ k) := by
  rw [X.record_at, Y.record_at]
  let f := X.observe Y h
  have hx : X.home (k, X.child v j) = v := X.child_parent v j
  have hy : Y.home (k, Y.child w j) = w := Y.child_parent w j
  have eq : X.seatAt (X.child v j) = Y.seatAt (Y.child w j) := (X.child_seat ..).trans (Y.child_seat ..).symm
  have hs : f.sites (k, X.child v j) (k, Y.child w j) := ⟨rfl, rfl, by rw [hx, hy]; exact f.self, eq⟩
  apply f.answer _ _ hs hx
  intro z t ht ha hb
  have hc : Agree X.q.core Y.q.core (X.parent (X.child v j)) (Y.parent (Y.child w j)) := by
    rw [X.child_parent, Y.child_parent]; exact X.agree_at Y h
  exact index_eq hc eq ha hb (Prod.ext (f.pair _ _ _ _ hs.2.2.1 ht.2.2.1).label
    (congrArg (suffix r s W) ht.2.2.2))

theorem uniform {v w : B m} {k : B D.scheme.h} (h : query A X.raw v k = query A Y.raw w k) (j : B L) :
    X.record (combine v j) k = Y.record (combine w j) k := by
  have hh : D.live X.raw.1 v = D.live Y.raw.1 w := congrArg (fun t : (Question A).obj => t.1) h
  have hv : combine v j ∈ Set.range X.hostOut ↔ combine w j ∈ Set.range Y.hostOut := by
    rw [X.child_active, Y.child_active, hh]
  by_cases he : combine v j ∈ Set.range X.hostOut
  · obtain ⟨hl, i, rfl⟩ := (X.child_active ..).mp he
    obtain ⟨v, rfl⟩ := (X.q.core.live _).mp hl
    obtain ⟨w, rfl⟩ := (Y.q.core.live _).mp (hh.symm.trans hl)
    obtain ⟨k, rfl⟩ := (cellIndex _).surjective k
    exact X.agree_record Y k h i
  · rw [X.record_idle _ _ he, Y.record_idle _ _ (mt hv.mpr he)]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

/-! # A short description of the new navigation rows -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X Y : Data A N r s u a b)
local notation "W" => Tether.width N r s
local notation "L" => bits r s W
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d

def Next (v : B (m + L)) (i : B 3) (t : X.e.Space) : Prop :=
  ∃ w, X.hostOut w = v ∧ t ∈ X.shell w ∧ X.directory.index w t = i

def jump (v : B (m + L)) (i : B 3) : Option (Key d L) :=
  if h : ∃ y, X.Next v i y then some (X.key h.choose_spec.choose h.choose) else none

theorem next_eq {v w : X.e.Space} {i : B 3} (h : w ∈ X.shell v) (hi : X.index v w = i) :
    X.jump (X.hostOut v) i = some (X.key v w) := by
  have ht : ∃ y, X.Next (X.hostOut v) i y := ⟨w, v, rfl, h, by rw [X.directory_index, hi]⟩
  unfold jump
  rw [dif_pos ht]
  have hu := ht.choose_spec.choose_spec
  have hv := X.hostOut.injective hu.1
  rw [hv] at hu ⊢
  have he := hu.2.2.trans hi.symm
  rw [X.directory_index, index, index, dif_pos hu.2.1, dif_pos h] at he
  exact congrArg (fun w => some (X.key v w)) (congrArg Subtype.val ((X.rank v).injective he))

theorem jump_eq {v : X.e.Space} {w : Y.e.Space} (h : Agree X.q.core Y.q.core (X.parent v) (Y.parent w))
    (eq : X.seatAt v = Y.seatAt w) (i : B 3) : X.jump (X.hostOut v) i = Y.jump (Y.hostOut w) i := by
  have transfer (X Y : Data A N r s u a b) (v : X.e.Space) (w : Y.e.Space)
      (h : Agree X.q.core Y.q.core (X.parent v) (Y.parent w)) (eq : X.seatAt v = Y.seatAt w)
      (ht : ∃ t, X.Next (X.hostOut v) i t) : X.jump (X.hostOut v) i = Y.jump (Y.hostOut w) i := by
    obtain ⟨z, t, he, hz, hi⟩ := ht
    have := X.hostOut.injective he
    subst t
    rw [X.directory_index] at hi
    obtain ⟨t, ht⟩ := neighbors h eq ⟨z, hz⟩
    have hm := index_eq h eq hz t.property ht
    rw [X.next_eq hz hi, Y.next_eq t.property (hm.symm.trans hi)]
    exact congrArg some ht
  by_cases ha : ∃ t, X.Next (X.hostOut v) i t
  · exact transfer _ _ _ _ h eq ha
  by_cases hb : ∃ t, Y.Next (Y.hostOut w) i t
  · exact (transfer _ _ _ _ h.symm eq.symm hb).symm
  rw [jump, jump, dif_neg ha, dif_neg hb]

theorem jump_idle {v : B (m + L)} (hv : v ∉ Set.range X.hostOut) (i : B 3) :
    X.jump v i = none := dif_neg fun ⟨_, t, h, _⟩ => hv ⟨t, h⟩

theorem navigate (v : B m) (j : B L) (i : B 3) :
    let w := combine v j
    X.directory.nav w i = (X.jump w i).elim w (fun z => combine (step (D.nav X.raw.1) v z.1) z.2) ∧
      X.directory.flags w i = (X.jump w i).isSome := by
  let w := combine v j
  change X.directory.nav w i = _ ∧ _
  have flags : X.directory.flags w i = true ↔ ∃ t, X.Next w i t := by
    exact @decide_eq_true_iff _ (Classical.propDecidable _)
  by_cases ht : ∃ t, X.Next w i t
  · obtain ⟨z, t, he, hz, hi⟩ := ht
    have hj := X.next_eq hz (X.directory_index ▸ hi)
    rw [he] at hj
    change X.directory.nav w i = (X.jump w i).elim w _ ∧ X.directory.flags w i = (X.jump w i).isSome
    rw [hj]
    refine ⟨?_, flags.mpr ⟨z, t, he, hz, hi⟩⟩
    have hv := X.directory.nav_link t z hz
    change X.directory.nav (X.hostOut t) (X.directory.index t z) = X.hostOut z at hv
    rw [he, hi] at hv
    rw [hv]
    have hp : X.host (X.parent t) = v := by
      rw [← X.eq_child t, X.child_address] at he
      exact (Prod.mk.inj ((Match.rowIndex m L).symm.injective he)).1
    have hs : step (D.nav X.raw.1) v (X.key t z).1 = X.host (X.parent z) := by
      rw [← hp, ← X.decode hz]
      cases (X.key t z).1 <;> first | rfl | exact (X.q.core.host_nav ..).symm
    change X.hostOut z = combine (step (D.nav X.raw.1) v (X.key t z).1) _
    rw [hs]
    exact ((congrArg X.hostOut (X.eq_child z)).symm.trans (X.child_address ..))
  · have hj : X.jump w i = none := dif_neg ht
    change X.directory.nav w i = (X.jump w i).elim w _ ∧ X.directory.flags w i = (X.jump w i).isSome
    rw [hj]
    refine ⟨?_, Bool.eq_false_iff.mpr (mt flags.mp ht)⟩
    exact dif_neg ht

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

/-! # A single local lookup for the child header and the block record -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Packing Coloring
open scoped Classical

abbrev Hint (d l : ℕ) := Format.pair .bit (.pair .bit (.pair (.addr d) (.addr l)))
abbrev Output (ℓ d l : ℕ) := Format.pair (.addr ℓ) (.pair .bit (.vec 3 (Hint d l)))

def hint {d l : ℕ} (j : B l) : Option (Data.Key d l) → (Hint d l).obj
  | none => (false, false, 0, j)
  | some (none, k) => (true, false, 0, k)
  | some (some i, k) => (true, true, i, k)

def follow {m d l : ℕ} (g : B m → B d → B m) (v : B m) (q : (Hint d l).obj) :=
  (Match.rowIndex m l).symm (if q.2.1 then g v q.2.2.1 else v, q.2.2.2)

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (N r s : ℕ)
local notation "W" => Tether.width N r s
local notation "L" => bits r s W
local notation "m" => D.scheme.m
local notation "h" => D.scheme.h
local notation "d" => D.scheme.d

abbrev Query := Format.pair (.addr h) (.pair (.addr L) (Question A))
abbrev Reply := Output (script A.scheme).width d L
abbrev Replies := Format.vec (m + L) (.vec h (Reply A N r s))

def ask (x : A.format.obj) (i : B (m + L)) (k : B h) : (Query A N r s).obj :=
  (k, (Match.rowIndex m L i).2, query A x (Match.rowIndex m L i).1 k)

namespace Data
variable {A N r s} {u : ℕ} {a b : Wire} (X Y : Data A N r s u a b)

def respond : (Replies A N r s).obj := fun i k =>
  ((script A.scheme).serial (X.record i k), decide (i ∈ Set.range X.hostOut),
    fun j => hint (Match.rowIndex m L i).2 (X.jump i j))

theorem same_jump {v w : B m} {k : B h} (he : query A X.raw v k = query A Y.raw w k) (j : B L) (i : B 3) :
    X.jump (combine v j) i = Y.jump (combine w j) i := by
  have hh : D.live X.raw.1 v = D.live Y.raw.1 w := congrArg (fun t : (Question A).obj => t.1) he
  have hv : combine v j ∈ Set.range X.hostOut ↔ combine w j ∈ Set.range Y.hostOut := by
    rw [X.child_active, Y.child_active, hh]
  by_cases hx : combine v j ∈ Set.range X.hostOut
  · obtain ⟨hl, z, rfl⟩ := (X.child_active ..).mp hx
    obtain ⟨v, rfl⟩ := (X.q.core.live _).mp hl
    obtain ⟨w, rfl⟩ := (Y.q.core.live _).mp (hh.symm.trans hl)
    obtain ⟨k, rfl⟩ := (cellIndex _).surjective k
    rw [← X.child_address, ← Y.child_address]
    apply X.jump_eq Y
    · rw [X.child_parent, Y.child_parent]; exact X.agree_at Y he
    · rw [X.child_seat, Y.child_seat]
  · rw [X.jump_idle hx, Y.jump_idle (mt hv.mpr hx)]

theorem consistent {v w : B (m + L)} {j k : B h} (he : ask A N r s X.raw v j = ask A N r s Y.raw w k) :
    X.respond v j = Y.respond w k := by
  obtain ⟨⟨x, i⟩, rfl⟩ := (Match.rowIndex m L).symm.surjective v
  obtain ⟨⟨y, l⟩, rfl⟩ := (Match.rowIndex m L).symm.surjective w
  simp only [ask, Equiv.apply_symm_apply, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, he⟩ := he
  have hv : combine x i ∈ Set.range X.hostOut ↔ combine y i ∈ Set.range Y.hostOut := by
    have hh : D.live X.raw.1 x = D.live Y.raw.1 y := congrArg (fun t : (Question A).obj => t.1) he
    rw [X.child_active, Y.child_active, hh]
  simp only [respond, Equiv.apply_symm_apply]
  exact Prod.ext (congrArg (script A.scheme).serial (X.uniform Y he i)) (Prod.ext (decide_eq_decide.mpr hv)
    (funext fun t => congrArg (hint i) (X.same_jump Y he i t)))

end Data

def render {u : ℕ} (g : B m → B d → B m) (x : (Replies A N r s).obj) :
    (template A.scheme (m + L) h u).format.obj :=
  let lab i k := (x i k).1
  let z i j := (x i 0).2.2 j
  (fun i => (fun j => follow g (Match.rowIndex m L i).1 (z i j), lab i),
   fun i => (((x i 0).2.1, false), fun j => ((z i j).1, (z i j).1), lab i))

variable {A N r s} {u : ℕ} {a b : Wire}
theorem Data.rendered (X : Data A N r s u a b) : render A N r s (D.nav X.raw.1) X.respond = X.frame := by
  have hr (i : B (m + L)) (j : B 3) :
      follow (D.nav X.raw.1) (Match.rowIndex m L i).1 ((X.respond i 0).2.2 j) = X.directory.nav i j ∧
      ((X.respond i 0).2.2 j).1 = X.directory.flags i j := by
    obtain ⟨⟨v, l⟩, rfl⟩ := (Match.rowIndex m L).symm.surjective i
    simp only [Data.respond, Equiv.apply_symm_apply]
    change follow _ _ (hint l (X.jump (Data.combine v l) j)) = X.directory.nav (Data.combine v l) j ∧
      (hint l (X.jump (Data.combine v l) j)).1 = X.directory.flags (Data.combine v l) j
    rw [(X.navigate v l j).1, (X.navigate v l j).2]
    rcases X.jump (Data.combine v l) j with _|⟨_|_, k⟩ <;> exact ⟨rfl, rfl⟩
  exact Prod.ext (funext fun v => Prod.ext (funext fun j => (hr v j).1) rfl)
    (funext fun v => Prod.ext rfl (Prod.ext (funext fun j => Prod.ext (hr v j).2 (hr v j).2) rfl))

theorem lookup_exists :
    ∃ g : (Query A N r s).obj → (Reply A N r s).obj,
      ∀ (X : Data A N r s u a b) v j, g (ask A N r s X.raw v j) = X.respond v j := by
  let rel q z := ∃ X : Data A N r s u a b, ∃ v j, ask A N r s X.raw v j = q ∧ X.respond v j = z
  let g q := if t : ∃ z, rel q z then t.choose else (Reply A N r s).serial.symm 0
  refine ⟨g, fun X v j => ?_⟩
  have e : ∃ z, rel (ask A N r s X.raw v j) z := ⟨_, X, v, j, rfl, rfl⟩
  obtain ⟨Y, w, k, hq, he⟩ := e.choose_spec
  exact (dif_pos e).trans (he.symm.trans (Y.consistent X hq))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Gathering short labels for the restoration dictionary -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (N r s : ℕ)
local notation "W" => bits r s (Tether.width N r s)
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "h" => D.scheme.h

abbrev Queries := Format.vec (m + W) (.vec h (Query A N r s))
abbrev ReadyQueries := Format.pair (Neighborhood.Rows m d) (Queries A N r s)
abbrev Source := Format.pair (.vec m .bit) (.pair (Raw m d) A.scheme.format)
abbrev Gathered := Format.pair (.vec m .bit) (.pair (.vec m (Preview d)) (Fmt.groups m d h (Letters A)))

def collect (x : A.format.obj) : (Source A).obj :=
  (D.live x.1, (D.nav x.1, D.flags x.1), A.rows x)

def gathered (x : A.format.obj) : (Gathered A).obj :=
  (D.live x.1, preview D x.1, Window.reads 2 (A.rows x))

def spread (x : (Gathered A).obj) : (ReadyQueries A N r s).obj :=
  (fun v => (x.2.2 v).1, fun v k =>
    let w := Match.rowIndex m W v
    (k, w.2, x.1 w.1, x.2.1 w.1, (x.2.2 w.1).2 k))

theorem collect_net : Circuit F A.format (Source A) (collect A) (A.format.width + 2 * (Source A).width) := by
  let tap : (Source A).pins → A.format.pins
    | .inl (v, i) => .inl (.inr (v, .inl (.inl i)))
    | .inr (.inl (.inl (v, j))) => .inl (.inl (v, .inl j))
    | .inr (.inl (.inr (v, j))) => .inl (.inr (v, .inr (.inl j)))
    | .inr (.inr (v, .inl j)) => .inl (.inl (v, .inl j))
    | .inr (.inr (v, .inr j)) => .inr (v, j)
  exact Circuit.project tap (by rintro x (⟨v, i⟩|(⟨v, j⟩|⟨v, j⟩)|⟨v, j|j⟩) <;> rfl)

theorem spread_net : Circuit F (Gathered A) (ReadyQueries A N r s) (spread A N r s)
    ((Gathered A).width + 34 * (ReadyQueries A N r s).width) := by
  apply Window.Tile.project_const
  rintro (⟨v, i⟩|⟨v, k, i|i|i|i|i⟩)
  · exact .inl ⟨.inr (.inr (v, .inl i)), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr h).code k i, fun _ => rfl⟩
  · exact .inr ⟨(Format.addr W).code (Match.rowIndex m W v).2 i, fun _ => rfl⟩
  · exact .inl ⟨.inl ((Match.rowIndex m W v).1, i), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inl ((Match.rowIndex m W v).1, i)), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inr ((Match.rowIndex m W v).1, .inr (k, i))), fun _ => rfl⟩

def queryCost (v z : ℕ) :=
  4 * (A.format.width + 2 * (Source A).width)+
    (4 * (Format.vec m .bit).width + (4 * (2 ^ m * (100 + (m + 2 ^ radius d)) ^ 60) + 3 * Window.readCost m d v z))+
    4 * ((Gathered A).width + 34 * (ReadyQueries A N r s).width)

variable {A N r s} {u w v z : ℕ} {a b : Wire} {P : Set (Table F)}

theorem queries (hw : 3 ≤ w) (ht : Access F w P (m + d) v z)
    (cap : 2 ^ h * (Letters A).width ≤ v) :
    Computes F w P A.format (ReadyQueries A N r s) (fun X : Data A N r s u a b => X.raw)
      (fun X => (D.nav X.raw.1, ask A N r s X.raw)) (fun _ => 1) (queryCost A N r s v z) := by
  let I := Data A N r s u a b
  let live := Format.vec m .bit
  have start := Computes.of_map (L := P) (x := fun X : I => X.raw)
    (Map.circuit hw (collect_net A)) (fun _ => rfl)
  have keep := Computes.of_map (L := P) (x := fun X : I => D.live X.raw.1)
    (Map.circuit hw (Circuit.id F live)) (fun _ => rfl)
  obtain ⟨t, hg, hb⟩ := cheap_preview F («m» := m) («d» := d) le_rfl
  have hc : Circuit F (Raw m d) (.vec m (Preview d)) inspect (2 ^ m * (100 + (m + 2 ^ radius d)) ^ 60) :=
    hg.mono (by omega)
  have scan := Computes.of_map (L := P) (x := fun X : I => (collect A X.raw).2.1)
    (Map.circuit hw hc) (fun _ => rfl)
  have move := Window.reads_net hw ht (fun X : I => A.rows X.raw) (fun X => X.q.core.reciprocal) cap
  have stop := Computes.of_map (L := P) (x := fun X : I => gathered A X.raw)
    (Map.circuit hw (spread_net A N r s)) (fun _ => rfl)
  have done := (start.comp (keep.par (scan.par move))).comp stop
  simp only [one_mul] at done
  exact done

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Reconstructing long addresses from bounded selectors -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing Finset
open scoped Classical

variable {F : Type} [Field F]

theorem local_map {P Q : Format} {g : P.obj → Q.obj} {R : ℕ}
    (hp : ∀ j : Q.pins, ∃ z : Finset P.pins, z.card ≤ R ∧ ∀ x y,
      (∀ k ∈ z, P.code x k = P.code y k) → Q.code (g x) j = Q.code (g y) j) :
    Circuit F P Q g (P.width + Install.localCost R * Q.width) := by
  have h : Install.Depends (Q.code ∘ g ∘ P.code.symm) R := by
    intro j
    obtain ⟨z, hz, he⟩ := hp j
    refine ⟨z, hz, fun x y h => he _ _ ?_⟩
    simpa only [Equiv.apply_symm_apply] using h
  exact h.bnet F

private abbrev Before (m d h l ℓ : ℕ) :=
  Format.pair (Neighborhood.Rows m d) (.vec (m + l) (.vec h (Output ℓ d l)))

private abbrev After (m _d h l ℓ : ℕ) :=
  Format.pair (Fmt.rows (m + l) 3 h (.addr ℓ))
    (.vec (m + l) (.pair (.pair .bit .bit) (.pair (Group.Flags 3) (.vec h (.addr ℓ)))))

private def rr {m d h l ℓ : ℕ} (x : (Before m d h l ℓ).obj) : (After m d h l ℓ).obj :=
  let lab i k := (x.2 i k).1
  let z i j := (x.2 i 0).2.2 j
  (fun i => (fun j => follow x.1 (Match.rowIndex m l i).1 (z i j), lab i),
   fun i => (((x.2 i 0).2.1, false), fun j => ((z i j).1, (z i j).1), lab i))

private theorem build (m d h L ℓ : ℕ) :
    Circuit F (Before m d h L ℓ) (After m d h L ℓ) rr
      ((Before m d h L ℓ).width + Install.localCost (2 ^ d + (Hint d L).width) * (After m d h L ℓ).width) := by
  let P := Before m d h L ℓ
  let Q := After m d h L ℓ
  let g : P.obj → Q.obj := rr
  let R := 2 ^ d + (Hint d L).width
  have hr : 1 ≤ R := (Nat.two_pow_pos d).trans_le (Nat.le_add_right _ _)
  let ok (j : Q.pins) := ∃ z : Finset P.pins, z.card ≤ R ∧ ∀ x y,
    (∀ k ∈ z, P.code x k = P.code y k) → Q.code (g x) j = Q.code (g y) j
  have pick {j : Q.pins} (i : P.pins) (eq : ∀ x, Q.code (g x) j = P.code x i) : ok j :=
    ⟨{i}, by simpa using hr, fun x y he => (eq _).trans ((he i (by simp)).trans (eq _).symm)⟩
  apply local_map
  change ∀ j, ok j
  rintro (⟨v, ⟨j, b⟩|⟨k, b⟩⟩|⟨v, (b|b)|⟨j, b|b⟩|⟨k, b⟩⟩)
  · obtain ⟨z, hz⟩ := Match.append_pin m L b
    let v₀ := (Match.rowIndex m L v).1
    let tick (x : P.obj) := (x.2 v 0).2.2 j
    let lift : (Hint d L).pins → P.pins := fun i => .inr (v, 0, .inr (.inr (j, i)))
    have eq (x : P.obj) : Q.code (g x) (.inl (v, .inl (j, b))) =
        z.elim ((Format.addr m).code (if (tick x).2.1 then x.1 v₀ (tick x).2.2.1 else v₀))
          ((Format.addr L).code (tick x).2.2.2) := by
      change (Format.addr (m + L)).code (follow x.1 v₀ (tick x)) b = _
      unfold follow
      rw [hz]
    rcases z with k|k
    · let src : B d → P.pins := fun i => .inl (v₀, i, k)
      refine ⟨univ.image src ∪ univ.image lift, ?_, ?_⟩
      · exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans_eq (by simp)) card_image_le)
      · intro x y he
        have ht : tick x = tick y := by
          apply (Hint d L).code.injective
          funext i
          exact he _ (mem_union_right _ (mem_image_of_mem lift (mem_univ i)))
        rw [eq, eq, ht]
        simp only [Sum.elim_inl]
        split
        · exact he _ (mem_union_left _ (mem_image_of_mem src (mem_univ _)))
        · rfl
    · exact pick (lift (.inr (.inr (.inr k)))) (fun x => eq x)
  · exact pick (.inr (v, k, .inl b)) (fun _ => rfl)
  · exact pick (.inr (v, 0, .inr (.inl b))) (fun _ => rfl)
  · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
  · exact pick (.inr (v, 0, .inr (.inr (j, .inl b)))) (fun _ => rfl)
  · exact pick (.inr (v, 0, .inr (.inr (j, .inl b)))) (fun _ => rfl)
  · exact pick (.inr (v, k, .inl b)) (fun _ => rfl)

variable {D : Template F} (A : Attachment D) (N r s : ℕ)
local notation "L" => bits r s (Tether.width N r s)
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "h" => D.scheme.h

abbrev RawReply := Format.pair (Neighborhood.Rows m d) (Replies A N r s)
abbrev result (u : ℕ) := template A.scheme (m + L) h u
def readsBound (_ : Attachment D) (N r s : ℕ) := 2 ^ d + (Hint d (bits r s (Tether.width N r s))).width

theorem render_circuit (u : ℕ) :
    Circuit F (RawReply A N r s) (result A N r s u).format
      (fun x => render A N r s x.1 x.2)
      ((RawReply A N r s).width + Install.localCost (readsBound A N r s) * (result A N r s u).format.width) :=
  build m d h L (script A.scheme).width

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Cost of writing a restored board from the attachment format -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (N r s : ℕ)
local notation "B'" => bits r s (Tether.width N r s)
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "h" => D.scheme.h

def gateWidth := (Query A N r s).width + (Reply A N r s).width

def cost (u v z : ℕ) :=
  queryCost A N r s v z +
    (4 * (Neighborhood.Rows m d).width + 2 ^ (m + B') * (2 ^ h * (1 + (Query A N r s).width + (Reply A N r s).width))) +
    4 * ((RawReply A N r s).width + Install.localCost (readsBound A N r s) * (result A N r s u).format.width)

variable {A N r s} {u : ℕ} {a b : Wire}

theorem control :
    ∃ gate : Table F, ∀ {w v z : ℕ} {P : Set (Table F)}, 3 ≤ w → gate ∈ P →
      gateWidth A N r s ≤ w → Access F w P (m + d) v z → 2 ^ h * (Letters A).width ≤ v →
      Computes F w P A.format (result A N r s u).format
        (fun X : Data A N r s u a b => X.raw) (fun X => X.frame) (fun _ => 1) (cost A N r s u v z) := by
  let I := Data A N r s u a b
  obtain ⟨g, hg⟩ := lookup_exists (A := A) (N := N) (r := r) (s := s) (a := a) (b := b) (u := u)
  let gate := lookup F (Query A N r s) (Reply A N r s) (fun x y => @ite F (g x = y) (Classical.propDecidable _) 1 0)
  refine ⟨gate, ?_⟩
  intro w v z P hw allowed wide ht cap
  have one : Map F w P (Query A N r s) (Reply A N r s) g
      (1 + (Query A N r s).width + (Reply A N r s).width) := Kernel.lookup wide allowed
  have all := Map.vec _ (fun _ : B (m + B') => Map.vec _ (fun _ : B h => one))
  have keep := Map.circuit (L := P) hw (Circuit.id F (Neighborhood.Rows m d))
  have start := queries (a := a) (b := b) (u := u) (N := N) (r := r) (s := s) hw ht cap
  have go := Computes.of_map (A := ReadyQueries A N r s) (B := RawReply A N r s) (x := fun X : I => (D.nav X.raw.1, ask A N r s X.raw))
    (y := fun X : I => (D.nav X.raw.1, X.respond)) (keep.par all)
    (fun X => Prod.ext rfl (funext fun i => funext fun j => hg X i j))
  have finish := Computes.of_map (A := RawReply A N r s) (B := (result A N r s u).format) (L := P) (x := fun X : I => (D.nav X.raw.1, X.respond))
    (Map.circuit hw (render_circuit A N r s u)) (fun X => X.rendered)
  have run := (start.comp go).comp finish
  simp only [one_mul] at run
  exact run

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-!
# Locating each exposed span after restoration

The suffix is determined by the old letter and the station index.
Every bit keeps its offset in the assigned span.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (N r s u : ℕ)
local notation "W" => Tether.width N r s

abbrev Occupied (l : B A.ℓ) := {i : B A.k // A.live l i = true ∧ i ≠ 0}

def destination (l : B A.ℓ) (i : B A.k) : B (bits r s W) :=
  if he : A.live l i = true ∧ i ≠ 0 then
    if h : Fintype.card (Occupied A l) ≤ r then
      suffix r s W (Tether.member ((), History.Reset.rank (Function.Embedding.subtype _) h ⟨i, he⟩))
    else 0
  else 0

def shift (raw : A.format.obj) (t : A.scheme.Span) : (result A N r s u).scheme.Span :=
  ((Data.combine t.1.1 (destination A N r s (raw.2 t.1.1 t.1.2.1) t.1.2.2), t.1.2.1, 0),
    Chain.Frame.pair A.e (A.scheme.direction (A.rows raw) t, t.2))

namespace Data
variable {A N r s u} {a b : Wire} (X : Data A N r s u a b)

private def occupied (z : X.G.V × Cell D.scheme.h) :
    Attachment.Encloses.Members z ≃ Occupied A (X.letter z.1 z.2) := by
  let f (t : Attachment.Encloses.Members z) : Occupied A (X.letter z.1 z.2) :=
    ⟨X.q.slot t.val, (X.exists_iff ..).mp ⟨.inr t.val, t.property, rfl⟩, X.q.positive t.val⟩
  refine Equiv.ofBijective f ⟨fun i j he => (X.q.memberKey z).injective (congrArg Subtype.val he), ?_⟩
  rintro ⟨j, hj, h0⟩
  obtain ⟨w, hw, he⟩ := (X.exists_iff ..).mpr hj
  rcases w with w|t
  · exact (h0 he.symm).elim
  · exact ⟨⟨t, hw⟩, Subtype.ext he⟩

theorem destination_eq (t : X.T) :
    destination A N r s (X.tag (.inr t)).1 (X.tag (.inr t)).2 =
      suffix r s W (Tether.member ((), X.e.slot t)) := by
  let z := X.G.park t
  let l := X.letter z.1 z.2
  let v := X.occupied z
  have hv : ∀ i, (v i).val = X.q.memberKey z i := fun _ => rfl
  have hc : Fintype.card (Occupied A l) ≤ r := by
    rw [← Fintype.card_congr v]
    refine LE.le.trans ?_ (Fintype.card_fin r).le
    apply Fintype.card_le_of_injective (fun i => X.e.slot i.val)
    exact fun i j h => Subtype.ext (X.e.unique (Prod.ext (i.property.trans j.property.symm) h))
  have hi : A.live l (X.q.slot t) = true ∧ X.q.slot t ≠ 0 := (v ⟨t, rfl⟩).property
  unfold tag
  rw [X.token]
  change destination A N r s l (X.q.slot t) = _
  rw [destination, dif_pos hi, dif_pos hc]
  apply congrArg (fun i => suffix r s W (Tether.member ((), i)))
  change _ = X.q.number X.allocation t
  rw [X.q.number_at X.allocation t z rfl]
  exact History.Reset.rank_eq (fun i => ⟨v.symm i, (congrArg Subtype.val (v.apply_symm_apply i)).symm.trans (hv _)⟩)
    (fun i => ⟨v i, (hv i).symm⟩) rfl

theorem boundary_shift (i : slots a ⊕ slots b) :
    let x := (X.p.boundary i).val
    let y := (X.pres.pres.boundary i).val
    y.1 = shift A N r s u X.raw x.1 ∧ y.2.val = x.2.val ∧
      (result A N r s u).scheme.width X.frame.1 y.1 = A.scheme.width (A.rows X.raw) x.1 := by
  let g := written X.q X.e X.loopless X.directory
  let t := boundaryEnd X.route.graph i
  let j := boundaryEnd X.old i
  have hx : (X.p.boundary i).val = X.p.toSeating.ends j := by cases i <;> rfl
  have hy : (X.pres.pres.boundary i).val = g.seating.ends t := by cases i <;> rfl
  have he : X.f.old X.p t = X.p.toSeating.ends j := X.f.old_boundary X.p i
  have ord : (g.seating.ends t).2.val = (X.p.toSeating.ends j).2.val :=
    (g.ends _).2.trans (congrArg (fun q => q.2.val) he)
  have sz : (result A N r s u).scheme.width X.frame.1 (g.seating.ends t).1 =
      A.scheme.width (A.rows X.raw) (X.p.toSeating.ends j).1 := by rw [(g.ends _).1, g.size, he]
  rw [hx, hy]
  refine ⟨(g.ends _).1.trans ?_, ord, sz⟩
  have eqt : t = X.route.original j := by cases i <;> rfl
  obtain ⟨u', hu⟩ : ∃ u' : X.T, X.old.station j = .inr u' := by
    cases i <;> exact ⟨_, rfl⟩
  have site := (X.span_at j).trans (congrArg (fun v => (X.p.vertex v, X.port j)) hu)
  have dir := X.q.directed j
  unfold Written.span shift
  change (g.vertex (X.route.graph.station t), X.f.lane X.p t) = _
  rw [Chain.Frame.lane, he, eqt, X.route.station_original, X.route.side_original, dir, site, hu]
  change ((X.hostOut (Tether.member ((X.G.park u').1, X.e.slot u')), cellIndex _ (X.G.park u').2, 0), _) =
    ((combine (X.p.vertex (.inr u')).1 (destination A N r s (X.tag (.inr u')).1 (X.tag (.inr u')).2),
      (X.p.vertex (.inr u')).2.1, 0), _)
  rw [X.destination_eq, X.vertex]
  exact congrArg (fun y => ((y, cellIndex _ (X.G.park u').2, (0 : B 0)), _))
    (X.child_address (X.G.park u').1 (Tether.member ((), X.e.slot u')))

end Data
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.ContractRates -/

/-!
# Pairing the two contacts of a terminal wire

One extra bit distinguishes self from a numbered neighbor.
Positions naming their own host, including unused positions,
are fixed individually.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring
open scoped Classical

def hop {d : ℕ} : Option (B d) ↪ B (d + 1) :=
  (⟨fun i => i.elim (0, 0) (fun j => (j, 1)), by
    rintro (_|i) (_|j) h
    · rfl
    · exact ((by decide : (0 : B 1) ≠ 1) (congrArg Prod.snd h)).elim
    · exact ((by decide : (1 : B 1) ≠ 0) (congrArg Prod.snd h)).elim
    · exact congrArg some (Prod.mk.inj h).1⟩ : Option (B d) ↪ B d × B 1).trans
      (Match.rowIndex d 1).symm.toEmbedding

def reverseHop (d : ℕ) (p : B d → Bool) : B (d + 1) :=
  (Format.addr (d + 1)).code.symm fun i =>
    decide (∃ j, p j = true ∧ (Format.addr (d + 1)).code (hop (some j)) i = true)

private theorem reverse_of_unique {d : ℕ} {p : B d → Bool} (j : B d)
    (h : ∀ k, p k = true ↔ k = j) : reverseHop d p = hop (some j) := by
  unfold reverseHop
  apply (Format.addr (d + 1)).code.symm_apply_eq.mpr
  funext i
  simp [h]

variable {F : Type} (S : Scheme F) (r : S.format.obj)
local notation "idx" => Match.rowIndex S.m (S.d + 1)

abbrev Flags := Format.vec S.m (.vec S.d .bit)
def flags : (Flags S).obj := fun i j => decide ((r i).1 j = i)
abbrev contact (v : B S.m) (i : Option (B S.d)) := (idx).symm (v, hop i)

def extended (v : B S.m) (i : B (S.d + 1)) :=
  let j := Match.rowIndex S.d 1 i
  if j.2 = 1 then (r v).1 j.1 else v

theorem extended_self (v : B S.m) : extended S r v (hop none) = v := by
  change extended S r v ((Match.rowIndex _ _).symm (0, 0)) = v
  simp [extended]

theorem extended_peer (v : B S.m) (j : B S.d) : extended S r v (hop (some j)) = (r v).1 j := by
  change extended S r v ((Match.rowIndex _ _).symm (j, 1)) = _
  simp only [extended, Equiv.apply_symm_apply, ite_true]

def perm (i : B (S.m + (S.d + 1))) :=
  let x := idx i
  let y := extended S r x.1 x.2
  (idx).symm (y, if y = x.1 then x.2 else reverseHop S.d (fun j => decide ((r y).1 j = x.1)))

theorem perm_self (v : B S.m) : perm S r (contact S v none) = contact S v none := by
  simp only [perm, contact, Equiv.apply_symm_apply, extended_self, ite_true]

variable (hr : Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) r)
include hr

theorem perm_link (v w : B S.m) (i j : B S.d) (h : v ≠ w) (hv : (r v).1 i = w) (hw : (r w).1 j = v) :
    perm S r (contact S v (some i)) = contact S w (some j) := by
  have he := hr v i (hv.trans_ne h.symm)
  rw [hv] at he
  have eq : reverseHop S.d (fun l => decide ((r w).1 l = v)) = hop (some j) := by
    apply reverse_of_unique
    intro k
    rw [decide_eq_true_eq]
    exact ⟨fun h => he.unique h hw, fun h => h ▸ hw⟩
  simp only [perm, contact, Equiv.apply_symm_apply, extended_peer, hv, if_neg h.symm, eq]

theorem perm_involutive : Function.Involutive (perm S r) := by
  intro i
  obtain ⟨⟨v, j⟩, rfl⟩ := (idx).symm.surjective i
  by_cases he : extended S r v j = v
  · have hh : perm S r ((idx).symm (v, j)) = (idx).symm (v, j) := by
      simp only [perm, Equiv.apply_symm_apply, he, ite_true]
    rw [hh, hh]
  let a := Match.rowIndex S.d 1 j
  have ht : a.2 = 1 := by
    by_contra hn
    exact he (if_neg hn)
  have hj : j = hop (some a.1) := (Match.rowIndex S.d 1).eq_symm_apply.mpr (Prod.ext rfl ht)
  rw [hj, extended_peer] at he
  obtain ⟨k, hk, _⟩ := hr v a.1 he
  rw [hj]
  change perm S r (perm S r (contact S v (some a.1))) = _
  rw [perm_link S r hr _ _ _ k (Ne.symm he) rfl hk, perm_link S r hr _ _ _ _ he hk rfl]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

/-! # A reverse address from simultaneous neighbor flags -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring Install
open scoped Classical

private theorem any_net (F : Type) [Field F] (d : ℕ) :
    Circuit F (.vec d .bit) .bit (fun x => decide (∃ i, x i = true)) (2 * 2 ^ d + 1) := by
  have h := (BNet.any F (B d)).rename (Equiv.prodUnique (B d) Unit).symm (.refl _)
  rw [Fintype.card_fin] at h
  unfold Circuit
  convert h using 1
  funext x u
  change decide (∃ i, x (i, ()) = true) = _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, decide_eq_true_eq]
  rfl

theorem reverseNet (F : Type) [Field F] (d : ℕ) :
    Circuit F (.vec d .bit) (.addr (d + 1)) (reverseHop d) (100 * (2 ^ d) ^ 2) := by
  let X := Format.vec d .bit
  let Y := Format.vec d X
  let A := Format.addr (d + 1)
  have hd : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  let e : A.pins ↪ B d := (Fintype.equivFin A.pins).toEmbedding.trans
    (Fin.castLEEmb ((Format.width_addr _).le.trans hd))
  let mask (i j : B d) := Function.extend e (A.code (hop (some j))) (fun _ => false) i
  let send (x : X.obj) : Y.obj := fun i j => x j && mask i j
  let take (x : X.obj) : A.obj := A.code.symm (fun i => x (e i))
  have hs : Depends (Y.code ∘ send ∘ X.code.symm) 1 := by
    rintro ⟨i, j, t⟩
    exact ⟨{(j, ())}, by simp, fun _ _ h => congrArg (· && mask i j) (h (j, ()) (by simp))⟩
  have hr : Circuit F X A take (X.width + 2 * A.width) :=
    Circuit.project (fun i => (e i, ())) (fun x i => congrFun (A.code.apply_symm_apply _) i)
  let row (x : X.obj) := decide (∃ j, x j = true)
  have ho : Circuit F Y X (fun x i => row (x i)) (2 ^ d * (2 * 2 ^ d + 1)) :=
    Circuit.map _ (fun _ => any_net F d)
  have hm : Circuit F X Y send (X.width + 34 * Y.width) := hs.bnet F
  have eqn : take ∘ (fun x i => row (x i)) ∘ send = reverseHop d := by
    funext x
    apply congrArg A.code.symm
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [row, send, mask, e.injective.extend_apply, A]
  rw [← eqn]
  refine ((hm.comp ho).comp hr).mono ?_
  simp only [X, Y, A, Format.width_vec]
  rw [Format.width_bit, Format.width_addr, mul_one]
  have hp : 1 ≤ 2 ^ d := Nat.two_pow_pos d
  nlinarith

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

/-!
# Testing one proposed transfer

Both banks may contain arbitrary bits. Retain the exact indicator
on all inputs, including malformed local control records.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring Rounds.Contraction
open scoped Classical

variable {F : Type} [Field F] (W : Prices F)
variable {m k k' V V' p w n : ℕ}
local notation "Z" => Fmt.payload m V k
local notation "X" => Fmt.payload m V' k'
local notation "C" => PeerLayout.S m V k m V' k' (2 ^ p)
local notation "U" => Payload.Script m m p w n

def checker (z : ((U).pair Z).obj) (x : (X).obj) : F :=
  (C).kernel F (Payload.Script.decode le_rfl z.1, z.2) x

theorem checker_net {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) (hm : 1 ≤ m)
    (ht : 2 ^ p * ((max k k' + 1) * (2 ^ m + 2 ^ m)) < 2 ^ W.w) :
    Kernel F u L ((U).pair Z) X checker (W.shipment (Z).width m V k m V' k' p w n) := by
  let v := (Payload.Script.item w p n).width + W.w ^ W.power
  have hm' : m ≤ W.w := ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (((Nat.le_add_left _ _).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))).trans_lt ht)).le
  obtain ⟨a, ha, tag⟩ := W.tag m v hm hm' (Nat.le_add_left ..)
  have decode := Payload.Script.decode_net (L := L) (V := V) (k := k) (V' := V') (k' := k')
    (w := w) (n := n) hu (le_rfl : 2 ^ p ≤ 2 ^ p) tag tag (Nat.le_add_right _ _)
  have kernel : Kernel F u L ((C).control.pair Z) X ((C).kernel F)
      (W.transferCost m V k m V' k' p) := by
    have h := payload_kernel (K := F) (L := L) m V k m V' k' (2 ^ p) hu ht W.tag
    simp only [payloadChannels] at h
    unfold PeerLayout.S PeerLayout.P Prices.transferCost
    exact h
  have go := (decode.par (Map.circuit (L := L) hu (Circuit.id F Z))).then_kernel kernel
  have hb : Payload.Script.cost m k m k' p w v a a ≤
      Payload.Script.cost m k m k' p w v (W.W * (2 ^ m * v)) (W.W * (2 ^ m * v)) := by
    unfold Payload.Script.cost; gcongr
  refine go.mono ?_
  rw [add_comm _ (4 * (Z).width)]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right hb _) _) _

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

/-! # Closing the two checks and the station dictionary on a common tape -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring Rounds.Contraction
open scoped Classical

variable {F : Type} [Field F] (S : Scheme F)

abbrev instruction (V t p w n : ℕ) :=
  ((Payload.Script S.m S.m p w n).pair (Payload.Script S.m S.m 0 w n)).pair (Dictionary.headers S V t)

def price (W : Prices F) (S : Scheme F) (V t V' k' p w n : ℕ) :=
  let k := height S t
  let a := (Fmt.payload S.m V k).width
  W.shipment a S.m V k S.m V k p w n + W.shipment a S.m V k S.m V' k' 0 w n +
    Dictionary.price S V t + 64 * ((instruction S V t p w n).width + (Fmt.payload S.m V' k').width + a)

variable (V t V' k' p w n : ℕ)
local notation "J" => instruction S V t p w n
local notation "E" => Fmt.payload S.m V' k'
local notation "Z" => Fmt.payload S.m V (height S t)

def value (x : (J).obj) (y : (E).obj) :=
  ∑ z : Tape S V t, checker (F := F) (x.1.1, z) z * checker (F := F) (x.1.2, z) y *
    Dictionary.weight S V t x.2 z

theorem evaluate (W : Prices F) {u : ℕ} {L : Set (Table F)}
    (hu : 3 ≤ u) (hm : 1 ≤ S.m)
    (ht : 2 ^ p * ((max (height S t) k' + 1) * (2 ^ S.m + 2 ^ S.m)) < 2 ^ W.w)
    (size : Dictionary.arity S t ≤ u) (label : Dictionary.label S t ∈ L) :
    Kernel F u L ((J).pair E) (.wire .unit)
      (fun z _ => value S V t V' k' p w n z.1 z.2) (price W S V t V' k' p w n) := by
  let k := height S t
  have hc : 2 ^ p * ((max k k + 1) * (2 ^ S.m + 2 ^ S.m)) < 2 ^ W.w := by
    refine lt_of_le_of_lt ?_ ht
    rw [max_self]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ (le_max_left ..)))
  have hd : 2 ^ 0 * ((max k k' + 1) * (2 ^ S.m + 2 ^ S.m)) < 2 ^ W.w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.two_pow_pos _)) ht
  have left := checker_net (V := V) (V' := V) (w := w) (n := n) (L := L) W hu hm hc
  have right := checker_net (V := V) (V' := V') (w := w) (n := n) (L := L) W hu hm hd
  have station := Dictionary.realize (V := V) hu size label
  have h := Kernel.contract hu left right station
  unfold price
  dsimp only
  rw [Format.width_pair, Format.width_pair]
  exact h

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

/-! # Computing the complete dictionary header vector from the original control rows -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Header

open Coloring Dictionary
open scoped Classical
variable {F : Type} [Field F] (S : Scheme F) (V t : ℕ)

def arity := (key S).width + (header S).width
private def mapLabel (A B : Format) (f : A.obj → B.obj) :=
  lookup F A B (fun x y => if f x = y then 1 else 0)

def label := mapLabel (F:=F) (key S) (header S) (select S)

abbrev names := Format.vec S.m (.vec (n S) (key S))
abbrev lines := Format.vec S.m (line S)
def rowCost := 4 * (S.format.width + 34 * (names S).width) +
  2 ^ S.m * (2 ^ (n S) * (1 + (key S).width + (header S).width))

variable {S V t} {u v c : ℕ} {L : Set (Table F)}

theorem rows_net (hu : 3 ≤ u) (ha : arity S ≤ u) (hl : label S ∈ L) :
    Map F u L S.format (lines S) (row S) (rowCost S) := by
  have a : Circuit F S.format (names S) (labels S) (S.format.width + 34 * (names S).width) := by
    apply Window.Tile.project_const
    rintro ⟨i, j, k|k⟩
    · exact .inl ⟨(i, .inr ((Match.rowIndex S.h S.k j).1, k)), fun _ => rfl⟩
    · exact .inr ⟨(Format.addr S.k).code (Match.rowIndex S.h S.k j).2 k, fun _ => rfl⟩
  have b : Map F u L (key S) (header S) (select S) (1 + (key S).width + (header S).width) :=
    Kernel.lookup ha hl
  exact (Map.circuit hu a).comp (Map.vec _ fun _ : B S.m => Map.vec _ fun _ : B (n S) => b)

private theorem unary {A : Format} {δ : ℕ} (hw : A.width ≤ δ) (f : Bool → A.obj) :
    Cheap F 0 δ .bit A f 2 := by
  have dep : Install.Depends (A.code ∘ f ∘ Format.bit.code.symm) 1 := by
    intro i
    refine ⟨Finset.univ, le_rfl, fun x y he => ?_⟩
    rw [funext (fun j => he j (Finset.mem_univ _))]
  refine ⟨_, dep.bnet F, ?_⟩
  change 1 + A.width + (1 + 34 * A.width) ≤ _
  ring_nf
  omega

def scale (S : Scheme F) (t : ℕ) := wordSize S t + (header S).width

private theorem host :
    Cheap F (n S) (scale S t) (line S) (.pair (.addr (wordSize S t)) (line S))
      (fun x => (length S t x, pack S x)) 50 := by
  let δ := scale S t
  have hn : n S + 1 ≤ δ := by unfold δ scale wordSize; omega
  have he : S.e + t + 1 ≤ δ := by unfold δ scale wordSize; omega
  have hh : (header S).width ≤ δ := Nat.le_add_left _ _
  have hw : (header S).width ≤ 2 ^ 0 * (100 + δ) ^ 1 := by simp only [pow_zero, one_mul, pow_one]; omega
  have get := (Cheap.id F hw).fst
  have fl := get.comp (unary (F:=F) (A:=.addr 1) (δ:=δ) (by rw [Format.width_addr]; omega) flag)
  have sz := get.comp (unary (F:=F) (A:=.addr (S.e + t + 1)) (by rw [Format.width_addr]; exact he) (amount S t))
  have len := (Cheap.map _ fun _ : B (n S) => sz).comp ((cheap_total F (n S) (S.e + t + 1)).widen he)
  have σ := (Cheap.map _ fun _ : B (n S) => fl).comp ((cheap_order F (n S) 1).widen hn)
  have hd : (line S).width ≤ 2 ^ (n S) * (100 + δ) ^ 1 := by
    rw [Format.width_vec, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have sorted := ((Cheap.id F hd).pair σ).comp (Cheap.lookup F (n S) δ (header S) (by omega) hh)
  exact (len.pair sorted).mono (by decide)

def localCost (S : Scheme F) (t : ℕ) :=
  4 * (2 ^ S.m * (2 ^ (n S) * (100 + scale S t) ^ 50) + 3 * (source S t).width)

theorem paired_net (hu : 3 ≤ u) (ha : arity S ≤ u) (hl : label S ∈ L) :
    Map F u L S.format (source S t) (paired S t) (rowCost S + localCost S t) := by
  let D := Format.vec S.m (.pair (.addr (wordSize S t)) (line S))
  have hw : D.width = (source S t).width := by simp [D, source, Redistribute.input, mul_add]
  have unzip : Circuit F D (source S t) (fun x => (fun i => (x i).1, fun i => (x i).2))
      (D.width + 2 * (source S t).width) := by
    apply Circuit.project (Sum.elim (fun p => (p.1, .inl p.2)) (fun p => (p.1, .inr p.2)))
    rintro x (i|i) <;> rfl
  obtain ⟨s, hs, hb⟩ := host (S:=S) (t:=t)
  have hc := (Circuit.map _ (fun _ : B S.m => hs)).comp unzip
  have hle : s ≤ 2 ^ (n S) * (100 + scale S t) ^ 50 := by omega
  have hm := Nat.mul_le_mul_left (2 ^ S.m) hle
  exact (rows_net hu ha hl).comp ((Map.circuit hu hc).mono (n:=localCost S t) (by unfold localCost; omega))

def cost (S : Scheme F) (V t v c : ℕ) := rowCost S + localCost S t +
    Redistribute.cost S.m (height S t) (wordSize S t) v c +
    4 * ((dest S V t).width + 2 * (headers S V t).width)

theorem realize (hu : 3 ≤ u) (ha : arity S ≤ u) (hl : label S ∈ L)
    (ht : Radix.Tag F S.m v c) (hv : (line S).width ≤ v) :
    Map F u L S.format (headers S V t) (eval S V t) (cost S V t v c) := by
  have a := paired_net (t:=t) hu ha hl
  have b := Redistribute.realize (L:=L) (w:=wordSize S t) (k:=height S t) (V:=V)
    hu ht (line S) hv (fun _ => pad S)
  have d : Circuit F (dest S V t) (headers S V t) (cut S V t)
      ((dest S V t).width + 2 * (headers S V t).width) :=
    Circuit.project (fun i => ⟨i.1.1, pick S V t i.1, i.2⟩) (fun _ _ => rfl)
  exact (a.comp b).comp (Map.circuit hu d)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Header
end

/-! # Header work is charged to hosts and the data charge is linear in bank capacity -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Header
open Coloring Dictionary

private theorem majorant (R x y H z d W : ℕ) (hR : 1000 ≤ R)
    (hx : x ≤ R) (hy : y ≤ R) (hh : H ≤ R) (hz : z ≤ R)
    (hd : d ≤ R) (hw : W + 1 ≤ R) :
    137 * x + 1 + 13 * y + 12 * z + 52 * H * y + 4 * d ^ 50 + 10000 * H * (W + 1) * (y + 1) ≤ R ^ 80 := by
  have hr : 0 < R := by omega
  have h₀ : 1 ≤ R ^ 50 := Nat.one_le_pow _ _ hr
  have h₁ : R ≤ R ^ 50 := Nat.le_pow (by decide)
  have h₂ : R ^ 2 ≤ R ^ 50 := Nat.pow_le_pow_right hr (by decide)
  have h₃ : R ^ 3 ≤ R ^ 50 := Nat.pow_le_pow_right hr (by decide)
  calc
    _ ≤ 137 * R + 1 + 13 * R + 12 * R + 52 * R * R + 4 * R ^ 50 + 10000 * R * R * (R + 1) := by gcongr
    _ = 1 + 162 * R + 10052 * R ^ 2 + 10000 * R ^ 3 + 4 * R ^ 50 := by ring
    _ ≤ 1000000 * R ^ 50 := by omega
    _ ≤ R ^ 2 * R ^ 50 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hR 2)
    _ = R ^ 52 := (pow_add R 2 50).symm
    _ ≤ R ^ 80 := Nat.pow_le_pow_right hr (by decide)

private theorem account (A M N H x y z d W P B V v c D E Y : ℕ)
    (hn : 0 < N) (hv : v ≤ N * y + P) (hc : c ≤ W * (M * v))
    (hD : D ≤ H * (M * (N * y))) (hE : E ≤ D) (hY : Y ≤ H * (2 * V)) :
    4 * (A + 34 * (M * (N * x))) + M * (N * (1 + x + y)) +
      4 * (M * (N * d ^ 50) + 3 * (M * z + M * (N * y))) +
      10000 * H * (c + M * (v + B)) + 4 * (D + 2 * E) + 40 * (E + Y) ≤
    4 * A + (M * (P + B) + M * N) * (137 * x + 1 + 13 * y + 12 * z + 52 * H * y + 4 * d ^ 50 + 10000 * H * (W + 1) * (y + 1)) + 80 * H * V := by
  have hm := Nat.le_mul_of_pos_right M hn
  have hg : c ≤ W * (M * (N * y + P + B)) := hc.trans (by gcongr; omega)
  have he := hE.trans hD
  calc
    _ ≤ 4 * (A + 34 * (M * (N * x))) + M * (N * (1 + x + y)) +
      4 * (M * (N * d ^ 50) + 3 * (M * N * z + M * (N * y))) +
      10000 * H * (W * (M * (N * y + P + B)) + M * (N * y + P + B)) +
      4 * (H * (M * (N * y)) + 2 * (H * (M * (N * y)))) + 40 * (H * (M * (N * y)) + H * (2 * V)) := by gcongr
    _ ≤ _ := by ring_nf; omega

variable {F : Type} {S : Scheme F} {V t v c P W : ℕ}

theorem cost_bound (hv : v ≤ (line S).width + P) (hc : c ≤ W * (2 ^ S.m * v)) :
    cost S V t v c + Dictionary.price S V t ≤
      4 * S.format.width + (2 ^ S.m * (P + (101 + S.m + wordSize S t) ^ 60) + 2 ^ (S.m + S.h + S.k))*
        (1000 + W + scale S t) ^ 80 + 80 * (height S t + 1) * V := by
  have hu := account S.format.width (2 ^ S.m) (2 ^ (n S)) (height S t + 1)
    (key S).width (header S).width (wordSize S t) (100 + scale S t) W P
    ((101 + S.m + wordSize S t) ^ 60) V v c (dest S V t).width (headers S V t).width
    (Fmt.payload S.m V (height S t)).width (Nat.two_pow_pos _) (by simpa only [line, Format.width_vec] using hv) hc
    (by simpa only [line, Format.width_vec] using width_dest S V t)
    (width_headers S V t) (Fmt.width_payload ..)
  have hb := majorant (1000 + W + scale S t) (key S).width (header S).width (height S t + 1)
    (wordSize S t) (100 + scale S t) W (by omega)
    (by simp only [scale, key, header, Format.width_pair]; omega)
    (by unfold scale; omega) (by unfold scale wordSize height n; omega)
    (by unfold scale; omega) (by omega) (by omega)
  have hn : 2 ^ (S.m + S.h + S.k) = 2 ^ S.m * 2 ^ (n S) := by rw [add_assoc, pow_add]
  rw [hn]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _) _)
  simpa only [cost, Dictionary.price, rowCost, localCost, names, source, Redistribute.input, Redistribute.cost,
    Redistribute.budget, line, Format.width_pair, Format.width_vec, Format.width_addr] using hu

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Header
end

/-! # Reading reciprocal contacts from a matrix of address comparisons -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring
open scoped Classical

variable {F : Type} (S : Scheme F)
abbrev LinkGrid := (Perm (S.m + (S.d + 1))).pair (Flags S)
def links (r : S.format.obj) : (LinkGrid S).obj := (perm S r, flags S r)

namespace Links
local notation "m" => S.m
local notation "d" => S.d
local notation "idx" => Match.rowIndex m (d + 1)

abbrev Rows := Neighborhood.Rows m (d + 1)
abbrev Mask := Neighborhood.Mask m (d + 1) (d + 1)
abbrev Query := Format.vec m (.vec (d + 1) (.vec d .bit))
abbrev Reply := Format.vec m (.vec (d + 1) (.addr (d + 1)))
abbrev Status := (Mask S).pair (Reply S)
abbrev Data := (Rows S).pair (Status S)

def query (x : (Mask S).obj) : (Query S).obj := fun v i j => x v i (hop (some j)) (hop none)
def reply (x : (Query S).obj) : (Reply S).obj := fun v i => reverseHop d (x v i)
def status (x : (Mask S).obj) : (Status S).obj := (x, reply S (query S x))
def data (x : (Rows S).obj) : (Data S).obj := (x, status S (Neighborhood.maskRows x x))
def self (x : (Data S).obj) (v : B m) (j : B (d + 1)) := x.2.1 v (hop none) j (hop none)

def finish (x : (Data S).obj) : (LinkGrid S).obj :=
  (fun i =>
    let j := idx i
    (idx).symm (x.1 j.1 j.2, if self S x j.1 j.2 then j.2 else x.2.2 j.1 j.2),
   fun i j => self S x i (hop (some j)))

theorem correct : finish S ∘ data S ∘ extended S = links S := by
  funext r
  have a (i : B m) (j : B (d + 1)) : self S (data S (extended S r)) i j = decide (extended S r i j = i) := by
    simp only [self, data, status, Neighborhood.maskRows, extended_self]
  have b (i : B m) (j : B (d + 1)) :
      (data S (extended S r)).2.2 i j = reverseHop d (fun k => decide ((r (extended S r i j)).1 k = i)) := by
    apply congrArg (reverseHop d)
    funext k
    simp only [query, Neighborhood.maskRows, extended_self, extended_peer]
  apply Prod.ext
  · funext i
    simp only [Function.comp_apply, finish, links, perm, a, b, decide_eq_true_eq]
    rfl
  · funext i j
    simp only [Function.comp_apply, finish, links, flags, a, extended_peer]

variable [Field F]

theorem extend_net : Circuit F S.format (Rows S) (extended S) (S.format.width + 34 * (Rows S).width) := by
  apply Window.Tile.project_const
  rintro ⟨v, i, k⟩
  by_cases h : (Match.rowIndex S.d 1 i).2 = 1
  · refine .inl ⟨(v, .inl ((Match.rowIndex S.d 1 i).1, k)), fun r => ?_⟩
    change (Format.addr m).code (extended S r v i) k = _
    rw [extended, if_pos h]
    rfl
  · refine .inr ⟨(Format.addr m).code v k, fun r => ?_⟩
    change (Format.addr m).code (extended S r v i) k = _
    rw [extended, if_neg h]

theorem query_net : Circuit F (Mask S) (Query S) (query S) ((Mask S).width + 2 * (Query S).width) :=
  Circuit.project (fun x => (x.1, x.2.1, hop (some x.2.2.1), hop none, x.2.2.2)) (fun _ _ => rfl)

theorem finish_net : Circuit F (Data S) (LinkGrid S) (finish S) ((Data S).width + 68 * (LinkGrid S).width) := by
  let A := Data S
  let C := LinkGrid S
  have he : Install.Depends (C.code ∘ finish S ∘ A.code.symm) 2 := by
    have pin (i : C.pins) (j : A.pins) (h : ∀ x, C.code (finish S x) i = A.code x j) :
        ∃ s : Finset A.pins, s.card ≤ 2 ∧ ∀ x y, (∀ l ∈ s, x l = y l) →
          (C.code ∘ finish S ∘ A.code.symm) x i = (C.code ∘ finish S ∘ A.code.symm) y i := by
      refine ⟨{j}, by simp, fun x y he => ?_⟩
      simp only [Function.comp_apply, h, Equiv.apply_symm_apply]
      exact he j (by simp)
    rintro (⟨i, t⟩|⟨j, k, ⟨⟩⟩)
    · let v := (idx i).1
      let w := (idx i).2
      obtain ⟨k, hk⟩ := Match.append_pin m (d + 1) t
      cases k with
      | inl k =>
        exact pin _ (.inl (v, w, k)) (fun x => hk _ _)
      | inr k =>
        let j : A.pins := .inr (.inl (v, hop none, w, hop none, ()))
        let l : A.pins := .inr (.inr (v, w, k))
        have eq (x : A.obj) : C.code (finish S x) (.inl (i, t)) =
            if A.code x j then (Format.addr (d + 1)).code w k else A.code x l := by
          change (Format.addr _).code ((idx).symm (x.1 v w, if self S x v w then w else x.2.2 v w)) t = _
          rw [hk]
          change (Format.addr (d + 1)).code (if self S x v w then w else x.2.2 v w) k =
            if self S x v w then _ else _
          split <;> rfl
        refine ⟨{j, l}, Finset.card_le_two, fun x y h => ?_⟩
        simp only [Function.comp_apply, eq, Equiv.apply_symm_apply, h j (by simp), h l (by simp)]
    · exact pin _ (.inr (.inl (j, hop none, hop (some k), hop none, ()))) (fun _ => rfl)
  exact he.bnet F

end Links
end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

/-!
# Cost of constructing the terminal contact permutation

A shared mask compares only addresses in the host's neighborhood.
Recover each reciprocal index from the unique successful comparison.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring Links
open scoped Classical

variable {F : Type} (S : Scheme F)

local notation "m" => S.m
local notation "d" => S.d
local notation "t" => (S.m + 2 ^ (S.d + 1))
local notation "W" => (2 ^ m * (100 + t) ^ 24)

def linkCost := S.format.width + 512 * W

private theorem product (x y z : ℕ) (hx : x ≤ 100 + t) (hy : y ≤ 100 + t) (hz : z ≤ 100 + t) :
    2 ^ m * (x * (y * z)) ≤ W := by
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (100 + t) * ((100 + t) * (100 + t)) := Nat.mul_le_mul hx (Nat.mul_le_mul hy hz)
    _ = (100 + t) ^ 3 := by rw [pow_succ' (100 + t) 2, pow_two]
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by decide)

private theorem bounds :
    (Query S).width ≤ W ∧ (Reply S).width ≤ W ∧ (LinkGrid S).width ≤ 2 * W ∧
      2 ^ m * (2 ^ (d + 1) * (100 * (2 ^ d) ^ 2)) ≤ 100 * W := by
  have hs : 2 ^ (d + 1) ≤ 100 + t := (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
  have hd : 2 ^ d ≤ 100 + t := (Nat.pow_le_pow_right (by decide) (Nat.le_succ d)).trans hs
  have h₁ : 1 ≤ 100 + t := (by decide : 1 ≤ 100).trans (Nat.le_add_right ..)
  have ha : m + (d + 1) ≤ 100 + t :=
    (Nat.add_le_add_left Nat.lt_two_pow_self.le m).trans (Nat.le_add_left ..)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Query, Format.width_vec, Format.width_vec, Format.width_vec, Format.width_bit]
    exact product S _ _ _ hs hd h₁
  · rw [Reply, Format.width_vec, Format.width_vec, Format.width_addr]
    simpa only [mul_one] using product S _ _ 1 hs ((Nat.le_add_left _ _).trans ha) h₁
  · rw [LinkGrid, Format.width_pair, Perm, Flags, Format.width_vec, Format.width_addr, Format.width_vec,
      Format.width_vec, Format.width_bit, pow_add, mul_assoc, two_mul]
    have hP := product S _ _ 1 hs ha h₁
    have hQ := product S _ _ 1 hd h₁ h₁
    simp only [mul_one] at hP hQ ⊢
    exact Nat.add_le_add hP hQ
  · rw [mul_left_comm (2 ^ (d + 1)) 100, mul_left_comm (2 ^ m) 100, pow_two]
    exact Nat.mul_le_mul_left 100 (product S _ _ _ hs hd hd)

private theorem assemble [Field F] {A B C : Format} {f : (A.pair A).obj → B.obj}
    {g : B.obj → C.obj} {k l w : ℕ}
    (first : Circuit F (A.pair A) B f k) (next : Circuit F B C g l)
    (hk : (A.pair A).width + B.width + k ≤ w) (hl : l ≤ 104 * w) :
    Circuit F A (A.pair (B.pair C)) (fun x => (x, f (x, x), g (f (x, x)))) (200 * w) := by
  have h := Circuit.id F A
  refine (h.pair (((h.pair h).comp first).comp ((Circuit.id F B).pair next))).mono ?_
  rw [Format.width_pair] at hk
  omega

private theorem mask_net [Field F] : ∃ a,
    Circuit F ((Rows S).pair (Rows S)) (Mask S) (fun x => Neighborhood.maskRows x.1 x.2) a ∧
    ((Rows S).pair (Rows S)).width + (Mask S).width + a ≤ W :=
  Neighborhood.cheap_maskRows F (Nat.le_add_right m (2 ^ (d + 1)))
    (Nat.le_add_left (2 ^ (d + 1)) m) (Nat.le_add_left (2 ^ (d + 1)) m)

private theorem twice [Field F] {A B : Format} {f : A.obj → B.obj} {c : ℕ}
    (h : Circuit F A B f c) (i j : ℕ) :
    Circuit F (.vec i (.vec j A)) (.vec i (.vec j B)) (fun x v y => f (x v y)) (2 ^ i * (2 ^ j * c)) :=
  Circuit.map _ fun _ => Circuit.map _ fun _ => h

private theorem r_net [Field F] : Circuit F (Query S) (Reply S) (Links.reply S) (2 ^ m * (2 ^ (d + 1) * (100 * (2 ^ d) ^ 2))) := by
  unfold Links.reply Query Reply
  exact twice (reverseNet F d) m (d + 1)

private theorem data_net [Field F] : Circuit F (Rows S) (Links.Data S) (Links.data S) (200 * W) := by
  obtain ⟨a, k, h⟩ := mask_net S
  have hl : (Mask S).width + 2 * (Query S).width + 2 ^ m * (2 ^ (d + 1) * (100 * (2 ^ d) ^ 2)) ≤ 104 * W := by
    obtain ⟨h₁, _, _, h₄⟩ := bounds S
    omega
  have h' := assemble k ((query_net S).comp (r_net S)) h hl
  simp only [Function.comp_apply] at h'
  unfold Links.data Links.status Links.Data Links.Status
  exact h'

theorem links_net [Field F] : Circuit F S.format (LinkGrid S) (links S) (linkCost S) := by
  rw [← correct]
  refine ((extend_net S).comp ((data_net S).comp (finish_net S))).mono ?_
  obtain ⟨_, _, h⟩ := mask_net S
  obtain ⟨_, h₂, h₃, _⟩ := bounds S
  rw [Format.width_pair] at h
  unfold linkCost
  rw [Links.Data, Format.width_pair, Links.Status, Format.width_pair]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

/-!
# Uniform cost scales of the terminal contraction

Host names, station labels and physical payloads have separate
coefficients. Each estimate is uniform over fields and schemes.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Rates
open BatchDescent.Phase Rounds.Contraction

structure Size where
  F : Type
  [field : Field F]
  S : Scheme F
  W : Prices F
  V : ℕ
  t : ℕ
  V' : ℕ
  k' : ℕ

attribute [instance] Size.field

namespace Size
variable (i : Size)

abbrev k := height i.S i.t
abbrev w := max i.k i.k' + 1
abbrev p := i.S.d + 1
abbrev n := i.S.spanRows
abbrev B := 1000 + i.W.W + i.k + i.k'
abbrev T := i.B + 2 ^ i.S.d + i.S.ℓ
abbrev M := i.T + i.S.m + i.W.w + i.W.w ^ i.W.power
abbrev hosts := 2 ^ i.S.m
abbrev spans := i.hosts * 2 ^ i.n
abbrev volume := i.V + i.V'
abbrev bound (K : ℕ) := i.hosts * i.M ^ K + i.spans * i.T ^ K + i.volume * i.B ^ K

theorem b_two : 2 ≤ i.B := by unfold B; omega
theorem bt : i.B ≤ i.T := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
theorem tm : i.T ≤ i.M := by unfold M; omega
theorem t_two : 2 ≤ i.T := i.b_two.trans i.bt
theorem m_two : 2 ≤ i.M := i.t_two.trans i.tm
end Size

abbrev Outer := Poly Size.B
abbrev Short := Poly Size.T
abbrev Long := Poly Size.M
def Work (f : Size → ℕ) := ∃ K, ∀ i, f i ≤ i.bound K

variable {f g : Size → ℕ}
theorem Outer.short (h : Outer f) : Short f := h.grow Size.bt
theorem Short.long (h : Short f) : Long f := h.grow Size.tm
theorem Outer.long (h : Outer f) : Long f := h.short.long

theorem num (a : ℕ) : Outer (fun _ => a) := OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Poly.const Size.b_two a
theorem k : Outer Size.k := Poly.of_le Size.b_two fun i => by unfold Size.B; omega
theorem k' : Outer Size.k' := Poly.of_le Size.b_two fun i => by unfold Size.B; omega
theorem w : Outer Size.w := Poly.of_le Size.b_two fun i => by unfold Size.B Size.w; omega
theorem rate : Outer (fun i => i.W.W) := Poly.of_le Size.b_two fun i => by unfold Size.B; omega
theorem n : Outer Size.n := k.mono fun i => by unfold Size.k Size.n height Scheme.spanRows; omega
theorem neighbors : Short (fun i => 2 ^ i.S.d) := Poly.of_le Size.t_two fun i => by unfold Size.T; omega
theorem d : Short (fun i => i.S.d) := neighbors.of_exp
theorem labels : Short (fun i => i.S.ℓ) := Poly.of_le Size.t_two fun _ => Nat.le_add_left ..
theorem p : Short Size.p := d.add (num 1).short
theorem links : Short (fun i => 2 ^ i.p) := by simpa only [Size.p, pow_succ] using neighbors.mul (num 2).short
theorem m : Long (fun i => i.S.m) := Poly.of_le Size.m_two fun i => by unfold Size.M; omega
theorem limit : Long (fun i => i.W.w) := Poly.of_le Size.m_two fun i => by unfold Size.M; omega
theorem threshold : Long (fun i => i.W.w ^ i.W.power) :=
  Poly.of_le Size.m_two fun i => by unfold Size.M; omega

namespace Work
theorem mono (hf : Work f) (h : ∀ i, g i ≤ f i) : Work g :=
  let ⟨s, hs⟩ := hf
  ⟨s, fun i => (h i).trans (hs i)⟩

theorem add (hf : Work f) (hg : Work g) : Work (fun i => f i + g i) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨max s t + 1, fun i => (Nat.add_le_add (hs i) (ht i)).trans ?_⟩
  unfold Size.bound
  rw [add_add_add_comm, add_add_add_comm (i.hosts * _ ^ s), ← mul_add, ← mul_add, ← mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Poly.pow_sum i.m_two ..))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.t_two ..)))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.b_two ..))

theorem mul (hf : Work f) (hg : Outer g) : Work (fun i => f i * g i) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg.bound
  refine ⟨s + t, fun i => (Nat.mul_le_mul (hs i) (ht i)).trans ?_⟩
  unfold Size.bound
  rw [add_mul, add_mul]
  simp only [mul_assoc, pow_add]
  gcongr
  · exact i.bt.trans i.tm
  · exact i.bt

theorem scale (hf : Work f) (hg : Outer g) : Work (fun i => g i * f i) :=
  (hf.mul hg).mono fun _ => (mul_comm ..).le

theorem hosts (hf : Long f) : Work (fun i => i.hosts * f i) :=
  let ⟨s, hs⟩ := hf.bound
  ⟨s, fun i => (Nat.mul_le_mul_left _ (hs i)).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))⟩

theorem spans (hf : Short f) : Work (fun i => i.spans * f i) :=
  let ⟨s, hs⟩ := hf.bound
  ⟨s, fun i => (Nat.mul_le_mul_left _ (hs i)).trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))⟩

theorem volume (hf : Outer f) : Work (fun i => i.volume * f i) :=
  let ⟨s, hs⟩ := hf.bound
  ⟨s, fun i => (Nat.mul_le_mul_left _ (hs i)).trans (Nat.le_add_left ..)⟩
end Work

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Rates
end

/-! # Uniform bound for constructing and evaluating the terminal dictionary -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Rates
open Coloring

namespace Size
variable (i : Size)
abbrev v := (Header.line i.S).width + i.W.w ^ i.W.power
abbrev c := i.W.W * (2 ^ i.S.m * i.v)
abbrev header := Header.cost i.S i.V i.t i.v i.c
abbrev dictionary := Dictionary.price i.S i.V i.t
abbrev inner := (Fmt.payload i.S.m i.V i.k).width
abbrev outer := (Fmt.payload i.S.m i.V' i.k').width

theorem stations : 2 ^ (i.S.m + i.S.h + i.S.k) ≤ i.spans := by
  rw [add_assoc, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))

end Size

theorem format : Work (fun i => i.S.format.width) := by
  refine ((Work.hosts (neighbors.long.mul m)).add (Work.spans labels)).mono fun i => ?_
  rw [Scheme.format, Fmt.width_rows, Format.width_addr, mul_add, ← mul_assoc (2 ^ i.S.m) (2 ^ i.S.h)]
  have he : 2 ^ i.S.h ≤ 2 ^ i.n := Nat.pow_le_pow_right (by decide) (by unfold Size.n Scheme.spanRows; omega)
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)) _

theorem inner : Work Size.inner := by
  refine (Work.volume ((k.add (num 1)).mul (num 2))).mono fun i => ?_
  refine (Fmt.width_payload ..).trans ?_
  rw [← mul_assoc, mul_comm _ i.V]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)

theorem outer : Work Size.outer := by
  refine (Work.volume ((k'.add (num 1)).mul (num 2))).mono fun i => ?_
  refine (Fmt.width_payload ..).trans ?_
  rw [← mul_assoc, mul_comm _ i.V']
  exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)

private theorem word : Outer (fun i => Header.wordSize i.S i.t) :=
  (k.add (num 1)).mono fun i => by unfold Header.wordSize Header.n Size.k height; omega

private theorem scale : Short (fun i => Header.scale i.S i.t) := by
  have hk : Outer (fun i => i.S.k) := n.mono fun i => by unfold Size.n Scheme.spanRows; omega
  refine (word.short.add ((num 1).short.add (labels.add hk.short))).mono fun i => ?_
  simp only [Header.scale, Dictionary.header, Format.width_pair, Format.width_addr]
  rw [Format.width_bit]

theorem both : Work (fun i => i.header + i.dictionary) := by
  have factor := ((((num 1000).short.add rate.short).add scale).pow 80)
  have total := threshold.add ((((num 101).long.add m).add word.long).pow 60)
  have names := Work.hosts (total.mul (Short.long factor))
  have rows := Work.spans factor
  have bits := Work.volume ((num 80).mul (k.add (num 1)))
  refine (((format.scale (num 4)).add (names.add rows)).add bits).mono fun i => ?_
  refine (Header.cost_bound (S:=i.S) (V:=i.V) (t:=i.t) (v:=i.v) (c:=i.c)
    (P:=i.W.w ^ i.W.power) (W:=i.W.W) le_rfl le_rfl).trans ?_
  rw [add_mul, mul_assoc (2 ^ i.S.m), mul_comm _ i.V]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ i.stations) _) _) (Nat.mul_le_mul_right _ (Nat.le_add_right ..))

theorem header : Work Size.header := both.mono fun _ => Nat.le_add_right ..
theorem dictionary : Work Size.dictionary := both.mono fun _ => Nat.le_add_left ..
theorem headers : Work (fun i => (Dictionary.headers i.S i.V i.t).width) :=
  dictionary.mono fun i => by unfold Size.dictionary Dictionary.price; omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Rates
end

/-! # Uniform terminal contraction cost -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Rates
open Coloring Rounds.Contraction

abbrev Size.instruction (i : Size) := Terminal.instruction i.S i.V i.t i.p i.w i.n
abbrev Size.price (i : Size) := Terminal.price i.W i.S i.V i.t i.V' i.k' i.p i.w i.n

private theorem script (a : Size → ℕ) (ha : Short a) (he : Short (fun i => 2 ^ a i)) :
    Work (fun i => (Payload.Script i.S.m i.S.m (a i) i.w i.n).width) := by
  have row := Work.hosts (Short.long (w.short.add (he.mul w.short)))
  have span := Work.spans (ha.add ((num 3).short.mul w.short))
  have peer := Work.hosts (he.long.mul (m.add ha.long))
  refine (((row.add span).scale (num 2)).add peer).mono fun i => ?_
  simp only [Payload.Script, PeerLayout.input, PeerLayout.lengths, Fragments.Entry, Intervals.span,
    Format.width_pair, Format.width_vec, Format.width_addr, Size.spans, Size.hosts, pow_add]
  rw [Format.width_addr]
  exact le_of_eq (by ring)

theorem instruction : Work (fun i => i.instruction.width) := by
  have h := script Size.p p links
  have e := script (fun _ => 0) (num 0).short (num 1).short
  refine ((h.add e).add headers).mono fun i => ?_
  rw [Size.instruction, Terminal.instruction, Format.width_pair, Format.width_pair]

private theorem shipping (X J a : Size → ℕ) (hx : ∀ i, X i ≤ i.volume)
    (hj : Outer J) (ha : Short a) (he : Short (fun i => 2 ^ a i)) :
    Work (fun i => i.W.shipment i.inner i.S.m i.V i.k i.S.m (X i) (J i) (a i) i.w i.n) := by
  obtain ⟨K, hK⟩ := Prices.shipment_le
  have b := (((num 1000).add rate).add k).add hj
  have s := (((Outer.short b).add ha).add w.short).add n.short
  have l := ((((Short.long s).add m).add m).add limit).add threshold
  have posts := (num 2).short.mul he
  have names := Work.hosts ((Short.long posts).mul (l.pow K))
  have rows := Work.spans (posts.mul (s.pow K))
  have bits := Work.volume ((num 2).mul (b.pow K))
  refine (((inner.scale (num 4)).add (names.add rows)).add bits).mono fun i => ?_
  refine (hK i.F i.W i.inner i.S.m i.V i.k i.S.m (X i) (J i) (a i) i.w i.n).trans ?_
  apply Nat.add_le_add
  · apply Nat.add_le_add_left
    unfold Size.spans Size.hosts
    exact le_of_eq (by ring)
  · have hv := Nat.add_le_add (show i.V ≤ i.volume from Nat.le_add_right ..) (hx i)
    rw [← Nat.mul_two] at hv
    exact (Nat.mul_le_mul_right _ hv).trans_eq (mul_assoc ..)

theorem price : Work Size.price := by
  have a := shipping Size.V Size.k Size.p (fun _ => Nat.le_add_right ..) k p links
  have b := shipping Size.V' Size.k' (fun _ => 0) (fun _ => Nat.le_add_left ..) k' (num 0).short (num 1).short
  exact (((a.add b).add dictionary).add (((instruction.add outer).add inner).scale (num 64)))

theorem total : ∃ K, ∀ i : Size, i.header + i.price ≤
    2 ^ i.S.m * (i.M ^ K + 2 ^ i.n * i.T ^ K) + (i.V + i.V') * i.B ^ K := by
  obtain ⟨K, hK⟩ := header.add price
  exact ⟨K, fun i => (hK i).trans_eq (by unfold Size.bound Size.spans Size.hosts Size.volume; ring)⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Rates
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.OuterRows -/

/-! # Emitting a script whose contacts are part of the input -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Emit
open Coloring SpanPlan
variable (m p w n : ℕ)
local notation "P" => Perm (m + p)
local notation "C" => Payload.Script m m p w n
local notation "E" => Ports m m (entries w p n) (entries w p n)

abbrev source := (P).pair E
def emit (z : (source m p w n).obj) : (C).obj := SpanPlan.emit z.1 z.2
def cost := (P).width + emitCost m m w p n + (((P).pair C).width + 2 * (C).width)

theorem circuit (F : Type) [Field F] : Circuit F (source m p w n) C (emit m p w n) (cost m p w n) := by
  let g : ((P).pair C).obj → (C).obj := fun z => ((z.2.1.1, z.1), z.2.2)
  have patch : Circuit F ((P).pair C) C g
      (((P).pair C).width + 2 * (C).width) := by
    let atBit : (C).pins → ((P).pair C).pins
      | .inl (.inl i) => .inr (.inl (.inl i))
      | .inl (.inr i) => .inl i
      | .inr i => .inr (.inr i)
    exact Circuit.project atBit (by rintro _ ((i|i)|i) <;> rfl)
  have write := emit_net (m:=m) (m':=m) (w:=w) (p:=p) (n:=n) id F
  have eq : g ∘ Prod.map id (SpanPlan.emit (m:=m) (m':=m) (w:=w) (p:=p) (n:=n) id) =
      emit m p w n := by
    funext x
    simp only [g, emit, SpanPlan.emit, SpanPlan.assemble, Function.comp_apply, Prod.map, id_eq]
  rw [← eq]
  exact ((Circuit.id F P).par write).comp patch

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Emit
end

/-! # Extracting exterior bits from padded station records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Outer
open Coloring SpanPlan

abbrev input (m z w n : ℕ) :=
  Format.pair (.vec m (entries w z n)) (.vec m (entries w 0 n))

private abbrev middle (m z w n : ℕ) :=
  Format.pair (.vec m (SpanPlan.Row w z n)) (.vec m (SpanPlan.Row w 0 n))

variable {m z w n : ℕ}

def outgoing (a : (entries w z n).obj) (b : (entries w 0 n).obj) : (Input w 0 n).obj :=
  fun i => ((b i).1, (b i).2.1, (b i).2.2, (offsets a i).2.2.2)

def script (x : (input m z w n).obj) : (Payload.Script m m 0 w n).obj :=
  SpanPlan.assemble (SpanPlan.total ∘ x.1) (SpanPlan.total ∘ x.2) (fun i => outgoing (x.1 i) (x.2 i)) (offsets ∘ x.2) id

private def gather (x : (middle m z w n).obj) : (Payload.Script m m 0 w n).obj :=
  organize id (fun i => ((x.1 i).1, (x.2 i).2.1, fun j =>
    let u := (x.2 i).2.2 j
    (u.1, u.2.1, u.2.2.1, ((x.1 i).2.2 j).2.2.2)), x.2)

private def price (w p n : ℕ) := 2 ^ (n + p) * (100 + (2 * n + p + w)) ^ 140

def cost (m z w n : ℕ) :=
  2 ^ m * price w z n + 2 ^ m * price w 0 n +
    ((middle m z w n).width + 34 * (Payload.Script m m 0 w n).width)

private theorem gather_eq : gather ∘ Prod.map (fun (x : (Format.vec m (entries w z n)).obj) i => compile (x i))
    (fun (x : (Format.vec m (entries w 0 n)).obj) i => compile (x i)) = script := by
  rfl

private theorem final (F : Type) [Field F] : Circuit F (middle m z w n) (Payload.Script m m 0 w n) gather
    ((middle m z w n).width + 34 * (Payload.Script m m 0 w n).width) := by
  apply Window.Tile.project_const
  rintro ((((⟨i, j⟩|⟨i, j⟩)|(⟨i, j⟩|⟨i, j⟩))|⟨i, j⟩)|⟨i, k, j|j|j|j⟩|⟨i, j⟩)
  · exact .inl ⟨.inl (i, .inl j), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inl j)), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inl j), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inl j)), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr _).code i j, fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inr (k, .inl j))), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inr (k, .inr (.inl j)))), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inr (k, .inr (.inr (.inl j))))), fun _ => rfl⟩
  · exact .inl ⟨.inl (i, .inr (.inr (k, .inr (.inr (.inr j))))), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inr j)), fun _ => rfl⟩

theorem circuit (F : Type) [Field F] (m z w n : ℕ) :
    Circuit F (input m z w n) (Payload.Script m m 0 w n) script (cost m z w n) := by
  have stage (p : ℕ) : Circuit F (entries w p n) (SpanPlan.Row w p n) compile (price w p n) := by
    obtain ⟨k, hk, he⟩ := cheap_entries F w p n
    exact hk.mono (by unfold price; omega)
  have out := ((Circuit.map _ (fun _ : B m => stage z)).par (Circuit.map _ (fun _ : B m => stage 0))).comp (final F)
  rw [gather_eq] at out
  exact out

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Outer
end

/-! # Compiling both terminal payload scripts on the three cost scales -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Rates
open Coloring

private def effort (i : Size) (a : ℕ) := 2 ^ i.S.m * (2 ^ (i.n + a) * (100 + (2 * i.n + a + i.w)) ^ 140)

private theorem compile (a : Size → ℕ) (ha : Short a) (he : Short (fun i => 2 ^ a i)) :
    Work (fun i => effort i (a i)) := by
  have step := (num 100).short.add ((((num 2).short.mul n.short).add ha).add w.short)
  refine (Work.spans (he.mul (step.pow 140))).mono fun i => ?_
  simp only [effort, Size.spans, Size.hosts, pow_add, mul_assoc, le_refl]

private theorem rows {a : Size → ℕ} (h : Work (fun i => effort i (a i))) :
    Work (fun i => (Format.vec i.S.m (SpanPlan.Row i.w (a i) i.n)).width) := by
  refine h.mono fun i => ?_
  obtain ⟨s, _, hs⟩ := SpanPlan.cheap_entries i.F i.w (a i) i.n
  rw [Format.width_vec]
  exact Nat.mul_le_mul_left _ (le_trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..)) hs)

private theorem internal : Work (fun i => (Payload.Script i.S.m i.S.m i.p i.w i.n).width) := by
  refine instruction.mono fun i => ?_
  unfold Size.instruction Terminal.instruction
  simp only [Format.width_pair]
  omega

private theorem external : Work (fun i => (Payload.Script i.S.m i.S.m 0 i.w i.n).width) := by
  refine instruction.mono fun i => ?_
  unfold Size.instruction Terminal.instruction
  simp only [Format.width_pair]
  omega

theorem names : Work (fun i => (Perm (i.S.m + i.p)).width) := by
  refine internal.mono fun i => ?_
  unfold Payload.Script PeerLayout.input Perm
  simp only [Format.width_pair]
  omega

theorem emit : Work (fun i => Emit.cost i.S.m i.p i.w i.n) := by
  have h := compile Size.p p links
  have r := rows h
  have write := (h.add h).add ((r.add r).add (internal.scale (num 34)))
  have patch := (names.add internal).add (internal.scale (num 2))
  refine ((names.add write).add patch).mono fun i => ?_
  simp only [Emit.cost, SpanPlan.emitCost, SpanPlan.Ports, effort, Format.width_pair, add_mul, le_refl]

theorem project : Work (fun i => Terminal.Outer.cost i.S.m i.p i.w i.n) := by
  have a := compile Size.p p links
  have b := compile (fun _ => 0) (num 0).short (num 1).short
  refine ((a.add b).add (((rows a).add (rows b)).add (external.scale (num 34)))).mono fun i => ?_
  change effort i i.p + effort i 0 +
    ((Format.pair (.vec i.S.m (SpanPlan.Row i.w i.p i.n)) (.vec i.S.m (SpanPlan.Row i.w 0 i.n))).width +
      34 * (Payload.Script i.S.m i.S.m 0 i.w i.n).width) ≤ _
  rw [Format.width_pair]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Rates
end

/-! # Exterior channel extents in span order -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Outer
open Finset Coloring
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {V k w : ℕ}
  {u : SpanPlan.Rows S.m w 0 S.spanRows}

structure Aligned (S : Scheme F) (r : S.format.obj) (u : SpanPlan.Rows S.m w 0 S.spanRows) : Prop where
  size : ∀ i j, SpanPlan.len (u i) j = S.extent r i j
  order : ∀ i j, SpanPlan.pos (u i) j = j

theorem zero (i : B 0) : i = 0 := Fin.eq_zero i

namespace Aligned
variable (ha : Aligned S r u) (h : S.Fits r V k) (hk : k < w)
include ha

theorem unique (v : B S.m) : SpanPlan.Unique (u v) := by
  intro i j _ _ _ he
  simpa only [ha.order] using he

include h hk

theorem small (v : B S.m) : (∑ j, SpanPlan.len (u v) j) < 2 ^ w := by
  simp_rw [ha.size, ← S.load_eq]
  exact (h.2 v).trans_lt (Nat.pow_lt_pow_right (by decide) hk)

theorem fits (v : B S.m) : SpanPlan.Fits (u v) :=
  fun _ => (sum_le_sum_of_subset (subset_univ _)).trans_lt (ha.small h hk v)

theorem length (v : B S.m) : (((SpanPlan.pack (u v)).1 0).val) = S.load r v := by
  rw [SpanPlan.lengths _ (ha.fits h hk _) 0, S.load_eq]
  change (∑ j with SpanPlan.port (u v) j = 0, SpanPlan.len (u v) j) = _
  simp [zero, ha.size]

theorem start (v : B S.m) (j : B S.spanRows) : SpanPlan.start (u v) j = S.start r v j := by
  rw [SpanPlan.start, SpanPlan.starts _ (ha.fits h hk _), Scheme.start]
  change (∑ i with SpanPlan.port (u v) i = SpanPlan.port (u v) j ∧
    SpanPlan.pos (u v) i < SpanPlan.pos (u v) j, SpanPlan.len (u v) i) = _
  simp only [zero, true_and, ha.order, ha.size]

theorem at_bit (i : S.exposed r) :
    let v := S.owner r i
    let j := S.spanIndex i.val.1
    Payload.Script.At (SpanPlan.pack (u v)).2 0 (S.index r h i).2.val
      (SpanPlan.offset (u v) j + i.val.2.val) := by
  intro v j
  apply SpanPlan.Hit.at_bit
  refine ⟨j, i.val.2.val, zero _, ?_, ?_, rfl⟩
  · rw [ha.size]
    simp [j, v, Scheme.extent, Scheme.owner, i.property]
  · rw [ha.start h hk, S.index_val]

end Aligned
end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Outer
end


