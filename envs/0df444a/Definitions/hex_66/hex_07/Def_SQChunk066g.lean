-- Prove2me | Definitions.hex_66.hex_07.Def_SQChunk066g
-- name    : SQChunk066g
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:58:08.121129+00:00
-- url     : https://prove2.me/theorems/6607915a-e126-5a21-9a2d-20f23f83f430
-- title:
--   SQChunk066g
-- statement:
--   SQChunk066g is a chunk in the squareexp development, the routed 066 successor importing only the published Def_SQChunk065g4u (visits-bearing Stage) and Def_SQChunk065g5u modules. It develops depth/localDepth bounds, room/velocity, reachability, and stability for the Sphere Surface Stage.

import Definitions.hex_38.hex_51.Def_SQChunk065g4u
import Definitions.hex_e0.hex_52.Def_SQChunk065g5u

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Sphere.Control.Depth -/

/-!
# Bounding the depth of local table descriptions

A merger consumes a station. A crossing charges the receiving cell
one visit, and advances the moving clock. The collector has priority
over all moving clocks and keeps its local budget across arrivals.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage

open Finset Function
open scoped Classical
variable {F T V E X : Type} {r t P g H U M N K : ℕ} {s s' : Stage F r t T V E X}

def localDepth (s : Stage F r t T V E X) (M : ℕ) (v : V) :=
  1 + (M + s.visits v - (s.scene.cell v).stations.length)

def priority (U : ℕ) (a : Role) := if a = .collector then U + 1 else min U a.clock

def labelDepth (s : Stage F r t T V E X) (U M K : ℕ) (v : V) (a : Role) :=
  priority U a * (M + K + 2) + s.localDepth M v

def depthLimit (U M K : ℕ) := (U + 2) * (M + K + 2)

theorem depth_pos (v : V) (a : Role) : 1 ≤ s.labelDepth U M K v a := by
  unfold labelDepth localDepth
  omega

theorem depth_le (v : V) (a : Role) (h : s.visits v ≤ K) :
    s.labelDepth U M K v a ≤ depthLimit U M K := by
  have hc : priority U a ≤ U + 1 := by unfold priority; split_ifs <;> omega
  have := Nat.mul_le_mul_right (M + K + 2) hc
  unfold labelDepth localDepth depthLimit
  rw [show (U + 2) * (M + K + 2) = (U + 1) * (M + K + 2) + (M + K + 2) by ring]
  omega

theorem Room.length (h : s.Room M N) (v : V) : (s.scene.cell v).stations.length ≤ M := by
  have h₁ := (h v).1
  simp only [Cell.positions, List.length_append, List.length_map] at h₁
  omega

theorem Room.energies (h : s.Room M N) (v : V) (u : s.St) (hu : u ∈ (s.scene.cell v).stations) :
    u.a ≤ N ∧ u.b ≤ N := by
  have h₁ := (h v).2
  have e (f : s.St → ℕ) : f u ≤ ((s.scene.cell v).stations.map f).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hu)
  have := e Station.a
  have := e Station.b
  unfold Cell.bigA sumA sumB at h₁
  omega

variable [Field F]

theorem Step.depth_mono (h : Step P g H U s s') (v : V) (a : Role) :
    s.labelDepth U M K v a ≤ s'.labelDepth U M K v a := by
  have hh := h.stations_le v
  unfold labelDepth localDepth visits
  rw [h.edges_eq]
  omega

omit [Field F] in
theorem depth_freeze (v : V) (a : Role) :
    s.labelDepth U M K v a ≤ s.labelDepth U M K v .collector := by
  unfold labelDepth priority
  simp only [↓reduceIte]
  gcongr
  split_ifs <;> omega

omit [Field F] in
theorem depth_join (v : V) (a b : Tag V T) (ha : a.role.clock = 0)
    (h : s.localDepth M v < s'.localDepth M v) :
    max (s.labelDepth U M K v a.role) (s.labelDepth U M K v b.role) + 1 ≤
      s'.labelDepth U M K v (a.join b).role := by
  by_cases he : a.role = .collector
  · have e := depth_freeze (s := s) (U := U) (M := M) (K := K) v b.role
    simp only [Tag.join, he, ↓reduceIte, labelDepth] at *
    omega
  · simp only [Tag.join, if_neg he, labelDepth]
    rw [show priority U a.role = 0 by simp [priority, he, ha]]
    omega

omit [Field F] in
theorem depth_hop (v w : V) {n : ℕ} (hn : n < U) (hv : s.visits v ≤ K) :
    s.labelDepth U M K v (.active n) + 1 ≤ s'.labelDepth U M K w (.active (n + 1)) := by
  simp only [labelDepth, priority, reduceCtorEq, ↓reduceIte, Role.clock,
    min_eq_right hn.le, min_eq_right (show n + 1 ≤ U by omega), add_mul, one_mul, localDepth]
  omega

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
end

/-!
# Local station labels

A label depends only on two local exterior strings, a list of selector
values and residual states, and the two sphere indices. Global station
and wire names occur in the layout and never in this interface.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage

open scoped Classical

abbrev Symbol (t : ℕ) := ℕ ⊕ Wedge t

abbrev Label (F : Type) (r t : ℕ) :=
  List Bool → List Bool → List (Symbol t) → Wedge r → Wedge t → F

variable {F T V X : Type} {r t : ℕ} (key : V → X → ℕ)

def lookup : (ns : List ℕ) → V ⊕ ℕ → Stack X t ns → Symbol t
  | [], .inl v, x => .inl (key v x)
  | [], .inr _, _ => .inl 0
  | _ :: ns, j, x =>
      if j = .inr ns.length then .inr x.2.val else lookup ns j x.1

theorem lookup_previous {ns : List ℕ} {m : ℕ} (j : V ⊕ ℕ) (h : available ns.length j)
    (x : Stack X t (m :: ns)) : lookup key (m :: ns) j x = lookup key ns j x.1 := by
  have hj : j ≠ .inr ns.length := by rintro rfl; exact Nat.lt_irrefl _ h
  simp only [lookup, if_neg hj]

theorem lookup_fresh {ns : List ℕ} {m : ℕ} (x : Stack X t (m :: ns)) :
    lookup key (m :: ns) (.inr ns.length) x = .inr x.2.val := by simp [lookup]

def Describes (ext : Option T → X → List Bool × List Bool) (ns : List ℕ)
    (S : Station F r t (Tag V T) (Stack X t ns)) (L : Label F r t) (reads : List (V ⊕ ℕ)) : Prop :=
  reads.toFinset = S.label.reads ∧ ∀ x a b,
    S.table x a b = L (ext S.label.name (base ns x)).1 (ext S.label.name (base ns x)).2
      (reads.map fun j => lookup key ns j x) a.val b.val

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
end

/-!
# A finite menu of station tables

One operation fuses two labels, leaves a residue, or moves an
insertion. Its description includes input energies and the number
of ordinary keys to read for the first operand. No field elements
or absolute cell, edge, or wire names are needed by the operation.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage

open Finset
open scoped Classical
variable {F : Type} [Field F] {r t N k : ℕ}

abbrev Energies (N : ℕ) := Fin (N + 1) × Fin (N + 1)

def leaveLabel : Label F r t :=
  fun _ _ rs _ b => if rs = [.inr b] then 1 else 0

def moveLabel (u : Label F r t) (a : ℕ) : Label F r t :=
  fun x y rs c _ => match rs with
  | .inr b :: l => ∑ v : Level r a, u x y l v.val b * Motion.lowering F r (Finsupp.single v.val 1) c
  | _ => 0

def mergeLabel (u v : Label F r t) (a b : Energies N) (n : ℕ) : Label F r t :=
  fun x y rs c d =>
    ∑ i : (Level r a.1 × Level t a.2) × (Level r b.1 × Level t b.2),
      u x y (rs.take n) i.1.1.val i.1.2.val * v [] [] (rs.drop n) i.2.1.val i.2.2.val *
      fusion F i.1.1.val.val i.2.1.val.val c.val * fusion F i.1.2.val.val i.2.2.val.val d.val

private abbrev Op (A : Finset (Label F r t)) (N k : ℕ) :=
  ↥A ⊕ Unit ⊕ (↥A × Fin (N + 1)) ⊕ (↥A × ↥A × Energies N × Energies N × Fin (2 ^ k + 1))

private def interpret {A : Finset (Label F r t)} : Op A N k → Label F r t
  | .inl a => a.val
  | .inr (.inl _) => leaveLabel
  | .inr (.inr (.inl (L, n))) => moveLabel L.val n.val
  | .inr (.inr (.inr (L, W, a, b, j))) => mergeLabel L.val W.val a b j.val

def menu (A : Finset (Label F r t)) (N : ℕ) : ℕ → Finset (Label F r t)
  | 0 => A
  | k + 1 => (univ : Finset (Op (menu A N k) N k)).image interpret

variable {A : Finset (Label F r t)} {L W : Label F r t}

theorem menu_mono : Monotone (menu A N) := by
  refine monotone_nat_of_le_succ fun k a ha => ?_
  exact mem_image_of_mem interpret (mem_univ (.inl ⟨a, ha⟩ : Op (menu A N k) N k))

theorem menu_leave : leaveLabel ∈ menu A N (k + 1) :=
  mem_image_of_mem interpret (mem_univ (.inr (.inl ()) : Op (menu A N k) N k))

theorem menu_move (h : L ∈ menu A N k) {a : ℕ} (ha : a ≤ N) : moveLabel L a ∈ menu A N (k + 1) :=
  mem_image_of_mem interpret
    (mem_univ (.inr (.inr (.inl (⟨L, h⟩, ⟨a, by omega⟩))) : Op (menu A N k) N k))

theorem menu_merge (h : L ∈ menu A N k) (g : W ∈ menu A N k) (a b : Energies N)
    {n : ℕ} (hn : n ≤ 2 ^ k) : mergeLabel L W a b n ∈ menu A N (k + 1) :=
  mem_image_of_mem interpret
    (mem_univ (.inr (.inr (.inr (⟨L, h⟩, ⟨W, g⟩, a, b, ⟨n, by omega⟩))) : Op (menu A N k) N k))

def menuPower : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * menuPower k + k + 7

theorem card_menu (A : Finset (Label F r t)) (N k : ℕ) :
    (menu A N k).card ≤ (A.card + N + 2) ^ (menuPower k) := by
  let a := A.card + N + 2
  have ha : 2 ≤ a := by unfold a; omega
  have hn : N + 1 ≤ a := by unfold a; omega
  have hap : 0 < a := by omega
  change _ ≤ a ^ _
  induction k with
  | zero => simp [menu, menuPower, a]; omega
  | succ k ih =>
    let b := a ^ menuPower k
    let u := b * b * a ^ 4 * a ^ (k + 1)
    have hb : 1 ≤ b := pow_pos hap _
    have hj : 2 ^ k + 1 ≤ a ^ (k + 1) := by
      have h := Nat.pow_le_pow_left ha k
      have := pow_pos hap k
      rw [pow_succ]
      have := Nat.mul_le_mul_left (a ^ k) ha
      omega
    have hba : b * a ≤ u := by
      have hh : b * a ≤ (b * b) * a ^ 4 := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hb)
        (by simpa using Nat.pow_le_pow_right hap (show 1 ≤ 4 by decide))
      exact hh.trans (Nat.le_mul_of_pos_right _ (pow_pos hap _))
    have hb' : b ≤ b * a := Nat.le_mul_of_pos_right _ hap
    have h2 : 4 ≤ a ^ 2 := Nat.pow_le_pow_left ha 2
    calc
      _ ≤ Fintype.card (Op (menu A N k) N k) := card_image_le
      _ ≤ b + (1 + (b * a + u)) := by
        simp only [Op, Energies, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_unit, Fintype.card_coe]
        rw [show u = b * (b * ((a * a) * ((a * a) * a ^ (k + 1)))) by unfold u; ring]
        gcongr
      _ ≤ u * 4 := by omega
      _ ≤ u * a ^ 2 := Nat.mul_le_mul_left _ h2
      _ = _ := by unfold u b; rw [menuPower]; ring

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
end

/-! # Descriptions of the elementary station operations -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage

open Finset
open scoped Classical
variable {F T V X : Type} {r t N k : ℕ}

def Tabulated (key : V → X → ℕ) (ext : Option T → X → List Bool × List Bool) (ns : List ℕ)
    (u : Station F r t (Tag V T) (Stack X t ns)) (A : Finset (Label F r t)) (n : ℕ) : Prop :=
  ∃ L ∈ A, ∃ q : List (V ⊕ ℕ), q.length ≤ n ∧ Describes key ext ns u L q

variable [Field F] {key : V → X → ℕ} {ext : Option T → X → List Bool × List Bool}
  {A : Finset (Label F r t)} {ns : List ℕ}
  {u v : Station F r t (Tag V T) (Stack X t ns)}

structure Recorded (key : V → X → ℕ) (ext : Option T → X → List Bool × List Bool)
    (A : Finset (Label F r t)) (N : ℕ) (ns : List ℕ)
    (u : Station F r t (Tag V T) (Stack X t ns)) (k : ℕ) : Prop where
  named : u.label.role ≠ .collector → u.label.name = none
  known : ∀ j ∈ u.label.reads, available ns.length j
  table : Tabulated key ext ns u (menu A N k) (2 ^ k)

namespace Recorded

theorem mono (h : Recorded key ext A N ns u k) {l : ℕ} (hle : k ≤ l) :
    Recorded key ext A N ns u l := by
  obtain ⟨a, ha, r, hr, he⟩ := h.table
  exact ⟨h.named, h.known, a, menu_mono hle ha, r, hr.trans (Nat.pow_le_pow_right (by decide) hle), he⟩

theorem freeze (h : Recorded key ext A N ns u k) :
    Recorded key ext A N ns {u with label := {u.label with role := .collector}} k :=
  ⟨fun he => (he rfl).elim, h.known, h.table⟩

private theorem extend {j : V ⊕ ℕ} (h : available ns.length j) (n : ℕ) : available (n::ns).length j := by
  cases j <;> simp only [available, List.length_cons] at *; omega

private theorem read_old (h : Recorded key ext A N ns u k) {q : List (V ⊕ ℕ)}
    (hq : q.toFinset = u.label.reads) (n : ℕ) (x : Stack X t (n :: ns)) :
    q.map (fun j => lookup key (n :: ns) j x) = q.map (fun j => lookup key ns j x.1) := by
  refine List.map_congr_left fun j hj => lookup_previous key j (h.known j ?_) x
  simpa [← hq] using hj

theorem pull (h : Recorded key ext A N ns u k) (n : ℕ) :
    Recorded key ext A N (n::ns) (u.pull Prod.fst id) k := by
  obtain ⟨a, ha, q, hq, hr, he⟩ := h.table
  refine ⟨h.named, fun j hj => extend (h.known j hj) n, a, ha, q, hq, hr, fun x i j => ?_⟩
  rw [read_old h hr]
  exact he _ _ _

theorem leave (z : F) (u : Station F r t (Tag V T) (Stack X t ns)) :
    Recorded key ext A N (u.b::ns) (residue u (Tag.leave ns.length) z) 1 := by
  refine ⟨fun _ => rfl, ?_, leaveLabel, menu_leave (k := 0), [.inr ns.length], by simp, by simp [residue, Tag.leave], ?_⟩
  · simp [residue, Tag.leave, available]
  · intro x i j
    simp only [residue, leaveLabel, List.map_cons, List.map_nil, lookup_fresh, List.cons.injEq,
      Sum.inr.injEq, and_true]
    simp only [show x.2.val = j.val ↔ x.2 = j from Subtype.ext_iff.symm]
    congr!

theorem take (h : Recorded key ext A N ns u k) (ha : u.a ≤ N) (hn : u.label.role ≠ .collector)
    (z : F) (m : ℕ) :
    Recorded key ext A N (u.b::ns) (transfer u (u.label.take ns.length) z (Motion.lowering F r) m) (k + 1) := by
  obtain ⟨a, ha', q, hq, hr, he⟩ := h.table
  have pos := pow_pos (by decide : 0 < 2) k
  refine ⟨fun _ => h.named hn, ?_, moveLabel a u.a, menu_move ha' ha, .inr ns.length :: q,
    by rw [List.length_cons, pow_succ]; omega, by simp [transfer, Tag.take, hr], ?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact Nat.lt_succ_self _
    · exact extend (h.known j hj) _
  · intro x i j
    simp only [transfer, Tag.take, base, List.map_cons, lookup_fresh, moveLabel, read_old h hr, he]

theorem join (h : Recorded key ext A N ns u k) (hv : Recorded key ext A N ns v k)
    (hu : u.a ≤ N ∧ u.b ≤ N) (hb : v.a ≤ N ∧ v.b ≤ N)
    (hn : v.label.role ≠ .collector) (hext : ∀ x, ext none x = ([], [])) (j : ℤ × ℤ) :
    Recorded key ext A N ns (mergeAt u v (u.label.join v.label) j) (k + 1) := by
  obtain ⟨a, ha, q, hq, hr, he⟩ := h.table
  obtain ⟨b, hb', s, hs, hp, hf⟩ := hv.table
  let e : Energies N := (⟨u.a, by omega⟩, ⟨u.b, by omega⟩)
  let f : Energies N := (⟨v.a, by omega⟩, ⟨v.b, by omega⟩)
  have name : (u.label.join v.label).name = u.label.name := by
    unfold Tag.join
    split_ifs with hc
    · rfl
    · exact (hv.named hn).trans (h.named hc).symm
  have reads : (u.label.join v.label).reads = u.label.reads ∪ v.label.reads := by
    unfold Tag.join; split_ifs <;> rfl
  refine ⟨?_, ?_, mergeLabel a b e f q.length, menu_merge ha hb' e f hq, q++s,
    by rw [List.length_append, pow_succ]; omega, ?_, ?_⟩
  · change (u.label.join v.label).role ≠ .collector → _
    by_cases hc : u.label.role = .collector
    · simp [Tag.join, hc]
    · exact fun _ => name.trans (h.named hc)
  · intro i hi
    change i ∈ (u.label.join v.label).reads at hi
    rw [reads, mem_union] at hi
    exact hi.elim (h.known i) (hv.known i)
  · simp [mergeAt, Surface.merge, reads, hr, hp]
  · intro x i j
    simp only [mergeAt, Surface.merge, jointWeight, name, he, hf, hv.named hn, hext, mergeLabel,
      List.map_append, List.take_append, List.drop_append, List.length_map, Nat.sub_self,
      List.take_zero, List.drop_zero, List.append_nil, e, f]
    simp only [← List.map_take, ← List.map_drop, List.take_length, List.drop_length, List.map_nil, List.nil_append]

end Recorded
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
end

/-!
# An intrinsic record of a region

Station and seam identifiers are local. Ordinary keys and named
exterior interfaces may be renamed. No part of a station table
outside its label occurs in this record.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset
open scoped Classical
variable {F T V E X J L K N : Type} {r t : ℕ}

structure Entry (F : Type) (r t : ℕ) (K N : Type) where
  pos : F
  a : ℕ
  b : ℕ
  role : Role
  name : Option N
  reads : List K
  label : Stage.Label F r t

structure Record (F : Type) (r t : ℕ) (J L K N : Type) where
  rows : J → List (Entry F r t K N)
  ports : J → List (L × F)
  level : L → ℕ
  footprint : J → Finset K

structure Reference (J L N V E T X : Type) where
  vertex : J ↪ V
  edge : L ↪ E
  name : T → N
  key : V → X → ℕ
  ext : Option T → X → List Bool × List Bool
  empty : ∀ x, ext none x = ([], [])

structure Represents (R : Reference J L N V E T X) (β : V ⊕ ℕ → K)
    (ns : List ℕ) (u : Station F r t (Tag V T) (Stack X t ns)) (a : Entry F r t K N) : Prop where
  pos : u.pos = a.pos
  left : u.a = a.a
  right : u.b = a.b
  role : u.label.role = a.role
  name : u.label.name.map R.name = a.name
  named : u.label.role ≠ .collector → u.label.name = none
  known : ∀ j ∈ u.label.reads, available ns.length j
  label : ∃ q : List (V ⊕ ℕ), q.map β = a.reads ∧ Stage.Describes R.key R.ext ns u a.label q

structure Matches (R : Reference J L N V E T X) (β : V ⊕ ℕ → K)
    (s : Stage F r t T V E X) (a : Record F r t J L K N) : Prop where
  rows : ∀ i, List.Forall₂ (Represents R β s.hidden) (s.scene.cell (R.vertex i)).stations (a.rows i)
  ports : ∀ i, (s.scene.cell (R.vertex i)).ports = (a.ports i).map (Prod.map R.edge id)
  level : ∀ j, s.scene.level (R.edge j) = a.level j
  footprint : ∀ i, (s.footprint (R.vertex i)).image β = a.footprint i
  known : ∀ i j, j ∈ s.footprint (R.vertex i) → available s.hidden.length j

/-- Unrelated cells keep their tables and ignore newly allocated wires.
The fresh keys and their levels are listed in order of creation. -/
structure Outside (B : Set V) (A : Set E) (key : V → X → ℕ)
    (s q : Stage F r t T V E X) (β β' : V ⊕ ℕ → K) (fresh : List (K × ℕ)) : Prop where
  history : q.hidden = (fresh.map Prod.snd).reverse ++ s.hidden
  old : ∀ j, available s.hidden.length j → β' j = β j
  new : ∀ i : Fin fresh.length, β' (.inr (s.hidden.length + i.val)) = (fresh.get i).1
  level : ∀ j, j ∉ A → q.scene.level j = s.scene.level j
  footprint : ∀ i, i ∉ B → q.footprint i = s.footprint i
  project : ∃ π : Stack X t q.hidden → Stack X t s.hidden,
    (∀ x, Stage.base s.hidden (π x) = Stage.base q.hidden x) ∧
    (∀ j, available s.hidden.length j → ∀ x,
      Stage.lookup key s.hidden j (π x) = Stage.lookup key q.hidden j x) ∧
    ∀ i, i ∉ B → q.scene.cell i = (s.scene.cell i).pull π id

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-! # Effects of local edits outside the affected cells -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Function
open scoped Classical
variable {F T V E X J L K N : Type} {r t P : ℕ}
variable {A : Set E} {B : Set V} {key : V → X → ℕ}
  {β : V ⊕ ℕ → K} {s : Stage F r t T V E X}

theorem Outside.refl : Outside B A key s s β β [] :=
  ⟨rfl, fun _ _ => rfl, fun i => i.elim0, fun _ _ => rfl, fun _ _ => rfl,
    id, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => (Cell.pull_id _).symm⟩

theorem Outside.edit (v : V) (hv : v ∈ B) (c : s.Ct) (n : ℕ) :
    Outside B A key s {s.put v c with expired := n} β β [] := by
  refine ⟨rfl, fun _ _ => rfl, fun i => i.elim0, fun _ _ => rfl, fun _ _ => rfl,
    id, fun _ => rfl, fun _ _ _ => rfl, fun i hi => ?_⟩
  change update s.scene.cell v c i = (s.scene.cell i).pull id id
  rw [update_of_ne (show i ≠ v from fun e => hi (e ▸ hv)), Cell.pull_id]

theorem Outside.put (v : V) (hv : v ∈ B) (c : s.Ct) :
    Outside B A key s (s.put v c) β β [] := Outside.edit v hv c s.expired

def allocate (β : V ⊕ ℕ → K) (n : ℕ) (k : K) := update β (.inr n) k

theorem old_allocate (n : ℕ) (k : K) (j : V ⊕ ℕ) (h : available n j) :
    allocate β n k j = β j :=
  update_of_ne (show j ≠ .inr n from fun e => by subst j; exact Nat.lt_irrefl _ h) _ _

theorem Outside.advance [Field F] {u : s.St} (a : Passage P u) {v w : V} {j : E}
    (hv : v ∈ B) (hw : w ∈ B) (hj : j ∈ A) (L R : s.Sock) (S : Lower F r)
    (b : a.Branch) (k : K) :
    Outside B A key s (s.advance a v w j L R S b) β (allocate β s.hidden.length k) [(k, u.b)] := by
  refine ⟨rfl, old_allocate _ _, ?_, ?_, ?_, Prod.fst, fun _ => rfl,
    fun j h x => (Stage.lookup_previous key j h x).symm, ?_⟩
  · intro i
    simp [allocate]
  · intro e he
    exact update_of_ne (show e ≠ j from fun h => he (h ▸ hj)) _ _
  · intro i hi
    have e : ¬(i = v ∨ i = w) := by grind
    exact if_neg e
  · intro i hi
    have e : i ≠ v ∧ i ≠ w := by grind
    simp only [Stage.advance, Scene.crossed, update_of_ne e.1, update_of_ne e.2]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-!
# Composition of local rewrites

Beyond the edited vertices and seam labels, the only effect of a
rewrite is to project away its newly allocated ordinary keys.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset
open scoped Classical
variable {F T V E X J L K N : Type} {r t : ℕ} {B B' : Set V} {A A' : Set E}
  {s p q : Stage F r t T V E X} {key : V → X → ℕ}
  {β β' β'' : V ⊕ ℕ → K} {f g : List (K × ℕ)}

theorem Outside.mono (h : Outside B A key s p β β' f) (hb : B ⊆ B') (ha : A ⊆ A') :
    Outside B' A' key s p β β' f := by
  obtain ⟨π, h₁, h₂, h₃⟩ := h.project
  exact ⟨h.history, h.old, h.new, fun i hi => h.level i (fun hh => hi (ha hh)),
    fun i hi => h.footprint i (fun hh => hi (hb hh)),
    π, h₁, h₂, fun i hi => h₃ i (fun hh => hi (hb hh))⟩

theorem Outside.length (h : Outside B A key s p β β' f) :
    p.hidden.length = s.hidden.length + f.length := by simp [h.history, add_comm]

theorem Outside.known (h : Outside B A key s p β β' f) (i : V ⊕ ℕ)
    (hi : available s.hidden.length i) : available p.hidden.length i := by
  cases i <;> simp only [available, h.length] at *; omega

private theorem pull_trans {Y Z : Type} (c : Cell F r t T E X) (π : Y → X) (ρ : Z → Y) :
    (c.pull π id).pull ρ id = c.pull (π ∘ ρ) id := by
  simp only [Cell.pull, List.map_map]
  rfl

theorem Outside.trans (h : Outside B A key s p β β' f) (h' : Outside B A key p q β' β'' g) :
    Outside B A key s q β β'' (f ++ g) := by
  obtain ⟨π, hb, hk, hv⟩ := h.project
  obtain ⟨ρ, hb', hk', hv'⟩ := h'.project
  refine ⟨by simp [h.history, h'.history], ?_, ?_, ?_, ?_, π ∘ ρ, ?_, ?_, ?_⟩
  · intro j hj
    exact (h'.old j (h.known j hj)).trans (h.old j hj)
  · intro i
    have hi := i.isLt
    simp only [List.length_append] at hi
    by_cases hi' : i.val < f.length
    · have hv : available p.hidden.length (.inr (s.hidden.length + i.val) : V ⊕ ℕ) := by
        simp only [available, h.length]; omega
      rw [h'.old _ hv, h.new ⟨i.val, hi'⟩]
      simp only [List.get_eq_getElem, List.getElem_append_left hi']
    · have hi'' : i.val - f.length < g.length := by omega
      rw [show s.hidden.length + i.val = p.hidden.length + (i.val - f.length) by rw [h.length]; omega,
        h'.new ⟨_, hi''⟩]
      simp only [List.get_eq_getElem, List.getElem_append_right (Nat.le_of_not_gt hi')]
  · exact fun i hi => (h'.level i hi).trans (h.level i hi)
  · exact fun i hi => (h'.footprint i hi).trans (h.footprint i hi)
  · exact fun x => (hb _).trans (hb' x)
  · exact fun j hj x => (hk j hj _).trans (hk' j (h.known j hj) x)
  · intro i hi
    rw [hv' i hi, hv i hi, pull_trans]

variable {R : Reference J L N V E T X} {a : Record F r t J L K N}

theorem Represents.project (h : Outside B A R.key s q β β' f)
    (π : Stack X t q.hidden → Stack X t s.hidden)
    (hb : ∀ x, Stage.base s.hidden (π x) = Stage.base q.hidden x)
    (hk : ∀ j, available s.hidden.length j → ∀ x,
      Stage.lookup R.key s.hidden j (π x) = Stage.lookup R.key q.hidden j x)
    {u : s.St} {v : Entry F r t K N} (e : Represents R β s.hidden u v) :
    Represents R β' q.hidden (u.pull π id) v := by
  obtain ⟨l, hl, hr, he⟩ := e.label
  have valid j (hj : j ∈ l) := e.known j (hr ▸ List.mem_toFinset.mpr hj)
  refine ⟨e.pos, e.left, e.right, e.role, e.name, e.named, fun j hj => h.known j (e.known j hj),
    l, ?_, hr, fun x a b => ?_⟩
  · rw [← hl]
    exact List.map_congr_left fun j hj => h.old j (valid j hj)
  · have hmap : l.map (fun j => Stage.lookup R.key s.hidden j (π x)) =
        l.map (fun j => Stage.lookup R.key q.hidden j x) :=
      List.map_congr_left fun j hj => hk j (valid j hj) x
    have ht := he (π x) a b
    rw [hb, hmap] at ht
    exact ht

/-- A disjoint region keeps its entire record. -/
theorem Matches.outside (e : Matches R β s a) (h : Outside B A R.key s q β β' f)
    (hl : ∀ i, R.vertex i ∉ B) (he : ∀ i, R.edge i ∉ A) :
    Matches R β' q a := by
  obtain ⟨π, hb, hk, hv⟩ := h.project
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j hj => ?_⟩
  · rw [hv _ (hl i)]
    change List.Forall₂ _ (List.map _ _) _
    rw [List.forall₂_map_left_iff]
    exact (e.rows i).imp (fun u v h' => h'.project h π hb hk)
  · rw [hv _ (hl i)]; exact e.ports i
  · rw [h.level _ (he i), e.level]
  · rw [h.footprint _ (hl i), ← e.footprint]
    exact image_congr fun j hj => h.old j (e.known i j hj)
  · rw [h.footprint _ (hl i)] at hj
    exact h.known j (e.known i j hj)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-! # Region records for individual station operations -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset Function Stage
open scoped Classical
variable {F T V E X J L K N : Type} {r t : ℕ}

def Entry.freeze (a : Entry F r t K N) := {a with role := Role.collector}

variable {R : Reference J L N V E T X} {β : V ⊕ ℕ → K} {ns : List ℕ}
  {u v : Station F r t (Tag V T) (Stack X t ns)} {x y : Entry F r t K N}

theorem Represents.freeze (h : Represents R β ns u x) :
    Represents R β ns {u with label := {u.label with role := .collector}} x.freeze :=
  ⟨h.pos, h.left, h.right, rfl, h.name, fun hn => (hn rfl).elim, h.known, h.label⟩

variable [Field F]

def Entry.merge (x y : Entry F r t K N) (j : ℤ × ℤ) : Entry F r t K N where
  pos := x.pos
  a := (Motion.fusedEnergy x.a y.a j.1).toNat
  b := (Motion.fusedEnergy x.b y.b j.2).toNat
  role := if x.role = .collector then .collector else y.role
  name := x.name
  reads := x.reads ++ y.reads
  label := mergeLabel (N := x.a + x.b + y.a + y.b) x.label y.label
    (⟨x.a, by omega⟩, ⟨x.b, by omega⟩) (⟨y.a, by omega⟩, ⟨y.b, by omega⟩) x.reads.length

def Entry.leaf (x : Entry F r t K N) (k : K) (z : F) : Entry F r t K N :=
  ⟨z, 0, x.b, .residue, none, [k], leaveLabel⟩

def Entry.taken (x : Entry F r t K N) (k : K) (z : F) (m : ℕ) : Entry F r t K N :=
  ⟨z, m, 0, .active (x.role.clock + 1), x.name, k :: x.reads, moveLabel x.label x.a⟩

theorem Represents.merge (h : Represents R β ns u x) (g : Represents R β ns v y)
    (hn : v.label.role ≠ .collector) (j : ℤ × ℤ) :
    Represents R β ns (mergeAt u v (u.label.join v.label) j) (x.merge y j) := by
  obtain ⟨q, hq, hr, hf⟩ := h.label
  obtain ⟨s, hs, ht, he⟩ := g.label
  have name : (u.label.join v.label).name = u.label.name := by
    unfold Tag.join
    split_ifs with hc
    · rfl
    · exact (g.named hn).trans (h.named hc).symm
  have reads : (u.label.join v.label).reads = u.label.reads ∪ v.label.reads := by
    unfold Tag.join; split_ifs <;> rfl
  refine ⟨h.pos, ?_, ?_, ?_, ?_, ?_, ?_, q++s, by simp [Entry.merge, hq, hs], ?_, ?_⟩
  · simp [mergeAt, Surface.merge, Entry.merge, h.left, g.left]
  · simp [mergeAt, Surface.merge, Entry.merge, h.right, g.right]
  · by_cases hc : u.label.role = .collector <;> simp [mergeAt, Surface.merge, Entry.merge, Tag.join,
      ← h.role, ← g.role, hc]
  · exact (congrArg (Option.map R.name) name).trans h.name
  · intro hc
    exact name.trans (h.named fun hu => hc (by simp [mergeAt, Surface.merge, Tag.join, hu]))
  · intro i hi
    change i ∈ (u.label.join v.label).reads at hi
    rw [reads, mem_union] at hi
    exact hi.elim (h.known i) (g.known i)
  · simp [mergeAt, Surface.merge, reads, hr, ht]
  · intro z a b
    have hlen : x.reads.length = q.length := by rw [← hq, List.length_map]
    simp only [Entry.merge, mergeAt, Surface.merge, jointWeight, name, hf, he, g.named hn, R.empty,
      mergeLabel, hlen, List.map_append, List.take_append, List.drop_append, List.length_map, Nat.sub_self,
      List.take_zero, List.drop_zero, List.append_nil]
    simp only [← List.map_take, ← List.map_drop, List.take_length, List.drop_length, List.map_nil, List.nil_append]
    obtain ⟨hx, hy, hx', hy'⟩ := And.intro h.left (And.intro h.right (And.intro g.left g.right))
    cases x; cases y; dsimp only at hx hy hx' hy'; subst_vars; rfl

theorem Represents.leaf (h : Represents R β ns u x) (k : K) (z : F) :
    Represents R (allocate β ns.length k) (u.b::ns)
      (residue u (Tag.leave ns.length) z) (x.leaf k z) := by
  refine ⟨rfl, rfl, h.right, rfl, rfl, fun _ => rfl, ?_, [.inr ns.length], ?_, ?_, ?_⟩
  · simp [residue, Tag.leave, available]
  · simp [allocate, Entry.leaf]
  · simp [residue, Tag.leave]
  · intro x i j
    simp only [Entry.leaf, residue, leaveLabel, List.map_cons, List.map_nil, lookup_fresh, List.cons.injEq,
      Sum.inr.injEq, and_true]
    simp only [show x.2.val = j.val ↔ x.2 = j from Subtype.ext_iff.symm]
    congr!

theorem Represents.taken (h : Represents R β ns u x) (hn : u.label.role ≠ .collector)
    (k : K) (z : F) (m : ℕ) :
    Represents R (allocate β ns.length k) (u.b::ns)
      (transfer u (u.label.take ns.length) z (Motion.lowering F r) m) (x.taken k z m) := by
  obtain ⟨q, hq, hr, he⟩ := h.label
  have avail j (hj : j ∈ q) := h.known j (hr ▸ List.mem_toFinset.mpr hj)
  refine ⟨rfl, rfl, rfl, ?_, h.name, fun _ => h.named hn, ?_, .inr ns.length :: q, ?_, ?_, ?_⟩
  · simp [transfer, Tag.take, h.role, Entry.taken]
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact Nat.lt_succ_self _
    · have := h.known j hj
      cases j <;> simp only [available, List.length_cons] at *; omega
  · have ee : q.map (allocate β ns.length k) = q.map β :=
      List.map_congr_left fun j hj => old_allocate _ k j (avail j hj)
    simp only [Entry.taken, List.map_cons, ee, hq]
    rw [allocate, update_self]
  · simp [transfer, Tag.take, hr]
  · intro w i j
    have ee : q.map (fun j => lookup R.key (u.b::ns) j w) =
        q.map (fun j => lookup R.key ns j w.1) :=
      List.map_congr_left fun j hj => lookup_previous _ _ (avail j hj) _
    simp only [Entry.taken, transfer, Tag.take, base, List.map_cons, lookup_fresh, moveLabel, ee, he]
    rw [← h.left]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

/-! # Updating a region without using global identifiers -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset Function
open scoped Classical
variable {F T V E X J L K N : Type} {r t P : ℕ}
  {R : Reference J L N V E T X} {β : V ⊕ ℕ → K}
  {s : Stage F r t T V E X} {a : Record F r t J L K N}

def Record.edit (a : Record F r t J L K N) (i : J) (rows : List (Entry F r t K N)) :=
  {a with rows := update a.rows i rows}

theorem Matches.edit (h : Matches R β s a) (i : J) (c : s.Ct) (rows : List (Entry F r t K N))
    (hc : c.ports = (s.scene.cell (R.vertex i)).ports)
    (hr : List.Forall₂ (Represents R β s.hidden) c.stations rows) (m : ℕ) :
    Matches R β {s.put (R.vertex i) c with expired := m} (a.edit i rows) := by
  refine ⟨fun j => ?_, fun j => ?_, h.level, h.footprint, h.known⟩
  · change List.Forall₂ (Represents R β s.hidden)
      (update s.scene.cell (R.vertex i) c (R.vertex j)).stations (update a.rows i rows j)
    by_cases he : j = i
    · subst j; rw [update_self, update_self]; exact hr
    · rw [update_of_ne he, update_of_ne (R.vertex.injective.ne he)]; exact h.rows j
  · change (update s.scene.cell (R.vertex i) c (R.vertex j)).ports = _
    by_cases he : j = i
    · subst j; rw [update_self, hc]; exact h.ports i
    · rw [update_of_ne (R.vertex.injective.ne he)]; exact h.ports j

variable [Field F]

def Record.cross (a : Record F r t J L K N) (i j : J) (e : L) (x : Entry F r t K N)
    (k : K) (z y : F) (h m : ℕ) : Record F r t J L K N where
  rows := update (update a.rows i (x.leaf k z :: (a.rows i).tail)) j (x.taken k y m :: a.rows j)
  ports := a.ports
  level := update a.level e h
  footprint b :=
    if b = i ∨ b = j then insert k (a.footprint b ∪ x.reads.toFinset) else a.footprint b

theorem Matches.advance (h : Matches R β s a) {u : s.St} (p : Passage P u)
    (i j : J) (e : L) (l d : s.Sock) (v : p.Branch) (x : Entry F r t K N) (k : K)
    (hi : s.scene.cell (R.vertex i) = (l.plug (R.edge e) p.z).insert u)
    (hj : s.scene.cell (R.vertex j) = d.plug (R.edge e) p.y)
    (hn : i ≠ j) (hx : a.rows i = x :: (a.rows i).tail) (hc : u.label.role ≠ .collector) :
    Matches R (allocate β s.hidden.length k)
      (s.advance p (R.vertex i) (R.vertex j) (R.edge e) l d (Motion.lowering F r) v)
      (a.cross i j e x k v.2.1.val (p.root v.2.2.2) v.height v.2.2.1.val) := by
  let q := s.advance p (R.vertex i) (R.vertex j) (R.edge e) l d (Motion.lowering F r) v
  let γ := allocate β s.hidden.length k
  have ext : Outside Set.univ Set.univ R.key s q β γ [(k, u.b)] :=
    Outside.advance p (by simp) (by simp) (by simp) l d _ v k
  have hu := h.rows i
  rw [hi, hx] at hu
  obtain ⟨hu, ht⟩ := List.forall₂_cons.mp hu
  have transport (m : List s.St) (n : List (Entry F r t K N))
      (hm : List.Forall₂ (Represents R β s.hidden) m n) :
      List.Forall₂ (Represents R γ (u.b::s.hidden)) (m.map (Station.pull · Prod.fst id)) n := by
    rw [List.forall₂_map_left_iff]
    exact hm.imp fun _ _ e => e.project ext Prod.fst (fun _ => rfl)
      (fun j hh x => (Stage.lookup_previous _ _ hh x).symm)
  have near := R.vertex.injective.ne hn
  refine ⟨fun b => ?_, fun b => ?_, fun j => ?_, fun b => ?_, fun b y hy => ?_⟩
  · simp only [Stage.advance, Scene.crossed, Record.cross]
    by_cases he : b = i
    · subst b
      rw [update_of_ne hn, update_of_ne near, update_self, update_self]
      exact .cons (hu.leaf k _) (transport _ _ ht)
    by_cases he' : b = j
    · subst b
      rw [update_self, update_self]
      exact .cons (hu.taken hc k _ _) (transport _ _ (hj ▸ h.rows j))
    rw [update_of_ne he', update_of_ne he, update_of_ne (R.vertex.injective.ne he'),
      update_of_ne (R.vertex.injective.ne he)]
    exact transport _ _ (h.rows b)
  · by_cases he : b = j
    · subst b
      simp only [Stage.advance, Scene.crossed, update_self, Passage.right, Cell.insert, Cell.pull, Record.cross, ← hj]
      exact h.ports j
    by_cases he' : b = i
    · subst b
      have := h.ports i
      rw [hi] at this
      simp only [Stage.advance, Scene.crossed, update_of_ne near, update_self, Passage.left, Cell.insert, Cell.pull,
        Record.cross]
      exact this
    simp only [Stage.advance, Scene.crossed, update_of_ne (R.vertex.injective.ne he),
      update_of_ne (R.vertex.injective.ne he'), Cell.pull, Record.cross]
    exact h.ports b
  · change update s.scene.level (R.edge e) v.height (R.edge j) = update a.level e v.height j
    by_cases ha : j = e
    · subst j; rw [update_self, update_self]
    · rw [update_of_ne ha, update_of_ne (R.edge.injective.ne ha), h.level]
  · have old : (s.footprint (R.vertex b)).image γ = a.footprint b := by
      rw [← h.footprint]; exact image_congr fun i hi => ext.old i (h.known b i hi)
    have reads : u.label.reads.image γ = x.reads.toFinset := by
      obtain ⟨l, hl, hr, _⟩ := hu.label
      rw [show u.label.reads.image γ = u.label.reads.image β from
        image_congr fun i hi => ext.old i (hu.known i hi), ← hr, ← hl]
      ext z
      simp
    change (q.footprint (R.vertex b)).image γ = _
    simp only [q, Stage.advance, Record.cross, R.vertex.injective.eq_iff]
    split_ifs
    · rw [image_insert, image_union, old, reads, show γ (.inr s.hidden.length) = k from update_self ..]
    · exact old
  · simp only [Stage.advance] at hy
    split_ifs at hy
    · rcases mem_insert.mp hy with rfl|hy
      · exact Nat.lt_succ_self _
      · exact ext.known _ ((mem_union.mp hy).elim (h.known b _) (hu.known _))
    · exact ext.known _ (h.known b y hy)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

section
/-!
# Locality of keys

A crossing always leaves a fresh key at both endpoints, and
footprints never shrink. Thus any operation preserving footprints
outside a region can only move previously available keys within it.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
open Finset Stage
open scoped Classical

variable {F T V E X K : Type} [Field F] {r t P g H U : ℕ}
  {s q : Stage F r t T V E X} {keys : V → X → X → Prop} {ext : T → X → X → Prop}

namespace Stage

theorem Step.footprint_le (h : Step P g H U s q) (v : V) :
    s.footprint v ⊆ q.footprint v := by
  cases h with
  | perm | expire | merge => exact Subset.rfl
  | cross => exact carry_mono v

theorem Reach.footprint_le (h : s.Reach P g H U q) (v : V) :
    s.footprint v ⊆ q.footprint v := by
  induction h with
  | refl => exact Subset.rfl
  | tail _ h ih => exact ih.trans (h.footprint_le v)

theorem Reach.length_le (h : s.Reach P g H U q) : s.hidden.length ≤ q.hidden.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => cases h <;> first | exact ih | exact ih.trans (Nat.le_succ _)

private theorem Step.from_region (h : Step P g H U s q) (ctrl : s.Controls keys ext)
    (B : Set V) (n : ℕ) (hn : n ≤ s.hidden.length)
    (safe : ∀ v ∉ B, ∀ j ∈ q.footprint v, available n j)
    (j : V ⊕ ℕ) (old : available n j) (v : V) (hv : v ∈ B) (hj : j ∈ q.footprint v) :
    ∃ w ∈ B, j ∈ s.footprint w := by
  cases h with
  | perm | expire | merge => exact ⟨v, hv, hj⟩
  | cross x y k l u a b c i m hx =>
    have fresh : ¬ available n (Sum.inr s.hidden.length : V ⊕ ℕ) := Nat.not_lt.mpr hn
    have region : x ∈ B := by
      by_contra! hh
      exact fresh (safe x hh _ (by simp [advance]))
    simp only [advance] at hj
    split_ifs at hj
    · rcases mem_insert.mp hj with rfl | hj
      · exact (fresh old).elim
      rcases mem_union.mp hj with hj | hj
      · exact ⟨v, hv, hj⟩
      · exact ⟨x, region, (ctrl x a (by rw [hx]; exact List.mem_cons_self)).within hj⟩
    · exact ⟨v, hv, hj⟩

theorem Reach.from_region (h : s.Reach P g H U q) (ctrl : s.Controls keys ext) (B : Set V)
    (safe : ∀ v ∉ B, ∀ j ∈ q.footprint v, available s.hidden.length j)
    (j : V ⊕ ℕ) (old : available s.hidden.length j) (v : V) (hv : v ∈ B)
    (hj : j ∈ q.footprint v) : ∃ w ∈ B, j ∈ s.footprint w := by
  induction h generalizing v with
  | refl => exact ⟨v, hv, hj⟩
  | tail h step ih =>
    obtain ⟨w, hw, hj⟩ :=
      step.from_region (Reach.controls h ctrl) B _ (Reach.length_le h) safe j old v hv hj
    exact ih (fun v hv j hj => safe v hv j (step.footprint_le _ hj)) w hw hj

end Stage

namespace Local
variable {B : Set V} {A : Set E} {key : V → X → ℕ} {β γ : V ⊕ ℕ → K} {f : List (K × ℕ)}

theorem Outside.origin (h : Outside B A key s q β γ f) (reach : s.Reach P g H U q)
    (ctrl : s.Controls keys ext) (valid : ∀ v j, j ∈ s.footprint v → available s.hidden.length j)
    {v : V} {j : V ⊕ ℕ} (hj : j ∈ q.footprint v) :
    (∃ w, (v = w ∨ (v ∈ B ∧ w ∈ B)) ∧ j ∈ s.footprint w) ∨
      (v ∈ B ∧ ¬ available s.hidden.length j) := by
  by_cases hv : v ∈ B
  · by_cases hj' : available s.hidden.length j
    · obtain ⟨w, hw, hi⟩ := reach.from_region ctrl B
        (fun v hv j hj => valid v j (by rwa [h.footprint v hv] at hj)) j hj' v hv hj
      exact .inl ⟨w, .inr ⟨hv, hw⟩, hi⟩
    · exact .inr ⟨hv, hj'⟩
  · exact .inl ⟨v, .inl rfl, by rwa [h.footprint v hv] at hj⟩

end Local
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Sphere.Install.Owners -/

/-!
# One cell with station and seam marks

The local rule describes one bit in each packet. Different species
use independent assignments to these bits. Table entries can already
lie in an extension of the field of definition of the wiring rule.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

open Plant
open scoped Classical

structure Template (F B T E X : Type) (r : ℕ) where
  stations : ℕ
  ports : ℕ
  label : Fin stations → T
  seam : Fin ports → E
  width : Fin (stations + ports) → ℕ
  weight : (i : Fin stations) → X → bitsAt (width (Fin.castAdd ports i)) r → B
  rule : Bits width → F

namespace Template

variable {F B T E X : Type} [Field F] [Field B] [Algebra F B] {r : ℕ}
  (u : Template F B T E X r)

def eval (x : X) (h : E → Wedge r) : B :=
  ∑ σ : (i : Fin (u.stations + u.ports)) → bitsAt (u.width i) r,
    (∏ j, algebraMap F B (u.rule (fun i => σ i j))) *
      (∏ i, u.weight i x (σ (Fin.castAdd u.ports i))) *
      (if ∀ i, (markCode (u.width (Fin.natAdd u.stations i)) r
        (σ (Fin.natAdd u.stations i))).val = h (u.seam i) then 1 else 0)

end Template
end OAI.LinearAlgebra.MatrixExponent.Sphere
end

/-!
# Local packet coordinates

Each mark carries all packets incident to a station or crossing a
seam, in the same fixed order at both ends. The local rule equates
every occurrence of an individual wire, independently in each species.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Grid

open Finset Plant
open scoped Classical

variable {V E C : Type} {r : ℕ}

def read (rank : E → ℕ) (s : Finset E) (x : Fin s.card → Bool) (e : E) : Bool :=
  if h : e ∈ s then x ((number rank s).symm ⟨e, h⟩) else false

def write (rank : E → ℕ) (s : Finset E) (x : E → Fin r → Bool) : bitsAt s.card r :=
  fun j i => x (number rank s i).val j

theorem read_write (rank : E → ℕ) {s : Finset E} (x : E → Fin r → Bool) (j : Fin r) {e : E} (he : e ∈ s) :
    read rank s (write rank s x j) e = x e j := by simp [read, write, he]

theorem read_ext {rank : E → ℕ} {s : Finset E} {x y : Fin s.card → Bool}
    (h : ∀ e ∈ s, read rank s x e = read rank s y e) : x = y := by
  funext i
  let e := number rank s i
  have he := h e.val e.property
  simpa [read, e, (number rank s i).property] using he

variable [Fintype V] [Fintype E] [Fintype C] (g : Grid V E C)

abbrev Index (c : C) := Fin ((g.stations c).card + (g.ports c).card)

def label (c : C) (i : Fin (g.stations c).card) : V := (number g.stationRank (g.stations c) i).val

def seam (c : C) (i : Fin (g.ports c).card) : g.Seam := (number g.seamRank (g.ports c) i).val

def mark (c : C) : g.Index c → Finset E :=
  Fin.append (g.uses ∘ g.label c) (g.carries ∘ g.seam c)

@[simp] theorem mark_label (c : C) (i : Fin (g.stations c).card) :
    g.mark c (Fin.castAdd _ i) = g.uses (g.label c i) := Fin.append_left _ _ _

@[simp] theorem mark_seam (c : C) (i : Fin (g.ports c).card) :
    g.mark c (Fin.natAdd _ i) = g.carries (g.seam c i) := Fin.append_right _ _ _

omit [Fintype E] [Fintype C] in
theorem label_cell (c : C) (i : Fin (g.stations c).card) : g.cell (g.label c i) = c :=
  (mem_filter.mp (number g.stationRank (g.stations c) i).property).2

omit [Fintype V] [Fintype E] in
theorem seam_installed (c : C) (s : g.Seam) (hs : s.val.1 = c ∨ s.val.2 = c) :
    ∃ i, g.seam c i = s := by
  have h : s ∈ g.ports c := mem_filter.mpr ⟨mem_univ _, hs⟩
  exact ⟨(number g.seamRank (g.ports c)).symm ⟨s, h⟩, by simp [seam]⟩

theorem appears (e : E) : ∃ i, e ∈ g.mark (g.cell (g.src e)) i := by
  let c := g.cell (g.src e)
  have h : g.src e ∈ g.stations c := by simp [stations, c]
  refine ⟨Fin.castAdd _ ((number g.stationRank (g.stations c)).symm ⟨g.src e, h⟩), ?_⟩
  simp [c, label, uses]

theorem touches (c : C) (i : g.Index c) {e : E} (he : e ∈ g.mark c i) :
    g.cell (g.src e) = c ∨ g.cell (g.dst e) = c := by
  induction i using Fin.addCases with
  | left i =>
    rw [mark_label] at he
    rcases (mem_filter.mp he).2 with hs | hd
    · exact .inl (hs ▸ g.label_cell _ i)
    · exact .inr (hd ▸ g.label_cell _ i)
  | right i =>
    rw [mark_seam] at he
    obtain ⟨hs, hd⟩ := (mem_filter.mp he).2
    rw [hs, hd]
    exact (mem_filter.mp (number g.seamRank (g.ports c) i).property).2

def width (c : C) (i : g.Index c) := (g.mark c i).card

abbrev Local (r : ℕ) (c : C) := ∀ i, bitsAt (g.width c i) r

def Agree (c : C) (x : Bits (g.width c)) : Prop :=
  ∀ i j e, e ∈ g.mark c i → e ∈ g.mark c j →
    read g.packetRank (g.mark c i) (x i) e = read g.packetRank (g.mark c j) (x j) e

def template (F : Type) [Field F] {B X : Type}
    (weight : V → X → (E → Fin r → Bool) → B) (c : C) : Template F B V g.Seam X r where
  stations := (g.stations c).card
  ports := (g.ports c).card
  label := g.label c
  seam := g.seam c
  width := g.width c
  weight i x z := weight (g.label c i) x (fun e j => read g.packetRank (g.mark c (Fin.castAdd _ i)) (z j) e)
  rule p := if g.Agree c p then 1 else 0

end OAI.LinearAlgebra.MatrixExponent.Sphere.Grid
end

/-! # Each original station has one mark and each seam has its two ends -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Grid
open Finset
open scoped Classical

variable {V E C : Type} (g : Grid V E C)

def labelEquiv [Fintype V] : (Σ c, Fin (g.stations c).card) ≃ V :=
  Equiv.ofBijective (fun p => g.label p.1 p.2) (by
    constructor
    · rintro ⟨c, i⟩ ⟨d, j⟩ he
      have eq : c = d := (g.label_cell c i).symm.trans
        ((congrArg g.cell he).trans (g.label_cell d j))
      subst d
      have h : i = j := (number g.stationRank (g.stations c)).injective (Subtype.ext he)
      subst j
      rfl
    · intro v
      have h : v ∈ g.stations (g.cell v) := by simp [stations]
      exact ⟨⟨g.cell v, (number g.stationRank _).symm ⟨v, h⟩⟩, by simp [label]⟩)

def endCell (s : g.Seam) (t : Bool) := cond t s.val.2 s.val.1

variable [Fintype C]

def side (c : C) (i : Fin (g.ports c).card) := decide ((g.seam c i).val.2 = c)

theorem endCell_side (c : C) (i : Fin (g.ports c).card) :
    g.endCell (g.seam c i) (g.side c i) = c := by
  have hs : (g.seam c i).val.1 = c ∨ (g.seam c i).val.2 = c :=
    (mem_filter.mp (number g.seamRank (g.ports c) i).property).2
  by_cases h : (g.seam c i).val.2 = c
  · simp [endCell, side, h]
  · simp [endCell, side, h, hs.resolve_right h]

def seamEquiv : (Σ c, Fin (g.ports c).card) ≃ g.Seam × Bool :=
  Equiv.ofBijective (fun p => (g.seam p.1 p.2, g.side p.1 p.2)) (by
    constructor
    · rintro ⟨c, i⟩ ⟨d, j⟩ he
      obtain ⟨hs, ht⟩ := Prod.mk.inj he
      have eq : c = d := (g.endCell_side c i).symm.trans
        ((congrArg₂ g.endCell hs ht).trans (g.endCell_side d j))
      subst d
      have h : i = j := (number g.seamRank (g.ports c)).injective (Subtype.ext hs)
      subst j
      rfl
    · rintro ⟨q, _|_⟩
      · obtain ⟨i, hi⟩ := g.seam_installed q.val.1 q (.inl rfl)
        exact ⟨⟨_, i⟩, Prod.ext hi (by simp [side, hi, q.property.1.symm])⟩
      · obtain ⟨i, hi⟩ := g.seam_installed q.val.2 q (.inr rfl)
        exact ⟨⟨_, i⟩, Prod.ext hi (by simp [side, hi])⟩)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Grid
end

/-!
# Globally consistent seam assignments

The support of the product of the wiring rules is in bijection with
the original independent packet bits. Both directions of this
bijection matter in positive characteristic.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Grid
open Finset Plant
open scoped Classical

variable {V E C : Type} {r : ℕ}

private theorem code_read {rank : E → ℕ} {s t : Finset E} (x : bitsAt s.card r) (y : bitsAt t.card r)
    (h : s = t) (he : (markCode _ r x).val = (markCode _ r y).val) (j : Fin r) (e : E) :
    read rank s (x j) e = read rank t (y j) e := by
  subst t
  rw [(markCode _ r).injective (Subtype.ext he)]

variable [Fintype V] [Fintype E] [Fintype C] (g : Grid V E C)

def energy (r : ℕ) (s : g.Seam) := r * (8 * (g.carries s).card ^ 2)

abbrev State (r : ℕ) := ∀ s, Level r (g.energy r s)
abbrev Profile (r : ℕ) := g.State r × (∀ c, g.Local r c)

def Fits (h : g.State r) (c : C) (x : g.Local r c) : Prop :=
  ∀ i, (markCode (g.width c (Fin.natAdd _ i)) r (x (Fin.natAdd _ i))).val = (h (g.seam c i)).val

def Valid (z : g.Profile r) : Prop :=
  ∀ c, (∀ j, g.Agree c (fun i => z.2 c i j)) ∧ g.Fits z.1 c (z.2 c)

def record (x : E → Fin r → Bool) : g.Profile r :=
  (fun s => markCode _ r (write g.packetRank (g.carries s) x), fun c i => write g.packetRank (g.mark c i) x)

theorem valid_record (x : E → Fin r → Bool) : g.Valid (g.record x) := by
  intro c
  constructor
  · intro j i i' e hi hi'
    exact (read_write g.packetRank x j hi).trans (read_write g.packetRank x j hi').symm
  · intro i
    exact congrArg (fun s : Finset E => (markCode _ r (write g.packetRank s x)).val) (g.mark_seam c i)

theorem record_injective : Function.Injective (g.record (r := r)) := by
  intro x y he
  funext e j
  let c := g.cell (g.src e)
  obtain ⟨i, hi⟩ := g.appears e
  rw [← read_write g.packetRank x j hi, ← read_write g.packetRank y j hi]
  exact congrArg (fun z : g.Profile r => read g.packetRank (g.mark c i) (z.2 c i j) e) he

private theorem across {z : g.Profile r} (hz : g.Valid z) (e : E) (j : Fin r)
    (i : g.Index (g.cell (g.src e))) (i' : g.Index (g.cell (g.dst e)))
    (hi : e ∈ g.mark _ i) (hi' : e ∈ g.mark _ i')
    (hne : g.cell (g.src e) ≠ g.cell (g.dst e)) :
    read g.packetRank (g.mark _ i) (z.2 _ i j) e = read g.packetRank (g.mark _ i') (z.2 _ i' j) e := by
  let c := g.cell (g.src e)
  let d := g.cell (g.dst e)
  let s : g.Seam := ⟨(c, d), hne, e, rfl, rfl⟩
  obtain ⟨u, hu⟩ := g.seam_installed c s (.inl rfl)
  obtain ⟨v, hv⟩ := g.seam_installed d s (.inr rfl)
  let k := Fin.natAdd (g.stations c).card u
  let l := Fin.natAdd (g.stations d).card v
  have hk : g.mark c k = g.carries s := by rw [mark_seam, hu]
  have hl : g.mark d l = g.carries s := by rw [mark_seam, hv]
  have he : e ∈ g.carries s := mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩
  have eq := ((hz c).2 u).trans
    ((congrArg (fun s => (z.1 s).val) (hu.trans hv.symm)).trans ((hz d).2 v).symm)
  exact ((hz c).1 j i k e hi (hk.symm ▸ he)).trans
    ((code_read _ _ (hk.trans hl.symm) eq j e).trans ((hz d).1 j l i' e (hl.symm ▸ he) hi'))

theorem valid_range {z : g.Profile r} (hz : g.Valid z) : ∃ x, g.record x = z := by
  choose i hi using g.appears
  let x e j := read g.packetRank (g.mark _ (i e)) (z.2 _ (i e) j) e
  have hx c k j e (he : e ∈ g.mark c k) : x e j = read g.packetRank (g.mark c k) (z.2 c k j) e := by
    by_cases h : g.cell (g.src e) = c
    · subst c
      exact (hz _).1 j _ k e (hi e) he
    · have ht := (g.touches c k he).resolve_left h
      subst c
      exact g.across hz e j _ _ (hi e) he h
  have local_eq : (g.record x).2 = z.2 := by
    funext c k j
    exact read_ext fun e he => (read_write g.packetRank x j he).trans (hx c k j e he)
  refine ⟨x, Prod.ext ?_ local_eq⟩
  funext s
  obtain ⟨p, hp⟩ := g.seam_installed s.val.1 s (.inl rfl)
  have h₁ := (g.valid_record x s.val.1).2 p
  have h₂ := (hz s.val.1).2 p
  rw [local_eq] at h₁
  exact Subtype.ext ((congrArg (fun t => ((g.record x).1 t).val) hp.symm).trans
    ((h₁.symm.trans h₂).trans (congrArg (fun t => (z.1 t).val) hp)))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Grid
end

/-! # Sewing a grid of local wiring rules -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Grid
open Finset Plant
open scoped Classical

variable {V E C X B : Type} [Fintype V] [Fintype E] [Fintype C] {r : ℕ}
  (g : Grid V E C) (F : Type) [Field F] [Field B] [Algebra F B]
  (w : V → X → (E → Fin r → Bool) → B)

instance stateFintype : Fintype (g.State r) := inferInstance

def LocalWeight := ∀ v x s t, (∀ e ∈ g.uses v, s e = t e) → w v x s = w v x t

private def term (x : X) (s : g.State r) (c : C) (t : g.Local r c) : B :=
  (∏ j, algebraMap F B ((g.template F w c).rule (fun i => t i j))) *
    (∏ i, (g.template F w c).weight i x (t (Fin.castAdd _ i))) *
      if g.Fits s c t then 1 else 0

private theorem term_valid {z : g.Profile r} (x : X)
    (h : (∏ c, g.term F w x z.1 c (z.2 c)) ≠ 0) : g.Valid z := by
  intro c
  have hc := prod_ne_zero_iff.mp h c (mem_univ _)
  unfold term at hc
  refine ⟨?_, ?_⟩
  · intro j
    have hj := prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hc).1).1 j (mem_univ _)
    by_contra hn
    simp [template, hn] at hj
  · by_contra hn
    rw [if_neg hn, mul_zero] at hc
    exact hc rfl

private theorem term_record (hw : g.LocalWeight w) (x : X) (s : E → Fin r → Bool) (c : C) :
    g.term F w x (g.record s).1 c ((g.record s).2 c) = ∏ v ∈ g.stations c, w v x s := by
  have hv := g.valid_record s c
  unfold term
  rw [if_pos hv.2, mul_one]
  have he (j : Fin r) : (g.template F w c).rule (fun i => (g.record s).2 c i j) = 1 :=
    if_pos (hv.1 j)
  simp_rw [he, map_one]
  rw [prod_const_one, one_mul]
  trans ∏ i : Fin (g.stations c).card, w (g.label c i) x s
  · refine prod_congr rfl fun i _ => ?_
    apply hw
    intro e he
    funext j
    exact read_write g.packetRank s j ((g.mark_label c i).symm ▸ he)
  · rw [prod_subtype (g.stations c) (fun _ => Iff.rfl)]
    exact Equiv.prod_comp (number g.stationRank (g.stations c)) (fun v => w v.val x s)

theorem sew (hw : g.LocalWeight w) (x : X) :
    (∑ s : g.State r, ∏ c, (g.template F w c).eval x (fun e => (s e).val)) =
      ∑ t : E → Fin r → Bool, ∏ v, w v x t := by
  let value (p : g.Profile r) := ∏ c, g.term F w x p.1 c (p.2 c)
  trans ∑ p, value p
  · rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro s _
    trans ∏ c, ∑ t, g.term F w x s c t
    · apply prod_congr rfl
      intro c _
      unfold Template.eval term
      apply sum_congr rfl
      intro t _
      congr! 2
    · rw [Fintype.prod_sum]
  · rw [← sum_subset (subset_univ (univ.image (g.record (r := r)))) (by
        intro p _ hp
        by_contra h
        obtain ⟨t, ht⟩ := g.valid_range (g.term_valid F w x h)
        exact hp (mem_image.mpr ⟨t, mem_univ _, ht⟩)),
      sum_image g.record_injective.injOn]
    apply sum_congr rfl
    intro t _
    simp only [value, term_record g F w hw]
    exact prod_fiberwise _ _ _

end OAI.LinearAlgebra.MatrixExponent.Sphere.Grid
end

/-! # Using a fixed wiring program over a larger field -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Private

open Sphere Plant Finset
variable {F B : Type} [Field F] [Field B] [Algebra F B] {m n b d r : ℕ}

def Program.lift (B : Type) [Field B] [Algebra F B] (p : Program F n b d) :
    Program B n b d where
  labels := p.labels
  scalar e i := algebraMap F B (p.scalar e i)
  table e i j x y := algebraMap F B (p.table e i j x y)

private def push (u : Site F r) : Site B r := (algebraMap F B u.1, u.2)

private theorem push_bundle (z : Fin m → F) (V : Fin m → Wedge r) (l : List (Fin m)) :
    (bundle z V l).map push = bundle (algebraMap F B ∘ z) V l := by
  simp [bundle, List.map_flatMap, Function.comp_def, push]

private theorem push_sphere (xs : List (Site F r)) :
    algebraMap F B (wick fieldKernel xs) = wick fieldKernel (xs.map push) := by
  rw [wick_hom, wick_map]
  simp only [map_kernel, push]

theorem lift_eval (p : Program F n b d) (z : Fin m → F) (y q : Fin n → F)
    {w : Fin m → ℕ} (X : Marks w (d * b)) :
    algebraMap F B (p.eval q (marked z y X)) =
      (p.lift B).eval (algebraMap F B ∘ q) (marked (algebraMap F B ∘ z) (algebraMap F B ∘ y) X) := by
  simp only [Program.eval, Program.lift, term, marked, map_sum, map_prod, map_mul,
    push_sphere, List.map_append, push_bundle]
  rfl

theorem lift_demand (w : Fin m → ℕ) (L : Bits w → F) (X : Marks w r) :
    algebraMap F B (demand w L X) = demand w (algebraMap F B ∘ L) X := by
  simp only [demand, map_sum, apply_ite (algebraMap F B), map_prod, map_zero, Function.comp_apply]

end OAI.LinearAlgebra.MatrixExponent.Routing.Private
end

/-! # Applying the station tables to the implanted rule -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Template

open Plant Routing.Private Finset
open scoped Classical

variable {F B T E X : Type} [Field F] [Field B] [Algebra F B] {r : ℕ}
  (u : Template F B T E X r)

abbrev old (i : Fin u.stations) := Fin.castAdd u.ports i
abbrev edge (i : Fin u.ports) := Fin.natAdd u.stations i

abbrev level (i : Fin (u.stations + u.ports)) := r * (8 * (u.width i) ^ 2)

abbrev Local := ∀ i, Level r (u.level (u.old i))

def complete (a : u.Local) (h : E → Wedge r) (he : ∀ j, energy (h (u.seam j)).val = u.level (u.edge j)) :
    Marks u.width r :=
  Fin.addCases a (fun j => ⟨h (u.seam j), he j⟩)

def stationWeight (x : X) (i : Fin u.stations) (w : Level r (u.level (u.old i))) : B :=
  ∑ y, if markCode _ r y = w then u.weight i x y else 0

omit [Field F] [Algebra F B] in
theorem stationWeight_code (x : X) (i : Fin u.stations) (y : bitsAt (u.width (u.old i)) r) :
    u.stationWeight x i (markCode _ r y) = u.weight i x y := by
  simp [stationWeight, (markCode (u.width (u.old i)) r).injective.eq_iff]

theorem eval_demand (x : X) (h : E → Wedge r)
    (he : ∀ j, energy (h (u.seam j)).val = u.level (u.edge j)) :
    u.eval x h = ∑ a : u.Local, (∏ i, u.stationWeight x i (a i)) *
      demand u.width (algebraMap F B ∘ u.rule) (u.complete a h he) := by
  unfold eval demand
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  let y : u.Local := fun i => markCode _ r (σ (u.old i))
  have agree (v : u.Local) :
      (∀ i, markCode (u.width i) r (σ i) = u.complete v h he i) ↔
        y = v ∧ ∀ i, (markCode (u.width (u.edge i)) r (σ (u.edge i))).val = h (u.seam i) := by
    rw [Fin.forall_fin_add]
    simp only [old, edge, complete, Fin.addCases_left, Fin.addCases_right, funext_iff, y, Subtype.ext_iff]
  simp only [agree, ite_and, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, y, old, edge,
    stationWeight_code, Function.comp_apply, mul_one]
  split_ifs
  · exact mul_comm _ _
  · rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Template
end

/-! # One surface cell from a wiring template and a private program -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Template

open Plant Surface Routing.Private Finset
open scoped Classical

variable {F B T E X : Type} [Field B] {n b d : ℕ}
  (u : Template F B T E X (d * b))

/-- The original labels, a vacuum collector, and auxiliary slots. -/
abbrev Name (T : Type) (n : ℕ) := T ⊕ Option (Fin n)

variable (p : Program B n b d)

abbrev Atom := Station B (d * b) d (Name T n) (X × Fin p.labels)

variable (s : Shape n b d) (z : Fin (u.stations + u.ports) → B) (y : Fin n → B) (w : B)

def original (i : Fin u.stations) : Atom (T := T) (X := X) p where
  pos := z (u.old i)
  label := .inl (u.label i)
  a := u.level (u.old i)
  b := 0
  table x a _ := u.stationWeight x.1 i a

def aux (i : Fin n) : Atom (T := T) (X := X) p where
  pos := y i
  label := .inr (some i)
  a := (s.1 i).val
  b := (s.2 i).val
  table x := p.table s x.2 i

def collector : Atom (T := T) (X := X) p where
  pos := w
  label := .inr none
  a := 0
  b := 0
  table x _ _ := p.scalar s x.2

def cell : Cell B (d * b) d (Name T n) E (X × Fin p.labels) where
  ports := List.ofFn fun i => (u.seam i, z (u.edge i))
  stations := collector p s w :: (List.ofFn (aux p s y) ++ List.ofFn (u.original p z))

variable (P : ℕ) (x : X) (v : Fin p.labels)

private theorem batch_original (f : Test B (d * b) d) :
    batch P (x, v) (List.ofFn (u.original p z)) f =
      ∑ a : u.Local, (∏ i, u.stationWeight x i (a i)) *
        f (bundle (fun i => z (u.old i) ^ P) (fun i => (a i).val) (List.finRange _)) [] := by
  rw [batch_ofFn]
  change (∑ a : u.Local, ∑ a' : Fin u.stations → Level d 0,
    (∏ i, u.stationWeight x i (a i)) *
      f (bundle (fun i => z (u.old i) ^ P) (fun i => (a i).val) (List.finRange _))
        (bundle (fun i => z (u.old i)) (fun i => (a' i).val) (List.finRange _))) = _
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_unique]
  have hempty : bundle (fun i => z (u.old i)) (fun _ => (vac d).val)
      (List.finRange u.stations) = [] := by simp [bundle, vac]
  rw [show (default : Fin u.stations → Level d 0) = fun _ => vac d from Subsingleton.elim _ _, hempty]

private theorem bundle_complete (a : u.Local) (h : E → Wedge (d * b))
    (he : ∀ j, energy (h (u.seam j)).val = u.level (u.edge j)) :
    bundle (fun i => z i ^ P) (fun i => (u.complete a h he i).val) (List.finRange _) =
      bundle (fun i => z (u.old i) ^ P) (fun i => (a i).val) (List.finRange _) ++
        ends P h (List.ofFn fun i => (u.seam i, z (u.edge i))) := by
  unfold bundle ends modes
  rw [show List.finRange (u.stations + u.ports) =
    (List.finRange u.stations).map u.old ++ (List.finRange u.ports).map u.edge by
    rw [← List.ofFn_id, List.ofFn_add]
    simp [List.ofFn_eq_map, old]; exact fun _ => rfl]
  simp only [List.ofFn_eq_map, List.flatMap_append, List.flatMap_map,
    complete, old, edge, Fin.addCases_left, Fin.addCases_right]

private theorem reverse_sums {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : I → J → K → B) : (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ j, ∑ i, f i j k := by
  simp_rw [sum_comm (s := univ (α := J)) (t := univ (α := K))]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem eval_cell (h : E → Wedge (d * b))
    (he : ∀ j, energy (h (u.seam j)).val = u.level (u.edge j)) :
    (u.cell p s z y w).eval P (x, v) h =
      ∑ a : u.Local, (∏ i, u.stationWeight x i (a i)) * p.scalar s v *
        term y s (p.table s v) (marked (fun i => z i ^ P) (fun i => y i ^ P) (u.complete a h he)) := by
  simp only [Cell.eval, cell, batch, collector]
  rw [Fintype.sum_unique, Fintype.sum_unique]
  change p.scalar s v * batch P (x, v) _ (fun l m => forms (l ++ _) m) = _
  rw [batch_append, batch_ofFn]
  simp_rw [batch_original]
  unfold term marked
  simp only [bundle_complete, mul_sum, forms, List.append_nil, List.append_assoc]
  rw [reverse_sums]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro m _
  simp only [aux, modes, bundle]
  ring

/-- Summing the public shapes and internal selectors recovers the
template for every compatible seam assignment. -/
theorem eval_install [Field F] [Algebra F B] (h : E → Wedge (d * b))
    (he : ∀ j, energy (h (u.seam j)).val = u.level (u.edge j))
    (hp : ∀ a : Marks u.width (d * b),
      p.eval y (marked (fun i => z i ^ P) (fun i => y i ^ P) a) =
        demand u.width (algebraMap F B ∘ u.rule) a) :
    (∑ s, ∑ v, (u.cell p s z y w).eval P (x, v) h) = u.eval x h := by
  rw [eval_demand u x h he]
  simp_rw [← hp, Program.eval, mul_sum, eval_cell u _ _ _ _ _ _ _ _ _ he, mul_assoc]
  simp_rw [sum_comm (s := univ (α := Fin p.labels)) (t := univ (α := u.Local))]
  rw [sum_comm]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Template
end

/-!
# Uniform planting in a cell

Choose regular marks in a fixed finite field. Both the scalar selector
and the local coupling tables then work in every extension, including
one chosen later for the motion procedure.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Template

open Filter
open Routing.Private
open scoped Classical

variable {F K B T E X : Type} [Field F] [Field B] [Algebra F B] {m n b d P : ℕ}

/-- Three disjoint sets of positions on the private sphere. -/
abbrev MarksAt (B : Type) (n m : ℕ) := Fin m ⊕ Option (Fin n) ↪ B

def oldPos (q : MarksAt B n m) : Fin m ↪ B := ⟨fun i => q (.inl i), q.injective.comp Sum.inl_injective⟩

def auxPos (q : MarksAt B n m) : Fin n ↪ B :=
  ⟨fun i => q (.inr (some i)), q.injective.comp (Sum.inr_injective.comp (Option.some_injective _))⟩

structure Patch (u : Template F B T E X (d * b)) (P n : ℕ) (ε : ℝ) where
  pos : MarksAt B n (u.stations + u.ports)
  program : Program B n b d
  small : (program.labels : ℝ) ≤ Real.exp (ε * d * b)
  sound : ∀ a : Marks u.width (d * b),
    program.eval (auxPos pos) (marked (fun i => oldPos pos i ^ P) (fun i => auxPos pos i ^ P) a) =
      demand u.width (algebraMap F B ∘ u.rule) a

def Patch.cell {u : Template F B T E X (d * b)} {ε : ℝ} (p : u.Patch P n ε) (s : Shape n b d) :=
  u.cell p.program s (oldPos p.pos) (auxPos p.pos) (p.pos (.inr none))

theorem Patch.eval {u : Template F B T E X (d * b)} {ε : ℝ} (p : u.Patch P n ε)
    (x : X) (h : E → Wedge (d * b)) (he : ∀ j, energy (h (u.seam j)).val = u.level (u.edge j)) :
    (∑ s, ∑ v, (p.cell s).eval P (x, v) h) = u.eval x h :=
  u.eval_install _ _ _ _ _ _ _ he p.sound

/-- Block thresholds are fixed before choosing the working extension,
the Frobenius power, or the template. -/
theorem patches [Fintype F] [Field K] [Infinite K] [Algebra F K] [NeZero n]
    (sync : Prices.SharedPrice K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ d : ℕ in atTop,
      ∀ (P : ℕ), Function.Injective (fun x : F => x ^ P) →
      ∀ (B T E X : Type) (_ : Field B) (_ : Algebra F B) (u : Template F B T E X (d * b)),
        (∑ i, 4 * u.width i) ≤ n → u.stations + u.ports + n + 1 ≤ Fintype.card F →
        Nonempty (u.Patch P n ε) := by
  filter_upwards [install (n := n) (F := F) sync hε] with b hb
  filter_upwards [hb] with d hd
  intro P hP B T E X _ _ u hw hcard
  let q : MarksAt F n (u.stations + u.ports) := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa [add_assoc] using hcard))
  let f : F ↪ F := ⟨fun x => x ^ P, hP⟩
  let z := (oldPos q).trans f
  let y := (auxPos q).trans f
  have distinct (i j) : y j ≠ z i := by
    intro h
    have he := q.injective (f.injective h)
    contradiction
  obtain ⟨p, hp, he⟩ := hd _ z y (auxPos q) distinct u.width hw u.rule
  let g : F ↪ B := ⟨algebraMap F B, (algebraMap F B).injective⟩
  refine ⟨⟨q.trans g, p.lift B, hp, fun a => ?_⟩⟩
  have h := congrArg (algebraMap F B) (he a)
  rw [lift_eval, lift_demand] at h
  have hz : algebraMap F B ∘ z = fun i => oldPos (q.trans g) i ^ P :=
    funext fun _ => map_pow _ _ _
  have hy : algebraMap F B ∘ y = fun i => auxPos (q.trans g) i ^ P :=
    funext fun _ => map_pow _ _ _
  rw [hz, hy] at h
  exact h

end OAI.LinearAlgebra.MatrixExponent.Sphere.Template
end

/-! # Contracting a family of implanted cells along their common seams -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Template

open Finset Routing.Private
open scoped Classical

variable {F B T E X V L : Type} [Field F] [Field B] [Algebra F B]
  {n b d P : ℕ} {ε : ℝ} {u : V → Template F B T E X (d * b)}

abbrev Kits (u : V → Template F B T E X (d * b)) (P n : ℕ) (ε : ℝ) :=
  ∀ i, (u i).Patch P n ε

abbrev Keys (p : Kits u P n ε) := ∀ i, Fin (p i).program.labels

/-- Each auxiliary table sees the private selector of its own cell. -/
def cells (p : Kits u P n ε) (tag : V → Name T n → L) (s : V → Shape n b d) (i : V) :
    Surface.Cell B (d * b) d L E (X × Keys p) :=
  ((p i).cell (s i)).pull (fun x => (x.1, x.2 i)) (tag i)

variable [Fintype V] [Fintype E]

theorem eval_cells (p : Kits u P n ε) (tag : V → Name T n → L) (D : E → ℕ)
    (he : ∀ i j, D ((u i).seam j) = (u i).level ((u i).edge j)) (x : X) :
    (∑ s, ∑ v, Surface.eval P (cells p tag s) D (x, v)) =
      ∑ h : ∀ e, Level (d * b) (D e), ∏ i, (u i).eval x (fun e => (h e).val) := by
  unfold Surface.eval
  simp_rw [sum_comm (s := univ (α := Keys p)) (t := univ (α := ∀ e, Level (d * b) (D e)))]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  have each (i : V) := (p i).eval x (fun e => (h e).val)
    (fun j => (h ((u i).seam j)).property.trans (he i j))
  simp only [cells, Surface.Cell.eval_pull, ← each]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  rw [Fintype.prod_sum]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Template
end

/-! # The planted marks and their distinct positions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Template
open Routing.Private Surface

variable {F B T E X C L : Type} [Field F] [Field B] [Algebra F B]
  {n d b m : ℕ} {ε : ℝ} {u : C → Template F B T E X (d * b)}
  (p : Kits u m n ε) (tag : C → Name T n → L) (s : C → Shape n b d) (c : C)

private def place (v : Atom (T := T) (X := X) (p c).program) :
    Station B (d * b) d L (X × Keys p) :=
  v.pull (fun x => (x.1, x.2 c)) (tag c)

def originalAt (i : Fin (u c).stations) :=
  place p tag c ((u c).original (p c).program (oldPos (p c).pos) i)

def auxAt (i : Fin n) :=
  place p tag c (aux (p c).program (s c) (auxPos (p c).pos) i)

def collectorAt :=
  place p tag c (collector (p c).program (s c) ((p c).pos (.inr none)))

theorem cells_stations :
    (cells p tag s c).stations = collectorAt p tag s c ::
      (List.ofFn (auxAt p tag s c) ++ List.ofFn (originalAt p tag c)) := by
  simp only [cells, Cell.pull, Patch.cell, cell, List.map_cons, List.map_append, List.map_ofFn]
  rfl

theorem cells_ports : (cells p tag s c).ports =
    List.ofFn (fun j => ((u c).seam j, oldPos (p c).pos ((u c).edge j))) := rfl

private theorem marks_nodup {B : Type} {k n : ℕ} (q : MarksAt B n k) :
    (q (.inr none) :: (List.ofFn (auxPos q) ++ List.ofFn (oldPos q))).Nodup := by
  simp only [List.nodup_cons, List.mem_append, List.mem_ofFn, List.nodup_append,
    List.nodup_ofFn]
  refine ⟨?_, (auxPos q).injective, (oldPos q).injective, ?_⟩
  · rintro (⟨i, h⟩ | ⟨i, h⟩) <;> cases q.injective h
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    cases q.injective h

theorem cells_positions :
    ((cells p tag s c).stations.map Station.pos ++ (cells p tag s c).ports.map Prod.snd).Nodup := by
  rw [cells_stations, cells_ports]
  simp only [List.map_cons, List.map_append, List.map_ofFn, List.cons_append, List.append_assoc]
  have h := marks_nodup (p c).pos
  rw [List.ofFn_add (f := ⇑(oldPos (p c).pos))] at h
  exact h

end OAI.LinearAlgebra.MatrixExponent.Sphere.Template
end

/-!
# Consecutive packets of parallel wires

Within each ordered pair of endpoints, enumerate the wires by source
offset. Consecutive offsets in this fiber are consecutive species unless
the first wire is at a packet boundary.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing

open scoped Classical

private theorem ordered_index {A : Type} [Fintype A] (t : A → ℕ) (ht : Function.Injective t)
    (n r : ℕ) (hcard : Fintype.card A = n * r) :
    ∃ f : A ≃ Fin n × Fin r,
      (∀ i, (finProdFinEquiv (f i)).val = (Finset.univ.filter (fun j => t j < t i)).card) ∧
      ∀ i j, t i + 1 = t j → (f i).2.val + 1 < r →
      (f i).1 = (f j).1 ∧ (f i).2.val + 1 = (f j).2.val := by
  let : LinearOrder A := LinearOrder.lift' t ht
  let g := (Fintype.orderIsoFinOfCardEq A hcard).symm
  let f := g.toEquiv.trans finProdFinEquiv.symm
  have index (a : A) : finProdFinEquiv (f a) = g a := finProdFinEquiv.apply_symm_apply _
  refine ⟨f, fun i => ?_, fun i j hij hi => ?_⟩
  · have eq : (Finset.univ.filter (fun j => t j < t i)).image g = Finset.Iio (g i) := by
      ext j
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      constructor
      · rintro ⟨x, h, rfl⟩
        exact g.lt_iff_lt.mpr h
      · exact fun h => ⟨g.symm j, g.symm_apply_lt.mpr h, g.apply_symm_apply _⟩
    rw [index, ← Fin.card_Iio, ← eq, Finset.card_image_of_injective _ g.injective]
  have hlt : g i < g j := g.strictMono (show t i < t j by omega)
  have hstep : (g i).val + 1 = (g j).val := by
    by_contra hn
    let k : Fin (n * r) := ⟨(g i).val + 1, by omega⟩
    have h₁ : t i < t (g.symm k) := g.lt_symm_apply.mpr (show (g i).val < k.val by simp [k])
    have h₂ : t (g.symm k) < t j := g.symm_apply_lt.mpr (show k.val < (g j).val by dsimp [k]; omega)
    omega
  have he : ((f i).1, ⟨(f i).2.val + 1, hi⟩) = f j := by
    apply finProdFinEquiv.injective
    apply Fin.ext
    rw [index, finProdFinEquiv_apply_val, ← hstep, ← index, finProdFinEquiv_apply_val]
    exact Nat.add_right_comm _ _ _
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg (fun p => p.2.val) he
  exact ⟨h₁, h₂⟩

variable {F : Type} {a b : Wire} {G : Diagram F a b} {r : ℕ}

def Packets.Ordered (p : Packets G r) : Prop :=
  ∀ {e f}, G.source e = G.source f → G.target e = G.target f →
    G.srcOffset e + 1 = G.srcOffset f → (p.bits e).2.val + 1 < r →
      (p.bits e).1 = (p.bits f).1 ∧ (p.bits e).2.val + 1 = (p.bits f).2.val

/-- Position in the ordered bundle, ignoring wires to other destinations. -/
def ordinal (G : Diagram F a b) (i : G.E) :=
  (Finset.univ.filter fun j => (G.source j, G.target j) = (G.source i, G.target i) ∧
    G.srcOffset j < G.srcOffset i).card

def Packets.Numbered (p : Packets G r) : Prop :=
  (∀ i, (p.bits i).2.val = ordinal G i % r) ∧
  ∀ i j, G.source i = G.source j → G.target i = G.target j →
    ((p.bits i).1 = (p.bits j).1 ↔ ordinal G i / r = ordinal G j / r)

theorem ordered_packets (G : Diagram F a b) (r : ℕ)
    (hw : ∀ v w, r ∣ Fintype.card {e // G.source e = v ∧ G.target e = w}) :
    ∃ p : Packets G r, p.Ordered ∧ p.Numbered := by
  let edge e := (G.source e, G.target e)
  let fiber q := {e // edge e = q}
  have div (q : G.V × G.V) : r ∣ Fintype.card (fiber q) := by
    obtain ⟨v, w⟩ := q
    simpa [fiber, edge, Fintype.card_subtype] using hw v w
  choose n hn using div
  let off q (e : fiber q) := G.srcOffset e.val
  have inj q : Function.Injective (off q) := fun i j he =>
    Subtype.ext (G.srcOffset_inj (congrArg Prod.fst (i.property.trans j.property.symm)) he)
  choose idx hrank hidx using fun q => ordered_index (off q) (inj q) (n q) r (by rw [hn, mul_comm])
  let E := Σ q, Fin (n q)
  let flat : (Σ q, Fin (n q) × Fin r) ≃ E × Fin r :=
    { toFun := fun p => (⟨p.1, p.2.1⟩, p.2.2)
      invFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      left_inv _ := rfl, right_inv _ := rfl }
  let p : Packets G r :=
    { E := E
      src := fun i => i.1.1
      dst := fun i => i.1.2
      bits := (Equiv.sigmaFiberEquiv edge).symm.trans ((Equiv.sigmaCongrRight idx).trans flat)
      left _ := rfl
      right _ := rfl }
  have read (q) (e) (he : edge e = q) :
      p.bits e = (⟨q, (idx q ⟨e, he⟩).1⟩, (idx q ⟨e, he⟩).2) := by subst q; rfl
  have rank (q) (e : G.E) (he : edge e = q) :
      (finProdFinEquiv (idx q ⟨e, he⟩)).val = ordinal G e := by
    rw [hrank]
    unfold ordinal
    apply Finset.card_bij (fun x _ => x.val)
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.trans he.symm, (Finset.mem_filter.mp hx).2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro x hx
      obtain ⟨_, h, ho⟩ := Finset.mem_filter.mp hx
      exact ⟨⟨x, h.trans he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩, rfl⟩
  have val (q) (e : G.E) (he : edge e = q) :
      (idx q ⟨e, he⟩).1.val = ordinal G e / r ∧ (idx q ⟨e, he⟩).2.val = ordinal G e % r := by
    rw [← rank q e he]
    have h := finProdFinEquiv.symm_apply_apply (idx q ⟨e, he⟩)
    rw [finProdFinEquiv_symm_apply] at h
    exact ⟨congrArg (fun x => x.1.val) h.symm, congrArg (fun x => x.2.val) h.symm⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · intro e f hs ht ho hm
    have eq : edge f = edge e := Prod.ext hs.symm ht.symm
    rw [read _ e rfl] at hm ⊢
    rw [read _ f eq]
    obtain ⟨he, hi⟩ := hidx (edge e) ⟨e, rfl⟩ ⟨f, eq⟩ ho hm
    exact ⟨congrArg (Sigma.mk (edge e)) he, hi⟩
  · intro e
    rw [read _ e rfl]
    exact (val _ e rfl).2
  · intro e f hs ht
    have eq : edge f = edge e := Prod.ext hs.symm ht.symm
    rw [read _ e rfl, read _ f eq, ← (val _ e rfl).1, ← (val _ f eq).1]
    exact ⟨congrArg (fun x : E => x.2.val), fun h => congrArg (Sigma.mk _) (Fin.ext h)⟩

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Sphere.Order.Hub -/

/-! # Number of bundle incidences after routing -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Classical Finset
variable {F V I : Type} [Field F] {a b : Wire} {d : ℕ}

/-- A unit width on every bundle specializes the arity estimates to degree. -/
private abbrev thin (G : Bundled F a b) : Bundled F .unit .unit where
  V := G.V
  E := G.E
  state _ := Unit
  width _ := 1
  code _ := binaryCode _ _ (by simp)
  src := G.src
  dst := G.dst
  left := Empty.elim
  right := Empty.elim
  station _ _ _ _ := 1
  locality _ _ _ _ _ _ _ _ _ _ := rfl

private theorem thin_arity (G : Bundled F a b) (v : G.V) : (thin G).arity v = G.degree v := by
  simp [Bundled.arity, Bundled.degree, thin]

namespace Fanout
variable {G : Bundled F a b} {T : Trie V d} (H : Fanout G T I)

private abbrev unitFan : Fanout (thin G) T I :=
  ⟨H.site, H.one, H.near, H.group⟩

private theorem fan_arity (v : Node G.V d) : H.route.net.degree v = H.unitFan.route.net.arity v := by
  rw [← thin_arity]
  unfold Bundled.arity
  rfl

theorem fan_degree {k : ℕ} (hk : ∀ v, G.degree v ≤ k) (v : Node G.V d) :
    H.route.net.degree v ≤ 2 * k := by
  rw [fan_arity]
  cases v with
  | inl v => rw [Routes.old_arity, thin_arity]; have := hk v; omega
  | inr v =>
    refine (H.unitFan.relay_le v).trans ?_
    rw [thin_arity]
    exact Nat.mul_le_mul_left 2 (hk _)

end Fanout
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

/-!
# Diagrams with prescribed ordered station tables

Local recipes see only the two exterior strings and two lists of bundle
words. The incidence bijections preserve bundle offsets at both ends.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open Transcript Finset Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout

variable {F : Type} {a b : Wire}

structure Drawing (G : Bundled F a b) where
  left : Side G.left G.src
  right : Side G.right G.dst
  recipe : G.V → Recipe F

namespace Drawing
variable {G : Bundled F a b} (D : Drawing G)

abbrev front (v : G.V) := D.left.panel G.width v
abbrev back (v : G.V) := D.right.panel G.width v

abbrev diagram : Diagram F a b where
  V := G.V
  E := G.Bit
  table v := (D.front v).table (D.back v) (D.recipe v)
  src := D.left.ports G.width
  dst := D.right.ports G.width

theorem source (e : G.Bit) : D.diagram.source e = G.src e.1 := D.left.owner G.width (.inr e)
theorem target (e : G.Bit) : D.diagram.target e = G.dst e.1 := D.right.owner G.width (.inr e)

theorem exterior (q : slots a ⊕ slots b) :
    Packing.portEnd D.diagram q = Sum.elim G.left G.right q := by
  cases q with
  | inl i => exact D.left.owner G.width (.inl i)
  | inr i => exact D.right.owner G.width (.inl i)

theorem arity (v : G.V) : D.diagram.arity v = G.arity v := by
  change wd (D.left.panel G.width v).wire + wd (D.right.panel G.width v).wire = _
  rw [Side.wd_panel, Side.wd_panel, Bundled.arity]
  omega

theorem count (v : G.V) : (D.front v).count + (D.back v).count = G.degree v := by
  change D.left.inner.count v + D.right.inner.count v = _
  simp only [Enum.count_eq, Fintype.card_subtype, card_filter, Bundled.degree]

theorem vertex (x : Val a) (y : Val b) (z : G.Bit → Bool) (v : G.V) :
    D.diagram.vertex x y z v =
      D.recipe v (D.left.view G.width v (bits a x) z) (D.right.view G.width v (bits b y) z) :=
  congrArg₂ (D.recipe v) (D.left.read G.width v (bits a x) z) (D.right.read G.width v (bits b y) z)

variable [Field F]

theorem eval
    (valid : ∀ x y s v, D.diagram.vertex x y (G.pack s) v = G.station v x y s)
    (invalid : ∀ x y z, z ∉ Set.range G.pack → ∃ v, D.diagram.vertex x y z v = 0) :
    D.diagram.eval = G.eval := by
  rw [← Bundled.eval_diagram]
  funext x y
  apply sum_congr rfl
  intro z _
  by_cases h : z ∈ Set.range G.pack
  · obtain ⟨s, rfl⟩ := h
    exact prod_congr rfl fun v _ => (valid x y s v).trans (G.vertex x y s v).symm
  · obtain ⟨v, hv⟩ := invalid x y z h
    exact (prod_eq_zero (mem_univ v) hv).trans (G.invalid x y z h).symm

end Drawing
end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

/-! # Consecutive blocks on both sides of each physical station -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open Transcript Finset Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout

namespace Side
variable {X Y V E : Type} {f : X → V} {g : Y → V} {u v : E → V}
  (P : Side f u) (Q : Side g v) (w : E → ℕ) (a : V) (b : Bool)

def remote : (P.panel w a).Port → Bool × Option (V × ℕ)
  | .inl _ => (b, none)
  | .inr ⟨i, j⟩ => (b, some (Q.peer w ⟨P.inner.get a i, j⟩))

theorem adjacent (i j : (P.panel w a).Port)
    (h : (P.panel w a).number i + 1 = (P.panel w a).number j)
    (he : (P.panel w a).block i = (P.panel w a).block j) :
    P.remote Q w a b j = Diagram.advance (P.remote Q w a b i) := by
  rcases i with i | ⟨i, k⟩ <;> rcases j with j | ⟨j, l⟩
  · rfl
  · simp [Panel.block] at he
  · simp [Panel.block] at he
  · have hij : i = j := Fin.ext (Nat.succ.inj he)
    subst j
    rw [Panel.number_inner, Panel.number_inner] at h
    have hl : k.val + 1 = l.val := by dsimp only at h; omega
    obtain ⟨s, hs⟩ := Q.peer_offset w (P.inner.get a i)
    unfold remote
    simp only [hs, Diagram.advance, Option.map_some, Nat.add_assoc, hl]

end Side

namespace Drawing
variable {F : Type} {a b : Wire} {G : Bundled F a b} (D : Drawing G) (v : G.V)

private abbrev Both := (D.front v).Port ⊕ (D.back v).Port

private def place : D.Both v ≃ Fin (D.diagram.arity v) :=
  ((D.front v).port.symm.sumCongr (D.back v).port.symm).trans
    (positions (.pair (D.front v).wire (D.back v).wire))

private theorem left_val (i : (D.front v).Port) :
    (D.place v (.inl i)).val = (D.front v).number i := rfl

private theorem right_val (i : (D.back v).Port) :
    (D.place v (.inr i)).val = wd (D.front v).wire + (D.back v).number i := rfl

private theorem left_peer (i : (D.front v).Port) :
    D.diagram.peer v (D.place v (.inl i)) = D.left.remote D.right G.width v false i := by
  let e := positions (.pair (D.front v).wire (D.back v).wire)
  change D.diagram.portPeer v (e.symm (e (.inl ((D.front v).port.symm i)))) = _
  rw [Equiv.symm_apply_apply]
  change (false, (D.left.ports G.width ⟨v, (D.front v).port.symm i⟩).elim (fun _ => none)
    (fun j => some (D.right.peer G.width j))) = _
  rcases i with i | ⟨i, k⟩
  · rw [D.left.ports_ext G.width v i]; rfl
  · rw [D.left.ports_inner G.width v i k]; rfl

private theorem right_peer (i : (D.back v).Port) :
    D.diagram.peer v (D.place v (.inr i)) = D.right.remote D.left G.width v true i := by
  let e := positions (.pair (D.front v).wire (D.back v).wire)
  change D.diagram.portPeer v (e.symm (e (.inr ((D.back v).port.symm i)))) = _
  rw [Equiv.symm_apply_apply]
  change (true, (D.right.ports G.width ⟨v, (D.back v).port.symm i⟩).elim (fun _ => none)
    (fun j => some (D.left.peer G.width j))) = _
  rcases i with i | ⟨i, k⟩
  · rw [D.right.ports_ext G.width v i]; rfl
  · rw [D.right.ports_inner G.width v i k]; rfl

private def block : D.Both v → ℕ
  | .inl i => (D.front v).block i
  | .inr i => (D.front v).count + 1 + (D.back v).block i

private theorem block_lt (i : D.Both v) : D.block v i < G.degree v + 2 := by
  have hc := D.count v
  have ef : (D.front v).count = D.left.inner.count v := rfl
  cases i with
  | inl i => have := (D.front v).block_le i; unfold block; dsimp only; omega
  | inr i => have := (D.back v).block_le i; unfold block; dsimp only; omega

private theorem block_mono (i j : D.Both v) (h : (D.place v i).val ≤ (D.place v j).val) :
    D.block v i ≤ D.block v j := by
  have ef : (D.front v).count = D.left.inner.count v := rfl
  rcases i with i | i <;> rcases j with j | j
  all_goals simp only [left_val, right_val] at h
  all_goals simp only [block]
  · exact (D.front v).monotone i j h
  · have := (D.front v).block_le i; omega
  · have : (D.front v).number j < wd (D.front v).wire := Fin.isLt _
    omega
  · exact Nat.add_le_add_left ((D.back v).monotone i j (by omega)) _

private theorem block_next (i j : D.Both v)
    (h : (D.place v i).val + 1 = (D.place v j).val) (he : D.block v i = D.block v j) :
    D.diagram.peer v (D.place v j) = Diagram.advance (D.diagram.peer v (D.place v i)) := by
  have ef : (D.front v).count = D.left.inner.count v := rfl
  rcases i with i | i <;> rcases j with j | j
  all_goals simp only [block] at he
  · rw [left_peer, left_peer]
    exact D.left.adjacent D.right _ _ _ i j h he
  · have := (D.front v).block_le i; omega
  · have := (D.front v).block_le j; omega
  · rw [right_peer, right_peer]
    rw [right_val, right_val] at h
    apply D.right.adjacent D.left
    · exact Nat.add_left_cancel (by rwa [Nat.add_assoc] at h)
    · exact Nat.add_left_cancel he

theorem order {R : ℕ} (hR : ∀ v, G.degree v + 2 ≤ R) : D.diagram.PortOrder R := by
  intro v
  let block (i : Fin (D.diagram.arity v)) : Fin R :=
    ⟨D.block v ((D.place v).symm i), (D.block_lt v _).trans_le (hR v)⟩
  refine ⟨block, ?_, ?_⟩
  · intro i j h
    apply D.block_mono
    simpa only [Equiv.apply_symm_apply] using (show i.val ≤ j.val from h)
  · intro i j h he
    obtain ⟨i, rfl⟩ := (D.place v).surjective i
    obtain ⟨j, rfl⟩ := (D.place v).surjective j
    exact D.block_next v i j h (by simpa [block] using congrArg Fin.val he)

end Drawing
end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

/-! # Decoding a bundle with its own finite alphabet -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout

abbrev Decoder (α : Type) := List Bool → Option α

variable {α β : Type}

def decode (X : Type) (n : ℕ) (c : X ↪ (Fin n → Bool)) (tag : X → α) : Decoder α :=
  Function.extend (fun x => List.ofFn (c x)) (fun x => some (tag x)) (fun _ => none)

variable {X : Type} {n : ℕ} (c : X ↪ (Fin n → Bool)) (tag : X → α)

theorem decode_good (x : X) : decode X n c tag (List.ofFn (c x)) = some (tag x) :=
  Function.Injective.extend_apply
    (show Function.Injective (fun x => List.ofFn (c x)) from List.ofFn_injective.comp c.injective) _ _ x

theorem decode_none (x : List Bool) (h : ¬ ∃ j, List.ofFn (c j) = x) :
    decode X n c tag x = none := by simp [decode, Function.extend, h]

def Decoder.map (f : α → β) (D : Decoder α) : Decoder β := fun x => (D x).map f

theorem decode_comp (f : α → β) : decode X n c (f ∘ tag) = (decode X n c tag).map f := by
  funext x
  by_cases h : ∃ j, List.ofFn (c j) = x
  · obtain ⟨j, rfl⟩ := h
    simp [Decoder.map, decode_good]
  · simp [Decoder.map, decode_none _ _ _ h]

def padBits (u n : ℕ) (x : Fin n → Bool) : Fin (Diagram.padWidth u n) → Bool :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else false

theorem padBits_injective (u n : ℕ) : Function.Injective (padBits u n) := by
  intro x y h
  funext i
  simpa [padBits] using congrFun h (Fin.castLE (Diagram.le_padWidth u n) i)

def Decoder.pad (u n : ℕ) (D : Decoder α) : Decoder α :=
  Function.extend (fun x => List.ofFn (padBits u n x)) (fun x => D (List.ofFn x)) (fun _ => none)

theorem decode_pad {F : Type} {a b : Wire} (G : Bundled F a b) (e : G.E) (u : ℕ)
    (tag : G.state e → α) :
    decode _ _ ((G.pad u).code e) tag = Decoder.pad u (G.width e) (decode _ _ (G.code e) tag) := by
  let w := G.width e
  have hp (s : G.state e) : (G.pad u).code e s = padBits u w (G.code e s) := rfl
  have hi : Function.Injective (fun z => List.ofFn (padBits u w z)) :=
    List.ofFn_injective.comp (padBits_injective u w)
  funext x
  by_cases h : ∃ z, List.ofFn (padBits u w z) = x
  · obtain ⟨z, rfl⟩ := h
    rw [Decoder.pad, hi.extend_apply]
    by_cases hz : ∃ s, G.code e s = z
    · obtain ⟨s, rfl⟩ := hz
      rw [← hp, decode_good, decode_good]
    · rw [decode_none, decode_none]
      · rintro ⟨s, hs⟩; exact hz ⟨s, List.ofFn_injective hs⟩
      · rintro ⟨s, hs⟩; exact hz ⟨s, hi hs⟩
  · rw [decode_none _ _ _ (fun ⟨s, hs⟩ => h ⟨G.code e s, hs⟩)]
    simp [Decoder.pad, Function.extend, show ¬ ∃ z, List.ofFn (padBits u (G.width e) z) = x from h]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

/-!
# Local scripts

A script supplies the exterior order, a list of incident operands and
an operation on their decoded symbols. The rendered recipe names
operands by local bundle offsets only. Every source checks its own
bundle words, including those omitted by the operation.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open Classical Finset OAI.LinearAlgebra.MatrixExponent.Sphere.Layout

abbrev Program (F α : Type) := List Bool → List Bool → List α → F
abbrev Call (α : Type) := Bool × ℕ × Decoder α

variable {F α V X : Type} {a b : Wire} {G : Bundled F a b}

structure Exterior (f : X → V) where
  ports : V → List X
  nodup : ∀ v, (ports v).Nodup
  mem : ∀ v i, i ∈ ports v ↔ f i = v

variable {f : X → V}

def Exterior.enum (B : Exterior f) : Enum f where
  count v := (B.ports v).length
  elem v := (List.Nodup.getEquiv _ (B.nodup v)).trans (Equiv.subtypeEquivRight (B.mem v))

theorem Exterior.values (B : Exterior f) (v : V) (x : X → Bool) :
    List.ofFn (fun i => x (B.enum.get v i)) = (B.ports v).map x := by
  change List.ofFn (x ∘ (B.ports v).get) = _
  rw [← List.map_ofFn, List.ofFn_get]

structure Script (G : Bundled F a b) (α : Type) where
  left : Exterior G.left
  right : Exterior G.right
  tag : ∀ e, G.state e ↪ α
  program : G.V → Program F α
  reads : G.V → List G.E
  incident : ∀ v e, e ∈ reads v → G.src e = v ∨ G.dst e = v
  run : ∀ v x y z, G.station v x y z =
    program v ((left.ports v).map (bits a x)) ((right.ports v).map (bits b y))
      ((reads v).map fun e => tag e (z e))

def Call.read (t : Call α) (x y : View) : Option α :=
  t.2.2 (((if t.1 then y else x).2[t.2.1]?).getD [])

def render [Zero F] (f : Program F α) (reads checks : List (Call α)) : Recipe F :=
  fun x y => if ∀ c ∈ checks ++ reads, c.read x y ≠ none then
    f x.1 y.1 (reads.filterMap (fun c => c.read x y)) else 0

namespace Script
variable (p : Script G α)

abbrev source : Side G.left G.src := ⟨p.left.enum, Enum.any G.src⟩
abbrev target : Side G.right G.dst := ⟨p.right.enum, Enum.any G.dst⟩

def signal (e : G.E) := decode _ _ (G.code e) (p.tag e)

def call (v : G.V) (e : G.E) : Call α :=
  if G.src e = v then (false, (p.source.inner.index e).val, p.signal e)
  else (true, (p.target.inner.index e).val, p.signal e)

def checks (v : G.V) := (univ.filter fun e => G.src e = v).toList

abbrev drawing [Field F] : Drawing G where
  left := p.source
  right := p.target
  recipe v := render (p.program v) ((p.reads v).map (p.call v))
    ((checks (G := G) v).map (p.call v))

theorem read_side {X E V : Type} {l : X → V} {f : E → V} (S : Side l f)
    (w : E → ℕ) (x : X → Bool) (s : Side.Bit w → Bool) (e : E) :
    (((S.view w (f e) x s).2[(S.inner.index e).val]?).getD []) =
      List.ofFn (fun i => s ⟨e, i⟩) := by
  let q (e : E) := List.ofFn (fun i => s ⟨e, i⟩)
  change ((List.ofFn (fun j => q (S.inner.get (f e) j)))[(S.inner.index e).val]?).getD [] = q e
  simp

theorem read_call (v : G.V) (e : G.E) (h : G.src e = v ∨ G.dst e = v)
    (x : Val a) (y : Val b) (z : G.Bit → Bool) :
    (p.call v e).read (p.source.view G.width v (bits a x) z) (p.target.view G.width v (bits b y) z) =
      p.signal e (List.ofFn fun i => z ⟨e, i⟩) := by
  by_cases hs : G.src e = v
  · subst v
    simp only [call, ite_true, Call.read, Bool.false_eq_true, ite_false]
    rw [read_side]
  · have he := h.resolve_left hs
    subst v
    simp only [call, if_neg hs, Call.read, ite_true]
    rw [read_side]

variable [Field F]

private theorem valid (x : Val a) (y : Val b) (s : G.State) (v : G.V) :
    p.drawing.diagram.vertex x y (G.pack s) v = G.station v x y s := by
  rw [Drawing.vertex, p.run]
  let l := p.source.view G.width v (bits a x) (G.pack s)
  let r := p.target.view G.width v (bits b y) (G.pack s)
  have h (e : G.E) (he : G.src e = v ∨ G.dst e = v) :
      (p.call v e).read l r = some (p.tag e (s e)) :=
    (p.read_call v e he _ _ _).trans (decode_good (G.code e) (p.tag e) (s e))
  have hv : ∀ c ∈ (checks (G := G) v).map (p.call v), c.read l r ≠ none := by
    simp only [List.forall_mem_map, checks, mem_toList, mem_filter, mem_univ, true_and]
    intro e he
    rw [h e (.inl he)]
    exact Option.some_ne_none _
  have hr (es : List G.E) (hs : es ⊆ p.reads v) :
      (es.map (p.call v)).filterMap (fun c => c.read l r) = es.map (fun e => p.tag e (s e)) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.map_cons, List.filterMap_cons, h e (p.incident _ _ (hs (by simp)))]
      exact congrArg _ (ih (fun _ ht => hs (List.mem_cons_of_mem _ ht)))
  change render _ _ _ l r = _
  have ha : ∀ c ∈ (p.reads v).map (p.call v), c.read l r ≠ none := by
    rw [List.forall_mem_map]
    intro e he
    rw [h e (p.incident _ _ he)]
    exact Option.some_ne_none _
  rw [render, if_pos (List.forall_mem_append.mpr ⟨hv, ha⟩), hr _ (fun _ he => he)]
  exact congrArg₂ (fun a b => p.program v a b _) (p.left.values _ _) (p.right.values _ _)

private theorem invalid (x : Val a) (y : Val b) (z : G.Bit → Bool) (h : z ∉ Set.range G.pack) :
    ∃ v, p.drawing.diagram.vertex x y z v = 0 := by
  have he : ∃ e, ¬ ∃ t, List.ofFn (G.code e t) = List.ofFn (fun i => z ⟨e, i⟩) := by
    by_contra! hh
    choose s hs using hh
    exact h ⟨s, funext fun j => congrFun (List.ofFn_injective (hs j.1)) j.2⟩
  obtain ⟨e, he⟩ := he
  refine ⟨G.src e, ?_⟩
  rw [Drawing.vertex]
  apply if_neg
  intro h'
  have hx := h' (p.call (G.src e) e) (List.mem_append_left _ (List.mem_map_of_mem (by simp [checks])))
  exact hx ((p.read_call (G.src e) e (.inl rfl) _ _ _).trans (decode_none _ _ _ he))

theorem eval : p.drawing.diagram.eval = G.eval := p.drawing.eval p.valid p.invalid

end Script
end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

/-!
# Counting physical table names

Boundedly many whole records are selected from finite dictionaries.
The exponent depends on the number of bundles read, never on their bit
width. The bound is uniform over all global station and edge names.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open Finset Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout

variable {α F : Type}

def strings (s : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => insert [] ((s ×ˢ strings s n).image fun p => p.1 :: p.2)

theorem mem_strings (s : Finset α) (n : ℕ) (l : List α)
    (hl : l.length ≤ n) (h : ∀ x ∈ l, x ∈ s) : l ∈ strings s n := by
  induction n generalizing l with
  | zero => simp [strings, List.length_eq_zero_iff.mp (by omega : l.length = 0)]
  | succ n ih =>
    cases l with
    | nil => exact mem_insert_self _ _
    | cons x l =>
      apply mem_insert_of_mem
      refine mem_image.mpr ⟨(x, l), mem_product.mpr ⟨h x (by simp), ?_⟩, rfl⟩
      exact ih _ (Nat.succ_le_succ_iff.mp hl) (fun y hy => h _ (List.mem_cons_of_mem _ hy))

theorem card_strings (s : Finset α) (n : ℕ) : (strings s n).card ≤ (s.card + 1) ^ n := by
  induction n with
  | zero => simp [strings]
  | succ n ih =>
    refine (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le _).trans ?_)
    rw [card_product, pow_succ', add_mul, one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.one_le_pow _ _ (by omega))

def Panel.ofList (e : ℕ) (xs : List ℕ) : Panel := ⟨e, xs.length, xs.get⟩

private theorem panel_roundtrip (p : Panel) : Panel.ofList p.ext (List.ofFn p.width) = p := by
  cases p with
  | mk e n f =>
    simp only [Panel.ofList, Panel.mk.injEq, true_and, List.length_ofFn]
    exact Function.hfunext (by simp) (fun i j h => by simp [Fin.val_eq_val_of_heq h])

def panels (k u : ℕ) : Finset Panel :=
  ((range (u + 1)) ×ˢ strings (range (u + 1)) k).image fun p => Panel.ofList p.1 p.2

theorem panel_mem (p : Panel) {k u : ℕ} (hk : p.count ≤ k) (hu : wd p.wire ≤ u) :
    p ∈ panels k u := by
  rw [Panel.wd_wire] at hu
  refine mem_image.mpr ⟨(p.ext, List.ofFn p.width), mem_product.mpr ⟨mem_range.mpr (by omega),
    mem_strings _ _ _ (by simpa using hk) ?_⟩, panel_roundtrip p⟩
  rintro _ hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  have h : p.width i ≤ p.size := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact mem_range.mpr (by omega)

theorem panel_count (k u : ℕ) : (panels k u).card ≤ (u + 1) * (u + 2) ^ k := by
  refine card_image_le.trans ?_
  rw [card_product, card_range]
  exact Nat.mul_le_mul_left _ (by simpa only [card_range] using card_strings (range (u + 1)) k)

def calls (d : Finset (Decoder α)) (k : ℕ) : Finset (Call α) :=
  univ ×ˢ (range k ×ˢ d)

def menu [Zero F] (ops : Finset (Program F α)) (dec : Finset (Decoder α)) (k u : ℕ) : Finset (Table F) :=
  let side := panels k u
  let args := strings (calls dec k) k
  ((side ×ˢ side) ×ˢ (ops ×ˢ (args ×ˢ args))).image fun s =>
    s.1.1.table s.1.2 (render s.2.1 s.2.2.1 s.2.2.2)

theorem menu_count [Zero F] (ops : Finset (Program F α)) (dec : Finset (Decoder α)) (k u : ℕ) :
    (menu ops dec k u).card ≤ ((u + 1) * (u + 2) ^ k) ^ 2 * ops.card * ((2 * k * dec.card + 1) ^ k) ^ 2 := by
  have ha : (strings (calls dec k) k).card ≤ (2 * k * dec.card + 1) ^ k := by
    simpa [calls, mul_assoc] using card_strings (calls dec k) k
  refine card_image_le.trans ?_
  rw [card_product, card_product, card_product, card_product, ← pow_two, ← pow_two, ← mul_assoc]
  gcongr
  exact panel_count _ _

namespace Script
variable [Field F] {a b : Wire} {G : Bundled F a b} (s : Script G α)
  (ops : Finset (Program F α)) (dec : Finset (Decoder α)) (k u : ℕ)

theorem menu_mem (ho : ∀ v, s.program v ∈ ops) (hc : ∀ e, s.signal e ∈ dec)
    (hw : ∀ v, G.arity v ≤ u) (hv : ∀ v, G.degree v ≤ k) (hr : ∀ v, (s.reads v).length ≤ k)
    (v : G.V) : s.drawing.diagram.table v ∈ menu ops dec k u := by
  let L := s.drawing.front v
  let R := s.drawing.back v
  have hdeg : L.count + R.count ≤ k := (s.drawing.count v).trans_le (hv v)
  have hwidth : wd L.wire + wd R.wire ≤ u := (s.drawing.arity v).trans_le (hw v)
  have hm (e : G.E) (he : G.src e = v ∨ G.dst e = v) : s.call v e ∈ calls dec k := by
    unfold call calls
    split_ifs with h
    · have h' : (s.source.inner.index e).val < L.count := by
        change _ < s.source.inner.count v
        rw [← h]
        exact Fin.isLt _
      exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_range.mpr (h'.trans_le (show L.count ≤ k by omega)), hc e⟩⟩
    · have h' : (s.target.inner.index e).val < R.count := by
        change _ < s.target.inner.count v
        rw [← he.resolve_left h]
        exact Fin.isLt _
      exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_range.mpr (h'.trans_le (show R.count ≤ k by omega)), hc e⟩⟩
  have hl (l : List G.E) (hn : l.length ≤ k) (hi : ∀ e ∈ l, G.src e = v ∨ G.dst e = v) :
      l.map (s.call v) ∈ strings (calls dec k) k := by
    refine mem_strings _ _ _ (by simpa using hn) ?_
    rintro _ h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact hm e (hi e he)
  let c := checks (G := G) v
  have hn : c.length ≤ k := by
    have : c.length = L.count := by
      change (univ.filter fun e => G.src e = v).toList.length = s.source.inner.count v
      rw [Enum.count_eq, Fintype.card_subtype, length_toList]
    omega
  refine mem_image.mpr ⟨((L, R), s.program v, (s.reads v).map (s.call v), c.map (s.call v)), ?_, rfl⟩
  simp only [mem_product]
  refine ⟨⟨panel_mem _ (by omega) (by omega), panel_mem _ (by omega) (by omega)⟩,
    ho v, hl _ (hr v) (s.incident v), hl _ hn ?_⟩
  simp only [c, checks, mem_toList, mem_filter, mem_univ, true_and]
  exact fun _ h => .inl h

end Script
end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

/-! # One equality program suffices for all relay and hub tables -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Finset

variable {F α V E X Y : Type} {a b : Wire} {G : Bundled F a b}

def Exterior.lift {f : X → V} (P : Exterior f) (Y : Type) :
    Exterior (Sum.inl ∘ f : X → V ⊕ Y) where
  ports := Sum.elim P.ports (fun _ => [])
  nodup := by rintro (v|v); exact P.nodup v; simp
  mem := by rintro (v|v) i <;> simp [P.mem]

def pairs (l : List (E × E)) : List E := l.flatMap (fun p => [p.1, p.2])

theorem length_pairs (l : List (E × E)) : (pairs l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih => change (p.1 :: p.2 :: pairs l).length = _; simp [ih]; omega

theorem pairs_forall (l : List (E × E)) (p : E → Prop) :
    (∀ e ∈ pairs l, p e) ↔ ∀ t ∈ l, p t.1 ∧ p t.2 := by
  simp [pairs]
  grind

def equalPairs : List α → Prop
  | [] => True
  | [_] => False
  | x :: y :: l => x = y ∧ equalPairs l

def checkPairs [Field F] : Program F α := fun _ _ l => if equalPairs l then 1 else 0

theorem checkPairs_eq [Field F] (f : E → α) (l : List (E × E)) (x y : List Bool) :
    checkPairs x y ((pairs l).map f) = if ∀ p ∈ l, f p.1 = f p.2 then (1 : F) else 0 := by
  have h : equalPairs ((pairs l).map f) ↔ ∀ p ∈ l, f p.1 = f p.2 := by
    induction l with
    | nil => simp [pairs, equalPairs]
    | cons p l ih =>
      change (f p.1 = f p.2 ∧ equalPairs ((pairs l).map f)) ↔ _
      rw [List.forall_mem_cons, ih]
  simp only [checkPairs, h]

namespace Script
variable (p : Script G α)

abbrev pad (u : ℕ) : Script (G.pad u) α :=
  ⟨p.left, p.right, p.tag, p.program, p.reads, p.incident, p.run⟩

theorem signal_pad (u : ℕ) (e : G.E) :
    (p.pad u).signal e = Decoder.pad u (G.width e) (p.signal e) := decode_pad _ _ _ _

variable (R : Routes G Y)

def endpoint (v : G.V) (e : G.E) : R.Hop :=
  if G.src e = v then ⟨e, 0⟩ else ⟨e, Fin.last _⟩

private theorem endpoint_incident (v : G.V) (e : G.E) (he : G.src e = v ∨ G.dst e = v) :
    R.src (endpoint R v e) = .inl v ∨ R.dst (endpoint R v e) = .inl v := by
  unfold endpoint
  split_ifs with h
  · exact .inl (by simp [Routes.src, h])
  · exact .inr (by simp [Routes.dst, he.resolve_left h])

private def routeTag (i : R.Hop) := p.tag i.1

private theorem endpoint_tag (v : G.V) (s : R.Data) (e : G.E) :
    p.routeTag R (endpoint R v e) (s (endpoint R v e)) = p.tag e (R.read v s e) := by
  unfold Routes.read
  by_cases h : G.src e = v
  · rw [if_pos h, show endpoint R v e = ⟨e, 0⟩ from if_pos h]
    rfl
  · rw [if_neg h, show endpoint R v e = ⟨e, Fin.last _⟩ from if_neg h]
    rfl

abbrev Visit := Σ e, Fin (R.length e)
def visits (v : Y) := univ.filter (fun i : Visit R => R.via i.1 i.2 = v)
def ends (i : Visit R) : R.Hop × R.Hop := (⟨i.1, i.2.castSucc⟩, ⟨i.1, i.2.succ⟩)
def matched (v : Y) := (visits R v).toList.map (ends R)

variable [Field F] [Fintype Y]

abbrev route : Script R.net α where
  left := p.left.lift Y
  right := p.right.lift Y
  tag := p.routeTag R
  program := Sum.elim p.program (fun _ => checkPairs)
  reads := Sum.elim (fun v => (p.reads v).map (endpoint R v)) (fun v => pairs (matched R v))
  incident := by
    rintro (v|v) e he
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
      exact endpoint_incident R v i (p.incident v i hi)
    · have h : ∀ e ∈ pairs (matched R v), R.src e = .inr v ∨ R.dst e = .inr v := by
        rw [pairs_forall]
        rintro _ hs
        obtain ⟨⟨i, j⟩, hi, rfl⟩ := List.mem_map.mp hs
        have hj := (mem_filter.mp (mem_toList.mp hi)).2
        exact ⟨.inr (by simp [ends, Routes.dst, hj]), .inl (by simp [ends, Routes.src, hj])⟩
      exact h e he
  run := by
    rintro (v|v) x y z
    · change G.station v x y (R.read v z) =
        p.program v _ _ (((p.reads v).map (endpoint R v)).map (fun e => p.routeTag R e (z e)))
      rw [p.run, List.map_map]
      simp only [Function.comp_def, endpoint_tag]
      rfl
    · change (if R.Valid v z then 1 else 0) =
        checkPairs [] [] ((pairs (matched R v)).map (fun e => p.routeTag R e (z e)))
      rw [checkPairs_eq]
      have he : (∀ i ∈ matched R v,
          p.routeTag R i.1 (z i.1) = p.routeTag R i.2 (z i.2)) ↔ R.Valid v z := by
        simp only [matched, List.forall_mem_map, mem_toList, visits, mem_filter, mem_univ, true_and,
          ends, routeTag, Routes.Valid, Sigma.forall]
        constructor
        · exact fun h e j hj => (p.tag e).injective (h e j hj)
        · exact fun h e j hj => congrArg (p.tag e) (h e j hj)
      simp only [he]

private theorem visit_count (v : Y) : (visits R v).card ≤ R.net.degree (.inr v) := by
  unfold visits Bundled.degree
  refine le_trans ?_ (Nat.le_add_right _ _)
  rw [card_filter, Fintype.sum_sigma, Fintype.sum_sigma]
  apply sum_le_sum
  intro e _
  rw [Fin.sum_univ_succ]
  simp [Routes.src]

theorem length_route (v : Y) : ((p.route R).reads (.inr v)).length ≤ 2 * R.net.degree (.inr v) := by
  change (pairs (matched R v)).length ≤ _
  rw [length_pairs, matched, List.length_map, length_toList]
  exact Nat.mul_le_mul_left _ (visit_count R v)

end Script
end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

/-! A station reads a list of ordinary keys; repeated reads are allowed. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Surface.Stage

variable {F U X E V K : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}

structure Rules (S : Sharing C a b Y) where
  left : Exterior S.left
  right : Exterior S.right
  tag : ∀ k, Y.state k ↪ Symbol (M * t)
  label : Place C → Label F (M * r) (M * t)
  reads : Place C → List K
  seen : ∀ i k, k ∈ reads i → k ∈ S.reads i
  run : ∀ i x y s a' b', (item C i).table (S.param x y s) a' b' =
    label i ((left.ports i).map (bits a x)) ((right.ports i).map (bits b y))
      ((reads i).map fun k => tag k (s k)) a'.val b'.val

namespace Rules
variable {S : Sharing C a b Y} (L : Rules S)
def signal (k : K) := decode _ _ (Y.code k) (L.tag k)
end Rules

end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

/-! An ordinary hub compares each visible key with its local storage copy. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Finset Classical

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  (S : Sharing C a b Y) (v : V)

def contacts : Finset S.Edge :=
  univ.filter fun e => e.1 ∈ S.seen v ∧ (S.source e = .inr (.inl v) ∨ S.target e = .inr (.inl v))

def mates (i : ↥(contacts S v)) : S.Edge × S.Edge :=
  (i.val, ⟨i.val.1, .inl ⟨v, (mem_filter.mp i.property).2.1⟩⟩)

def hubReads : List S.Edge := pairs ((contacts S v).attach.toList.map (mates S v))

omit [Field F] in
theorem hub_meets : ∀ e ∈ hubReads S v, S.source e = .inr (.inl v) ∨ S.target e = .inr (.inl v) := by
  unfold hubReads
  rw [pairs_forall]
  rintro _ he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  exact ⟨(mem_filter.mp i.property).2.2, .inl rfl⟩

theorem hub_eval {α : Type} (tag : ∀ k, Y.state k ↪ α) (z : S.State) (x y : List Bool) :
    checkPairs x y ((hubReads S v).map (fun e => tag e.1 (z e))) =
      if S.checks (.inr (.inl v)) z then (1 : F) else 0 := by
  rw [hubReads, checkPairs_eq]
  simp only [List.forall_mem_map, mem_toList, mem_attach, true_implies]
  congr 1
  apply propext
  constructor
  · intro h k j hj e he
    have hj' : v = j.val := Sum.inl.inj (Sum.inr.inj hj)
    subst v
    let i : ↥(contacts S j.val) := ⟨⟨k, e⟩, mem_filter.mpr ⟨mem_univ _, j.property, he⟩⟩
    exact (tag k).injective (h i)
  · intro h i
    obtain ⟨_, hs, he⟩ := mem_filter.mp i.property
    exact congrArg (tag i.val.1) (h _ ⟨v, hs⟩ rfl i.val.2 he)

theorem length_hubReads : (hubReads S v).length ≤ 2 * S.base.degree (.inr (.inl v)) := by
  rw [hubReads, length_pairs, List.length_map, length_toList, card_attach]
  apply Nat.mul_le_mul_left
  simp only [contacts, card_filter, Bundled.degree, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split_ifs <;> grind

end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

/-! Local operations for reassembling chunk states and evaluating sphere forms. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Surface.Stage Classical

inductive Signal (M r t : ℕ) where
  | key : Symbol (M * t) → Signal M r t
  | front : Wedge r → Signal M r t
  | back : Wedge t → Signal M r t

variable {M r t : ℕ}

abbrev Args (M r t : ℕ) := List (Symbol (M * t)) × (Fin M → Wedge r) × (Fin M → Wedge t)

def symbols (u : Args M r t) : List (Signal M r t) :=
  u.1.map .key ++ List.ofFn (fun j => .front (u.2.1 j)) ++ List.ofFn (fun j => .back (u.2.2 j))

private theorem symbols_injective : Function.Injective (symbols (M := M) (r := r) (t := t)) := by
  rintro ⟨x, a, b⟩ ⟨x', a', b'⟩ h
  unfold symbols at h
  have hl := congrArg List.length h
  simp only [List.length_append, List.length_ofFn, List.length_map] at hl
  obtain ⟨h, hb⟩ := List.append_inj h (by simp only [List.length_append, List.length_ofFn, List.length_map]; omega)
  obtain ⟨hx, ha⟩ := List.append_inj h (by simp only [List.length_map]; omega)
  have hx' := Function.Injective.list_map (fun _ _ he => Signal.key.inj he) hx
  have ha' : a = a' := funext fun i => Signal.front.inj (congrFun (List.ofFn_injective ha) i)
  have hb' : b = b' := funext fun i => Signal.back.inj (congrFun (List.ofFn_injective hb) i)
  exact Prod.ext hx' (Prod.ext ha' hb')

variable {F : Type} [Field F]

def load (f : Label F (M * r) (M * t)) : Program F (Signal M r t) :=
  fun x y => Function.extend symbols
    (fun u => f x y u.1 (Chunk.join u.2.1) (Chunk.join u.2.2)) (fun _ => 0)

theorem load_symbols (f : Label F (M * r) (M * t)) (x y : List Bool) (u : Args M r t) :
    load f x y (symbols u) = f x y u.1 (Chunk.join u.2.1) (Chunk.join u.2.2) :=
  symbols_injective.extend_apply _ _ u

def Signal.first : Signal M r t → Wedge r
  | .front a => a
  | _ => ⟨[], by simp⟩

def Signal.second : Signal M r t → Wedge t
  | .back a => a
  | _ => ⟨[], by simp⟩

def chamber {α : Type} (g : α → Wedge r) (z : List F) : Program F α :=
  fun _ _ u => wick fieldKernel (z.zipWith (fun v s => Surface.modes v (g s)) u).flatten

theorem chamber_eval {α I : Type} (g : α → Wedge r) (h : I → α) (z : I → F)
    (l : List I) (x y : List Bool) :
    chamber g (l.map z) x y (l.map h) = Layout.read z (g ∘ h) l := by
  unfold chamber Layout.read
  congr 1
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, List.flatten_cons, List.flatMap_cons, ih,
      Function.comp_apply]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Order
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Pins -/

/-!
# One selector word per global profile

Each independent shape is written once. Its coordinates sum to the
specified energy. Empty seats have energy zero, which forces zero padding.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical Finset Transcript Coloring

abbrev Digits (M z : ℕ) := Fin M → B z

def tally {M z : ℕ} (p : Digits M z) := ∑ i, (p i).val

namespace Pick
variable {M z : ℕ} {J X : Type} (seat : J ↪ X) (cost : J → ℕ)

def target := Function.extend seat cost (fun _ => 0)

def accepts (p : X → Digits M z) := ∀ x, tally (p x) = target seat cost x

variable (h : ∀ i, cost i < 2 ^ z)

def write (w : Layout.Shapes M cost) : X → Digits M z :=
  Function.extend seat (fun i j => ⟨((w i).val j).val,
    (Nat.le_of_lt_succ ((w i).val j).isLt).trans_lt (h i)⟩) (fun _ _ => 0)

theorem write_at (w : Layout.Shapes M cost) (i : J) (j : Fin M) :
    (write seat cost h w (seat i) j).val = ((w i).val j).val := by
  unfold write
  rw [seat.injective.extend_apply]

theorem accepts_write (w : Layout.Shapes M cost) : accepts seat cost (write seat cost h w) := by
  intro x
  by_cases hx : ∃ j, seat j = x
  · obtain ⟨j, rfl⟩ := hx
    unfold target tally
    rw [seat.injective.extend_apply]
    simp only [write_at]
    exact (w j).property
  · simp [write, target, Function.extend, hx, tally]

def read (p : X → Digits M z) (hp : accepts seat cost p) : Layout.Shapes M cost :=
  fun i =>
    have he : tally (p (seat i)) = cost i := (hp _).trans (seat.injective.extend_apply _ _ i)
    ⟨fun j => ⟨(p (seat i) j).val, Nat.lt_succ_of_le ((single_le_sum
      (fun k _ => Nat.zero_le (p (seat i) k).val) (mem_univ j)).trans_eq he)⟩, he⟩

theorem write_read (p : X → Digits M z) (hp : accepts seat cost p) :
    write seat cost h (read seat cost p hp) = p := by
  funext x j
  by_cases hx : ∃ k, seat k = x
  · obtain ⟨k, rfl⟩ := hx
    exact Fin.ext (write_at _ _ _ _ _ _)
  · have he : tally (p x) = 0 := (hp _).trans (Function.extend_apply' _ _ _ hx)
    have hj : (p x j).val ≤ tally (p x) := single_le_sum (fun i _ => Nat.zero_le (p x i).val) (mem_univ j)
    have hz : p x j = 0 := Fin.ext (by change (p x j).val = 0; omega)
    simp [write, Function.extend, hx, hz]

def selector : Selector (Layout.Shapes M cost) (X → Digits M z) where
  write := write seat cost h
  read p := if hp : accepts seat cost p then some (read seat cost p hp) else none
  valid p w := by
    constructor
    · split_ifs with hp
      · intro e; rw [← Option.some.inj e, write_read]
      · simp
    · rintro rfl
      rw [dif_pos (accepts_write _ _ _ _), Option.some.injEq]
      funext i
      apply Subtype.ext
      funext j
      exact Fin.ext (write_at _ _ _ _ _ _)

end Pick
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-!
# Reading station data without ambient wire names

Operand order determines the raw argument list. The bundle numbering
internal to the diagram need not be observed by a local processor.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Order.Script
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Transcript Finset

variable {F α : Type} [Field F] {a b : Wire} {G : Bundled F a b}
  (p : Script G α) (v : G.V)

def localValue (x y : List Bool) (f : G.E → Option α) : F :=
  if (∀ e, G.src e = v → f e ≠ none) ∧ (∀ e ∈ p.reads v, f e ≠ none) then
    p.program v x y ((p.reads v).filterMap f) else 0

theorem recipe_eq (x y : View) (f : G.E → Option α)
    (h : ∀ e, G.src e = v ∨ G.dst e = v → (p.call v e).read x y = f e) :
    p.drawing.recipe v x y = p.localValue v x.1 y.1 f := by
  let q := p.call v
  have ag (es : List G.E) (he : ∀ e ∈ es, G.src e = v ∨ G.dst e = v) :
      (∀ c ∈ es.map q, c.read x y ≠ none) ↔ ∀ e ∈ es, f e ≠ none := by
    rw [List.forall_mem_map]
    exact forall₂_congr fun e hi => by rw [h e (he _ hi)]
  have he : ((p.reads v).map q).filterMap (fun c => c.read x y) = (p.reads v).filterMap f := by
    rw [List.filterMap_map]
    exact List.filterMap_congr fun i hi => h i (p.incident _ _ hi)
  change render _ _ _ x y = _
  unfold render localValue
  have hc := ag (checks v) (fun i hi => .inl (mem_filter.mp (mem_toList.mp hi)).2)
  have hr := ag _ (p.incident v)
  unfold q at hc hr he
  simp only [List.forall_mem_append, hc, hr, he]
  simp only [checks, mem_toList, mem_filter, mem_univ, true_and]

def token (w : p.drawing.diagram.End → Bool) (e : G.E) :=
  p.signal e (List.ofFn (fun i => if G.src e = v then w (.inl (.inr ⟨e, i⟩))
    else w (.inr (.inr ⟨e, i⟩))))

theorem weight_eq (w : p.drawing.diagram.End → Bool) :
    p.drawing.diagram.weight v (w ∘ .inl) (w ∘ .inr) =
      p.localValue v ((p.left.ports v).map fun i => w (.inl (.inl i)))
        ((p.right.ports v).map fun i => w (.inr (.inl i))) (p.token v w) := by
  let l₀ := fun i => w (.inl (.inl i))
  let r₀ := fun i => w (.inr (.inl i))
  let l₁ := fun i => w (.inl (.inr i))
  let r₁ := fun i => w (.inr (.inr i))
  let l := p.source.view G.width v l₀ l₁
  let r := p.target.view G.width v r₀ r₁
  have hl : w ∘ Sum.inl = Sum.elim l₀ l₁ := funext fun i => by cases i <;> rfl
  have hr : w ∘ Sum.inr = Sum.elim r₀ r₁ := funext fun i => by cases i <;> rfl
  have he (e : G.E) (he : G.src e = v ∨ G.dst e = v) :
      (p.call v e).read l r = p.token v w e := by
    unfold l r token
    by_cases h : G.src e = v
    · subst v
      simp only [call, ite_true, Call.read, Bool.false_eq_true, ite_false]
      rw [read_side]
    · have ht := he.resolve_left h
      subst v
      simp only [call, if_neg h, Call.read, ite_true]
      rw [read_side]
  rw [hl, hr]
  calc
    _ = p.drawing.recipe v l r := congrArg₂ (p.drawing.recipe v)
      (p.source.read G.width v l₀ l₁) (p.target.read G.width v r₀ r₁)
    _ = p.localValue v l.1 r.1 (p.token v w) := p.recipe_eq v l r _ he
    _ = _ := congrArg₂ (fun a b => p.localValue v a b _) (p.left.values v l₀) (p.right.values v r₀)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Order.Script
end

/-! # Printing the star of a labeled network -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Coloring

variable {F α A : Type} {a b : Wire} {d : ℕ}

def side (G : Bundled F a b) (s : Bool) : G.E → G.V := cond s G.dst G.src

structure Names (G : Bundled F a b) (A : Type) (d : ℕ) where
  lane : G.E → A
  unique : ∀ s i j, side G s i = side G s j → lane i = lane j → i = j
  near : G.V → G.V → B d

namespace Names
variable {G : Bundled F a b} (N : Names G A d)

def resident (v : G.V) (s : Bool) (k : A) : Option G.E :=
  if h : ∃ i, side G s i = v ∧ N.lane i = k then some h.choose else none

theorem resident_at (s : Bool) (i : G.E) :
    N.resident (side G s i) s (N.lane i) = some i := by
  have h : ∃ j, side G s j = side G s i ∧ N.lane j = N.lane i := ⟨i, rfl, rfl⟩
  rw [resident, dif_pos h, N.unique s _ _ h.choose_spec.1 h.choose_spec.2]

theorem resident_spec {v : G.V} {s : Bool} {k : A} {i : G.E}
    (he : N.resident v s k = some i) : side G s i = v ∧ N.lane i = k := by
  unfold resident at he
  split_ifs at he with h
  exact (Option.some.inj he) ▸ h.choose_spec

def target (s : Bool) (i : G.E) := N.near (side G s i) (side G (!s) i)

variable [Field F] (p : Order.Script G α)

def extSize (v : G.V) (s : Bool) := cond s (p.right.ports v).length (p.left.ports v).length

def star (v : G.V) : Star F A d where
  ext := extSize p v
  link s k := (N.resident v s k).map (fun i => (N.target s i, G.width i))
  value x y r := p.localValue v x y (fun e => p.signal e (r (decide (G.src e ≠ v)) (N.lane e)))

theorem link_at (s : Bool) (i : G.E) :
    (N.star p (side G s i)).link s (N.lane i) = some (N.target s i, G.width i) := by
  simp only [star, N.resident_at, Option.map_some]

theorem link_spec {v s k w n} (h : (N.star p v).link s k = some (w, n)) :
    ∃ i, side G s i = v ∧ N.lane i = k ∧ N.target s i = w ∧ G.width i = n := by
  obtain ⟨i, hi, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i, (N.resident_spec hi).1, (N.resident_spec hi).2, Prod.mk.inj he⟩

end Names
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-! # Uniform-width span metadata of the printed occurrence records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Coloring Assembly

structure Engine (F A : Type) where
  m : ℕ
  d : ℕ
  h : ℕ
  e : ℕ
  ℓ : ℕ
  cap : ℕ
  ix : Band A cap ↪ B e
  decode : B ℓ → Assembly.Pattern F d 0 e

variable {F α A : Type} [Field F] {a b : Wire} {u : ℕ} {G : Bundled F a b}

abbrev Engine.scheme (U : Engine F A) : Scheme F :=
  ⟨U.m, U.d, U.h, 0, U.e, U.ℓ, U.decode⟩

/-- A single host slot per occurrence and a shared navigation table. -/
structure Frame (U : Engine F A) (r : U.scheme.format.obj) (N : Names G A U.d)
    (p : Order.Script G α) (u : ℕ) where
  vertex : G.V ↪ U.scheme.Vtx
  pos : 0 < u
  width : ∀ i, u ∣ G.width i
  bound : ∀ i, G.width i / u ≤ U.cap
  active : ∀ v, U.scheme.pattern r (vertex v) = (N.star p v).pattern U.ix u
  inactive : ∀ v ∉ Set.range vertex, U.scheme.pattern r v = Star.vacant
  address : ∀ s i, let v := vertex (side G s i)
    ((r v.1).1 (N.target s i), v.2.1, (0 : B 0)) = vertex (side G (!s) i)

namespace Frame

variable {U : Engine F A} {r : U.scheme.format.obj} {N : Names G A U.d} {p : Order.Script G α}
  (H : Frame U r N p u)

abbrev exterior (v : G.V) (s : Bool) : U.scheme.Span := (H.vertex v, U.ix (s, none))
abbrev unit (s : Bool) (i : G.E) (j : Fin U.cap) : U.scheme.Span :=
  (H.vertex (side G s i), U.ix (s, some (N.lane i, j)))

theorem exterior_info (v : G.V) (s : Bool) :
    U.scheme.width r (H.exterior v s) = Names.extSize p v s ∧
      U.scheme.direction r (H.exterior v s) = s ∧ U.scheme.peer r (H.exterior v s) = none := by
  simp only [Scheme.width, Scheme.direction, Scheme.peer, H.active, Star.pattern, Star.desc_ext,
    Option.map_none, and_true]
  rfl

theorem unit_info (s : Bool) (i : G.E) (j : Fin U.cap) (hj : j.val < G.width i / u) :
    U.scheme.width r (H.unit s i j) = u ∧ U.scheme.direction r (H.unit s i j) = s ∧
      U.scheme.peer r (H.unit s i j) = some (H.unit (!s) i j) := by
  have h := Star.desc_link _ U.ix u (N.link_at p s i) j hj
  simp only [Scheme.width, Scheme.direction, Scheme.peer, H.active, Star.pattern, h,
    true_and, Option.map_some, H.address]

theorem unit_local (s : Bool) (i : G.E) (j : Fin U.cap) (hj : j.val < G.width i / u) :
    (U.scheme.pattern r (H.vertex (side G s i))).peer 0 (H.unit s i j).2 =
      some (N.target s i, 0, (H.unit (!s) i j).2) := by
  rw [H.active]
  exact congrArg (fun a => a.2.2) (Star.desc_link _ U.ix u (N.link_at p s i) j hj)

theorem classify (q : U.scheme.Span)
    (h : 0 < U.scheme.width r q ∨ U.scheme.peer r q ≠ none) :
    (∃ v s, q = H.exterior v s) ∨ ∃ s i j, j.val < G.width i / u ∧ q = H.unit s i j := by
  obtain ⟨v, q⟩ := q
  by_cases hv : v ∈ Set.range H.vertex
  swap
  · simp [Scheme.width, Scheme.peer, H.inactive v hv, Star.vacant] at h
  obtain ⟨v, rfl⟩ := hv
  have hh : 0 < ((N.star p v).desc U.ix u q).1 ∨ ((N.star p v).desc U.ix u q).2.2 ≠ none := by
    simpa only [Scheme.width, Scheme.peer, H.active, Star.pattern, ne_eq, Option.map_eq_none_iff] using h
  rcases Star.active _ _ _ hh with ⟨s, rfl⟩|⟨s, l, j, k, w, rfl, he, hj⟩
  · exact .inl ⟨v, s, rfl⟩
  · obtain ⟨i, rfl, rfl, _, rfl⟩ := N.link_spec p he
    exact .inr ⟨s, i, j, hj, rfl⟩

theorem peer_spec (a b : U.scheme.Span) (h : U.scheme.peer r a = some b) :
    ∃ s i j, j.val < G.width i / u ∧ a = H.unit s i j ∧ b = H.unit (!s) i j := by
  rcases H.classify a (.inr (by rw [h]; simp)) with ⟨v, s, rfl⟩ | ⟨s, i, j, hj, rfl⟩
  · rw [(H.exterior_info v s).2.2] at h; cases h
  · exact ⟨s, i, j, hj, rfl, Option.some.inj (h.symm.trans (H.unit_info s i j hj).2.2)⟩

include H in
theorem proper : U.scheme.Proper r := by
  intro a b h
  obtain ⟨s, i, j, hj, rfl, rfl⟩ := H.peer_spec a b h
  obtain ⟨h₁, h₂, _⟩ := H.unit_info s i j hj
  obtain ⟨h₃, h₄, h₅⟩ := H.unit_info (!s) i j hj
  refine ⟨by simpa using h₅, h₁.trans h₃.symm, ?_⟩
  rw [h₂, h₄]
  cases s <;> decide

end Frame
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-! # Ordered physical bit offsets in unit spans -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Frame
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Coloring Assembly

variable {F α A : Type} [Field F] {a b : Wire} {u : ℕ} {G : Bundled F a b}
  {U : Engine F A} {r : U.scheme.format.obj} {N : Names G A U.d} {p : Order.Script G α}
  (H : Frame U r N p u)

abbrev SidePin (p : Order.Script G α) (s : Bool) := (Σ v, Fin (Names.extSize p v s)) ⊕ G.Bit
abbrev SourcePin (p : Order.Script G α) := Σ s : Bool, SidePin p s

private def boolIndex (X : Bool → Type) : (Σ s, X s) ≃ X false ⊕ X true where
  toFun
    | ⟨false, x⟩ => .inl x
    | ⟨true, x⟩ => .inr x
  invFun
    | .inl x => ⟨false, x⟩
    | .inr x => ⟨true, x⟩
  left_inv := by rintro ⟨_|_, _⟩ <;> rfl
  right_inv := by rintro (_|_) <;> rfl

def toEnds (p : Order.Script G α) : SourcePin p ≃ p.drawing.diagram.End :=
  (boolIndex (SidePin p)).trans ((p.left.enum.full.sumCongr (.refl _)).sumCongr
    (p.right.enum.full.sumCongr (.refl _)))

include H in
theorem unit_lt (e : G.E) (j : Fin (G.width e)) : j.val / u < G.width e / u := by
  apply (Nat.div_lt_iff_lt_mul H.pos).mpr
  rw [Nat.div_mul_cancel (H.width e)]
  exact j.isLt

def unitIndex (e : G.E) (j : Fin (G.width e)) : Fin U.cap :=
  ⟨j.val / u, (H.unit_lt e j).trans_le (H.bound e)⟩

def outer (v : G.V) (s : Bool) (j : Fin (Names.extSize p v s)) : U.scheme.Pin r :=
  ⟨H.exterior v s, ⟨j.val, by rw [(H.exterior_info v s).1]; exact j.isLt⟩⟩

def inner (s : Bool) (e : G.E) (j : Fin (G.width e)) : U.scheme.Pin r :=
  ⟨H.unit s e (H.unitIndex e j), ⟨j.val % u, by
    rw [(H.unit_info s e (H.unitIndex e j) (H.unit_lt e j)).1]
    exact Nat.mod_lt _ H.pos⟩⟩

def put : SourcePin p → U.scheme.Pin r
  | ⟨s, .inl ⟨v, j⟩⟩ => H.outer v s j
  | ⟨s, .inr ⟨e, j⟩⟩ => H.inner s e j

theorem put_dir (q : SourcePin p) : U.scheme.direction r (H.put q).1 = q.1 := by
  rcases q with ⟨s, ⟨v, j⟩ | ⟨e, j⟩⟩
  · exact (H.exterior_info v s).2.1
  · exact (H.unit_info s e _ (H.unit_lt e j)).2.1

private theorem injective : Function.Injective H.put := by
  rintro ⟨s, i⟩ ⟨t, j⟩ h
  have ht : s = t := (H.put_dir ⟨s, i⟩).symm.trans (h ▸ H.put_dir ⟨t, j⟩)
  subst t
  have hv := congrArg (fun p => p.1.1) h
  have hk := congrArg (fun p => p.1.2) h
  have ho := congrArg (fun p => p.2.val) h
  rcases i with ⟨v, i⟩|⟨e, i⟩ <;> rcases j with ⟨w, j⟩|⟨f, j⟩
  · have he : v = w := H.vertex.injective hv
    subst w
    have hi : i = j := Fin.ext ho
    rw [hi]
  · cases U.ix.injective hk
  · cases U.ix.injective hk
  · have hkey := Prod.mk.inj (Option.some.inj (Prod.mk.inj (U.ix.injective hk)).2)
    have he : e = f := N.unique s _ _ (H.vertex.injective hv) hkey.1
    subst f
    have hdiv : i.val / u = j.val / u := congrArg Fin.val hkey.2
    change i.val % u = j.val % u at ho
    have hij : i = j := Fin.ext (by
      rw [← Nat.mod_add_div i.val u, ho, hdiv, Nat.mod_add_div])
    rw [hij]

omit [Field F] in
private theorem pin_ext {x y : U.scheme.Pin r} (h : x.1 = y.1) (hv : x.2.val = y.2.val) : x = y :=
  Sigma.ext h ((Fin.heq_ext_iff (congrArg (U.scheme.width r) h)).mpr hv)

private theorem surjective : Function.Surjective H.put := by
  rintro ⟨q, j⟩
  rcases H.classify q (.inl (Nat.zero_lt_of_lt j.isLt)) with ⟨v, s, rfl⟩|⟨s, e, i, hi, rfl⟩
  · let k : Fin (Names.extSize p v s) := ⟨j.val, lt_of_lt_of_eq j.isLt (H.exterior_info v s).1⟩
    exact ⟨⟨s, .inl ⟨v, k⟩⟩, pin_ext rfl rfl⟩
  · have hj : j.val < u := lt_of_lt_of_eq j.isLt (H.unit_info s e i hi).1
    let k : Fin (G.width e) := ⟨u * i.val + j.val, by
      have h := Nat.mul_le_mul_right u hi
      rw [Nat.div_mul_cancel (H.width e), Nat.succ_mul, mul_comm i.val] at h
      omega⟩
    have hk : H.unitIndex e k = i := Fin.ext (by
      change (u * i.val + j.val) / u = i.val
      rw [Nat.mul_add_div H.pos, Nat.div_eq_of_lt hj, add_zero])
    refine ⟨⟨s, .inr ⟨e, k⟩⟩, pin_ext (congrArg (H.unit s e) hk) ?_⟩
    change (u * i.val + j.val) % u = j.val
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

def ends : p.drawing.diagram.End ≃ U.scheme.Pin r :=
  (toEnds p).symm.trans (Equiv.ofBijective _ ⟨H.injective, H.surjective⟩)

theorem at_end (q : SourcePin p) : H.ends (toEnds p q) = H.put q := by
  rw [ends, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem directed_end (q : p.drawing.diagram.End) : U.scheme.direction r (H.ends q).1 = q.isRight := by
  obtain ⟨⟨s, v⟩, rfl⟩ := (toEnds p).surjective q
  rw [H.at_end, H.put_dir]
  cases s <;> rfl

theorem owner (q : p.drawing.diagram.End) : (H.ends q).1.1 = H.vertex (p.drawing.diagram.station q) := by
  obtain ⟨⟨s, q⟩, rfl⟩ := (toEnds p).surjective q
  rw [H.at_end]
  rcases q with ⟨v, j⟩|⟨e, j⟩
  · cases s
    · exact congrArg H.vertex ((p.source.owner G.width (.inl (p.left.enum.get v j))).trans
        (p.left.enum.owner v j)).symm
    · exact congrArg H.vertex ((p.target.owner G.width (.inl (p.right.enum.get v j))).trans
        (p.right.enum.owner v j)).symm
  · cases s
    · exact congrArg H.vertex (p.drawing.source ⟨e, j⟩).symm
    · exact congrArg H.vertex (p.drawing.target ⟨e, j⟩).symm

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Frame
end

/-!
# Intrinsic operand programs

Ordinary operations observe a list in order. Equality tests observe
only the set of compared pairs, even on invalid codes.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open OAI.LinearAlgebra.MatrixExponent.Sphere.Order

abbrev Policy (F α A : Type) := List Bool → List Bool → (A → Option α) → F
variable {F α A B : Type} [Field F]

def operation (p : Program F α) (xs : List A) : Policy F α A :=
  fun x y f => if ∀ i ∈ xs, f i ≠ none then p x y (xs.filterMap f) else 0

def tests (s : Set (A × A)) : Policy F α A :=
  fun _ _ f => if ∀ i ∈ s, f i.1 ≠ none ∧ f i.1 = f i.2 then 1 else 0

theorem operation_reindex (p : Program F α) (xs : List A) (g : A → B) (f : B → Option α)
    (x y : List Bool) :
    operation p (xs.map g) x y f = operation p xs x y (f ∘ g) := by
  simp only [operation, List.forall_mem_map, List.filterMap_map, Function.comp_apply]

theorem operation_congr (p : Program F α) (xs : List A) (x y : List Bool)
    (f g : A → Option α) (h : ∀ i ∈ xs, f i = g i) :
    operation p xs x y f = operation p xs x y g := by
  have ht : (∀ i ∈ xs, f i ≠ none) ↔ ∀ i ∈ xs, g i ≠ none :=
    forall₂_congr fun i hi => by rw [h i hi]
  simp only [operation, ht, List.filterMap_congr h]

private theorem test_cons (a b : α) (l : List α) (x y : List Bool) :
    checkPairs x y (a :: b :: l) = if a = b then checkPairs (F := F) x y l else 0 := by
  by_cases h : a = b <;> simp [checkPairs, equalPairs, h]

private theorem op_cons (a b : A) (l : List A) (x y : List Bool) (f : A → Option α) :
    operation checkPairs (a :: b :: l) x y f =
      if f a ≠ none ∧ f a = f b then operation (F := F) checkPairs l x y f else 0 := by
  unfold operation
  simp only [List.forall_mem_cons, List.filterMap_cons]
  cases f a <;> cases f b <;> simp [test_cons]
  split_ifs <;> simp_all

theorem operation_pairs (l : List (A × A)) :
    operation (F := F) (α := α) checkPairs (pairs l) = tests {i | i ∈ l} := by
  funext x y f
  induction l with
  | nil => simp [pairs, operation, tests, checkPairs, equalPairs]
  | cons p l ih =>
    change operation checkPairs (p.1 :: p.2 :: pairs l) x y f = _
    rw [op_cons, ih]
    simp only [tests, Set.mem_ofPred_eq, List.forall_mem_cons, ite_and]
    congr!

theorem reindex_pairs (l : List (A × A)) (id : A → B) :
    operation (F := F) (α := α) checkPairs ((pairs l).map id) =
      tests {i | ∃ j ∈ l, Prod.map id id j = i} := by
  have h : (pairs l).map id = pairs (l.map (Prod.map id id)) := by
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (fun xs => id a.1 :: id a.2 :: xs) ih
  rw [h, operation_pairs]
  simp only [List.mem_map]

def policy {a b : Wire} {G : Bundled F a b} (p : Script G α) (lane : G.E → A) (v : G.V) :=
  operation (p.program v) ((p.reads v).map lane)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-!
# Locality of a printed star

The set of incident channels, their local endpoint names and the local
operand program determine the output. Absolute vertex and channel IDs
are absent from the arguments of `printStar`.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Coloring
open OAI.LinearAlgebra.MatrixExponent.Sphere.Order

structure Arc (α A X : Type) where
  key : A
  side : Bool → X
  width : ℕ
  decoder : Decoder α

variable {F α A X : Type} [Field F] {a b : Wire} {G : Bundled F a b} {d : ℕ}

def touches (G : Bundled F a b) (v : G.V) (e : G.E) : Prop := G.src e = v ∨ G.dst e = v

omit [Field F] in
theorem touches_side (G : Bundled F a b) (s : Bool) (e : G.E) : touches G (side G s e) e := by
  cases s <;> simp [touches, side]

def Unique (G : Bundled F a b) (lane : G.E → A) :=
  ∀ v e f, touches G v e → touches G v f → lane e = lane f → e = f

def Unique.names (lane : G.E → A) (h : Unique G lane) (near : G.V → G.V → B d) : Names G A d :=
  ⟨lane, fun s i j he => h _ i j (touches_side _ s i) (he ▸ touches_side _ s j), near⟩

def arc (p : Script G α) (lane : G.E → A) (name : G.V → X) (e : G.E) : Arc α A X :=
  ⟨lane e, fun s => name (side G s e), G.width e, p.signal e⟩

def cloud (p : Script G α) (lane : G.E → A) (name : G.V → X) (v : G.V) :=
  arc p lane name '' {e | touches G v e}

def lookup (s : Set (Arc α A X)) (k : A) :=
  if h : ∃ c ∈ s, c.key = k then some h.choose else none

theorem lookup_at {s : Set (Arc α A X)} (h : Set.InjOn Arc.key s) {c : Arc α A X} (hc : c ∈ s) :
    lookup s c.key = some c := by
  have he : ∃ a ∈ s, a.key = c.key := ⟨c, hc, rfl⟩
  rw [lookup, dif_pos he, h he.choose_spec.1 hc he.choose_spec.2]

theorem lookup_mem {s : Set (Arc α A X)} {c : Arc α A X} {k} (h : lookup s k = some c) :
    c ∈ s ∧ c.key = k := by
  unfold lookup at h
  split_ifs at h with he
  exact Option.some.inj h ▸ he.choose_spec

def printStar (v : X) (s : Set (Arc α A X)) (near : X → X → B d)
    (ext : Bool → ℕ) (policy : Policy F α A) : Star F A d where
  ext := ext
  link b k := (lookup s k).bind fun c =>
    if c.side b = v then some (near v (c.side (!b)), c.width) else none
  value x y r :=
    let f k := (lookup s k).bind fun c => c.decoder (r (decide (c.side false ≠ v)) k)
    if ∀ c ∈ s, c.side false = v → f c.key ≠ none then policy x y f else 0

theorem star_eq (N : Names G A d) (p : Script G α) (v : G.V) (name : G.V → X)
    (hu : Unique G N.lane)
    (hd : ∀ e, touches G v e → ∀ b, name (side G b e) = name v → side G b e = v)
    (near : X → X → B d)
    (hn : ∀ b e, side G b e = v → near (name v) (name (side G (!b) e)) = N.target b e) :
    N.star p v = printStar (name v) (cloud p N.lane name v) near
      (Names.extSize p v) (policy p N.lane v) := by
  let s := cloud p N.lane name v
  let t := arc p N.lane name
  have inj : Set.InjOn Arc.key s := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ h
    rw [hu v e f he hf h]
  have atKey (e) (he : touches G v e) : lookup s (N.lane e) = some (t e) :=
    lookup_at inj ⟨e, he, rfl⟩
  have side_eq (e) (he : touches G v e) (b) : (t e).side b = name v ↔ side G b e = v :=
    ⟨hd e he b, congrArg name⟩
  unfold Names.star printStar
  congr 1
  · funext b k
    change (N.resident v b k).map _ = (lookup s k).bind _
    cases he : N.resident v b k with
    | some e =>
      obtain ⟨hq, rfl⟩ := N.resident_spec he
      have hv : touches G v e := hq ▸ touches_side G b e
      rw [atKey _ hv, Option.bind_some, if_pos ((side_eq _ hv b).mpr hq)]
      simp only [Option.map_some, t, arc, hn b e hq]
    | none =>
      cases hk : lookup s k with
      | none => rfl
      | some q =>
        obtain ⟨⟨e, hv, rfl⟩, rfl⟩ := lookup_mem hk
        have hx : (t e).side b ≠ name v := by
          intro h
          have hv' := (side_eq _ hv _).mp h
          have := N.resident_at b e
          change N.resident v b (N.lane e) = none at he
          rw [hv', he] at this
          contradiction
        exact (if_neg hx).symm
  · funext x y r
    let f k := (lookup s k).bind fun c => c.decoder (r (decide (c.side false ≠ name v)) k)
    let g e := p.signal e (r (decide (G.src e ≠ v)) (N.lane e))
    have hf (e) (he : touches G v e) : f (N.lane e) = g e := by
      unfold f
      rw [atKey _ he, Option.bind_some]
      simp only [ne_eq, side_eq e he]
      rfl
    have hc : (∀ c ∈ s, c.side false = name v → f c.key ≠ none) ↔
        ∀ e, G.src e = v → g e ≠ none := by
      constructor
      · intro h e he
        rw [← hf e (.inl he)]
        exact h (t e) ⟨e, .inl he, rfl⟩ (congrArg name he)
      · rintro h _ ⟨e, he, rfl⟩ ht
        exact (hf e he).symm ▸ h e (hd e he _ ht)
    change p.localValue v x y g =
      if ∀ c ∈ s, c.side false = name v → f c.key ≠ none then policy p N.lane v x y f else 0
    have hv := operation_congr (p.program v) (p.reads v) x y (f ∘ N.lane) g
      (fun i hi => hf i (p.incident _ _ hi))
    simp only [hc, policy, operation_reindex, hv]
    simp only [Script.localValue, operation, ite_and]
    congr!

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-!
# Local paths in a typed channel inventory

A path follows the two host branches of the old channel. Its short
name contains the old name and a hop index. Only the incident part of
the old host's branch map is needed.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout

variable {F X Y A α I V : Type} {a b : Wire} {d : ℕ} {G : Bundled F a b} {T : Trie V d}

abbrev legs (d : ℕ) := (d + 1) + (d + 1)
abbrev Layer (A : Type) (d : ℕ) := A × Fin (legs d + 1)
abbrev Branch (X : Type) (d : ℕ) := X → X → Fin (d + 1) → Address d

def root : Node X d → X := Sum.elim id Prod.fst

def lift (f : X → Y) : Node X d → Node Y d := Sum.map f (Prod.map f id)

theorem lift_eq {f : X → Y} {u v : Node X d} (h : f (root u) = f (root v) → root u = root v)
    (he : lift f u = lift f v) : u = v := by
  rcases u with u|⟨u, i⟩ <;> rcases v with v|⟨v, j⟩
  · exact congrArg Sum.inl (h (Sum.inl.inj he))
  · cases he
  · cases he
  · obtain ⟨hu, hi⟩ := Prod.mk.inj (Sum.inr.inj he)
    exact congrArg Sum.inr (Prod.ext (h hu) hi)

namespace Arc
variable (c : Arc α A X) (w : Branch X d)

def branch (s : Bool) (j : Fin (d + 1)) : Relay X d :=
  (c.side s, j, w (c.side s) (c.side (!s)) j)

def via := Fin.append (c.branch w false) (fun j => c.branch w true j.rev)

def endAt (i : Fin (legs d + 1)) : Bool → Node X d
  | false => Fin.cases (.inl (c.side false)) (fun j => .inr (c.via w j)) i
  | true => Fin.lastCases (.inl (c.side true)) (fun j => .inr (c.via w j)) i

def hop (u : ℕ) (i : Fin (legs d + 1)) : Arc α (Layer A d) (Node X d) :=
  ⟨(c.key, i), c.endAt w i, Diagram.padWidth u c.width, Order.Decoder.pad u c.width c.decoder⟩

end Arc

variable (H : Fanout G T I) (u : ℕ) (lane : G.E → A)

def layer (i : (H.pad u).route.Hop) : Layer A d := (lane i.1, i.2)

theorem via_root (e : G.E) (i : Fin (legs d)) :
    touches G ((H.pad u).route.via e i).1 e := by
  induction i using Fin.addCases
  · simp only [Fin.append_left]; exact .inl rfl
  · simp only [Fin.append_right]; exact .inr rfl

variable [Field F]

theorem end_root (s : Bool) (i : (H.pad u).route.Hop) :
    touches G (root (side (H.pad u).route.net s i)) i.1 := by
  obtain ⟨e, j⟩ := i
  cases s
  · induction j using Fin.cases with
    | zero => exact .inl rfl
    | succ j => exact via_root H u e j
  · change touches G (root ((H.pad u).route.dst ⟨e, j⟩)) e
    induction j using Fin.lastCases with
    | last => simp only [Routes.dst, Fin.lastCases_last]; exact .inr rfl
    | cast j => simp only [Routes.dst, Fin.lastCases_castSucc]; exact via_root H u e j

theorem contact_root {v : Node G.V d} {i : (H.pad u).route.Hop}
    (h : touches (H.pad u).route.net v i) : touches G (root v) i.1 := by
  rcases h with rfl | rfl
  · exact end_root H u false i
  · exact end_root H u true i

theorem unique_layer (hu : Unique G lane) : Unique (H.pad u).route.net (layer H u lane) := by
  rintro v ⟨e, i⟩ ⟨f, j⟩ he hf eq
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj eq
  have heq : e = f := hu _ _ _ (contact_root H u he) (contact_root H u hf) h₁
  subst f
  exact congrArg (Sigma.mk e) h₂

variable (p : Order.Script G α) (name : G.V → X) (w : Branch X d)

def Follows (e : G.E) : Prop :=
  ∀ s, w (name (side G s e)) (name (side G (!s) e)) =
    T.address (H.site (side G s e)).1 (H.site (side G (!s) e)).1

omit [Field F] in
theorem map_via (e : G.E) (h : Follows H name w e) (i : Fin (legs d)) :
    Prod.map name id ((H.pad u).route.via e i) = (arc p lane name e).via w i := by
  unfold Follows at h
  induction i using Fin.addCases
  all_goals simp only [Arc.via, Fin.append_left, Fin.append_right, Arc.branch, arc, h]
  all_goals rfl

theorem map_end (e : G.E) (h : Follows H name w e) (i : Fin (legs d + 1)) (s : Bool) :
    lift name (side (H.pad u).route.net s ⟨e, i⟩) = (arc p lane name e).endAt w i s := by
  cases s
  · induction i using Fin.cases with
    | zero => rfl
    | succ j => exact congrArg Sum.inr (map_via H u lane p name w e h j)
  · change lift name ((H.pad u).route.dst ⟨e, i⟩) = _
    induction i using Fin.lastCases with
    | last => simp only [Routes.dst, Fin.lastCases_last, Arc.endAt]; rfl
    | cast j =>
      simp only [Routes.dst, Fin.lastCases_castSucc, Arc.endAt]
      exact congrArg Sum.inr (map_via H u lane p name w e h j)

theorem map_arc (e : G.E) (h : Follows H name w e) (i : Fin (legs d + 1)) :
    arc ((p.pad u).route (H.pad u).route) (layer H u lane) (lift name) ⟨e, i⟩ =
      (arc p lane name e).hop w u i := by
  apply congrArg₂ (fun side dec => Arc.mk (lane e, i) side (Diagram.padWidth u (G.width e)) dec)
  · exact funext (map_end H u lane p name w e h i)
  · exact p.signal_pad u e

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-! # The incident routed channels are determined by the original star -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout

variable {F X A α I V : Type} [Field F] {a b : Wire} {d : ℕ} {G : Bundled F a b}
  {T : Trie V d}

def Same (name : G.V → X) (v : G.V) :=
  ∀ e, touches G v e → ∀ s, name (side G s e) = name v → side G s e = v

omit [Field F] in
theorem Same.ends {name : G.V → X} {v q : G.V} (h : Same name v)
    (e : G.E) (hv : touches G v e) (hq : touches G q e) (he : name q = name v) : q = v := by
  rcases hq with rfl | rfl
  · exact h e hv false he
  · exact h e hv true he

def channels (z : Node X d) (w : Branch X d) (u : ℕ) (s : Set (Arc α A X)) :=
  {c | ∃ a ∈ s, ∃ i, a.hop w u i = c ∧ (c.side false = z ∨ c.side true = z)}

variable (H : Fanout G T I) (u : ℕ) (lane : G.E → A)
  (p : Order.Script G α) (name : G.V → X) (w : Branch X d)

theorem reflect_end (v : Node G.V d) (hs : Same name (root v))
    (e : G.E) (he : touches G (root v) e) (i : Fin (legs d + 1)) (b : Bool)
    (hh : lift name (side (H.pad u).route.net b ⟨e, i⟩) = lift name v) :
    side (H.pad u).route.net b ⟨e, i⟩ = v :=
  lift_eq (hs.ends e he (end_root H u b ⟨e, i⟩)) hh

theorem same_layer (v : Node G.V d) (hs : Same name (root v)) :
    Same (G := (H.pad u).route.net) (lift name) v := by
  rintro ⟨e, i⟩ he b hh
  exact reflect_end H u name v hs e (contact_root H u he) i b hh

theorem routed_cloud (v : Node G.V d) (hs : Same name (root v))
    (hf : ∀ e, touches G (root v) e → Follows H name w e) :
    cloud ((p.pad u).route (H.pad u).route) (layer H u lane) (lift name) v =
      channels (lift name v) w u (cloud p lane name (root v)) := by
  ext c
  constructor
  · rintro ⟨⟨e, i⟩, he, rfl⟩
    have h := contact_root H u he
    refine ⟨_, ⟨e, h, rfl⟩, i, (map_arc H u lane p name w e (hf e h) i).symm, ?_⟩
    exact he.imp (congrArg (lift name)) (congrArg (lift name))
  · rintro ⟨_, ⟨e, he, rfl⟩, i, rfl, h⟩
    have heq := map_arc H u lane p name w e (hf e he) i
    refine ⟨⟨e, i⟩, ?_, heq⟩
    rw [← heq] at h
    exact h.imp (reflect_end H u name v hs e he i false) (reflect_end H u name v hs e he i true)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-! # Reading the original operands or comparing the two hops at a relay -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open OAI.LinearAlgebra.MatrixExponent.Sphere.Order

variable {F X A α I V : Type} [Field F] {a b : Wire} {d : ℕ} {G : Bundled F a b}
  {T : Trie V d}

def endpoint (x : X) (s : Set (Arc α A X)) (i : A) : Layer A d :=
  (i, if ∃ c ∈ s, c.key = i ∧ c.side false = x then 0 else Fin.last _)

def through (x : Relay X d) (w : Branch X d) (s : Set (Arc α A X)) :
    Set (Layer A d × Layer A d) :=
  {p | ∃ c ∈ s, ∃ i, c.via w i = x ∧ ((c.key, i.castSucc), (c.key, i.succ)) = p}

def routePolicy (x : Node X d) (w : Branch X d) (s : Set (Arc α A X))
    (p : Policy F α A) : Policy F α (Layer A d) :=
  match x with
  | .inl v => fun l r f => p l r (f ∘ endpoint v s)
  | .inr v => tests (through v w s)

variable (H : Fanout G T I) (u : ℕ) (lane : G.E → A)
  (p : Order.Script G α) (name : G.V → X) (w : Branch X d)

omit [Field F] in
private theorem endpoint_eq (hu : Unique G lane) (v : G.V) (hs : Same name v)
    (e : G.E) (he : touches G v e) :
    layer H u lane (Script.endpoint (H.pad u).route v e) =
      endpoint (name v) (cloud p lane name v) (lane e) := by
  have eq : (∃ c ∈ cloud p lane name v, c.key = lane e ∧ c.side false = name v) ↔ G.src e = v := by
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, hk, hp⟩
      rw [hu _ _ _ hi he hk] at hp
      exact hs e he false hp
    · intro h
      exact ⟨_, ⟨e, he, rfl⟩, rfl, congrArg name h⟩
  unfold endpoint Script.endpoint
  simp only [eq]
  split_ifs <;> rfl

omit [Field F] in
private theorem through_eq (v : Relay G.V d) (hs : Same name v.1)
    (hf : ∀ e, touches G v.1 e → Follows H name w e) :
    {i | ∃ j ∈ Script.matched (H.pad u).route v, Prod.map (layer H u lane) (layer H u lane) j = i} =
      through (Prod.map name id v) w (cloud p lane name v.1) := by
  ext i
  constructor
  · rintro ⟨_, hh, rfl⟩
    obtain ⟨⟨e, j⟩, hj, rfl⟩ := List.mem_map.mp hh
    have he : (H.pad u).route.via e j = v := by simpa only [Finset.mem_toList, Script.visits, Finset.mem_filter, Finset.mem_univ, true_and] using hj
    have hv : touches G v.1 e := by rw [← he]; apply via_root
    exact ⟨_, ⟨e, hv, rfl⟩, j, (map_via H u lane p name w e (hf e hv) j).symm.trans
      (congrArg (Prod.map name id) he), rfl⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, j, hj, rfl⟩
    have e' := (map_via H u lane p name w e (hf e he) j).trans hj
    have eq : (H.pad u).route.via e j = v := Prod.ext
      (hs.ends e he (via_root H u e j) (congrArg Prod.fst e')) (congrArg (fun t : Relay X d => t.2) e')
    refine ⟨Script.ends (H.pad u).route ⟨e, j⟩, List.mem_map_of_mem ?_, rfl⟩
    simpa only [Finset.mem_toList, Script.visits, Finset.mem_filter, Finset.mem_univ, true_and] using eq

theorem policy_routed (hu : Unique G lane) (v : Node G.V d) (hs : Same name (root v))
    (hf : ∀ e, touches G (root v) e → Follows H name w e) :
    policy ((p.pad u).route (H.pad u).route) (layer H u lane) v =
      routePolicy (lift name v) w (cloud p lane name (root v)) (policy p lane (root v)) := by
  cases v with
  | inl v =>
    have eq : ((p.reads v).map (Script.endpoint (H.pad u).route v)).map (layer H u lane) =
        ((p.reads v).map lane).map (endpoint (name v) (cloud p lane name v)) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left (fun i hi => endpoint_eq H u lane p name hu v hs i (p.incident _ _ hi))
    funext x y f
    change operation (p.program v) (((p.reads v).map (Script.endpoint (H.pad u).route v)).map _) x y f = _
    rw [eq, operation_reindex]
    rfl
  | inr v =>
    change operation checkPairs ((pairs (Script.matched (H.pad u).route v)).map (layer H u lane)) = _
    rw [reindex_pairs, through_eq H u lane p name w v hs hf]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Remnants -/

/-!
# Interpolation space along a motion

Use the seam-energy debit to count new marks. Added to the insertion
energies, the remaining seam energies pay for the pole degrees.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
open Finset
open scoped Classical

variable {F T E V X : Type} {r t P g H U : ℕ} (s : Stage F r t T V E X)

theorem portWeight_eq_sum (v : V) (h : ((s.ports v).map Prod.fst).Nodup) :
    portWeight s.scene.level (s.scene.cell v).ports = ∑ e ∈ s.edges v, s.scene.level e := by
  unfold ports at h
  rw [edges, List.sum_toFinset _ h, List.map_map]
  rfl

variable [Fintype V]

theorem energy_le (P H : ℕ) (v : V) :
    P * sumA (s.scene.cell v).stations + sumB (s.scene.cell v).stations ≤
      (s.ledger P H).mobile v + (s.ledger P H).collected v := by
  simp only [ledger, tally, sumA, sumB]
  generalize (s.scene.cell v).stations = us
  induction us with
  | nil => simp
  | cons a as ih =>
    have ha : P * a.a + a.b ≤ a.label.role.mobile (2 * P * H) (energyOf P a) +
        a.label.role.collected (energyOf P a) := by
      cases a.label.role <;> simp [Role.mobile, Role.collected, energyOf]
    simp only [List.map_cons, List.sum_cons, mul_add]
    omega

variable [Field F] [Fintype E] {s} {s' : Stage F r t T V E X}

theorem Reach.room (h : s.Reach P g H U s') (hp : 0 < P) (hh : 0 < H)
    (unique : ∀ v, ((s.ports v).map Prod.fst).Nodup) (M N : ℕ)
    (hm : ∀ v, (2 * P * H) * (s.scene.cell v).positions.length +
      (∑ e ∈ s.edges v, P * s.scene.level e) ≤ (2 * P * H) * M)
    (hn : ∀ v, (s.ledger P H).cost g v +
      (1 + 2 * g) * (∑ e ∈ s.edges v, P * s.scene.level e) ≤ N) : s'.Room M N := by
  intro v
  have he := h.budget
  have pt := congrFun h.ports_eq v
  change (s'.scene.cell v).ports = (s.scene.cell v).ports at pt
  constructor
  · have hs : (s'.scene.cell v).positions.length + (∑ e ∈ s.edges v, s.hits e) ≤
        (s.scene.cell v).positions.length + (∑ e ∈ s.edges v, s'.hits e) := by
      have := h.stations_le v
      simp only [Cell.positions, List.length_append, List.length_map, pt]
      omega
    have hsum : (2 * P * H) * (∑ e ∈ s.edges v, s'.hits e) ≤
        (∑ e ∈ s.edges v, P * s.scene.level e) + (2 * P * H) * (∑ e ∈ s.edges v, s.hits e) := by
      rw [mul_sum, mul_sum, ←sum_add_distrib]
      exact sum_le_sum fun e _ => le_trans (Nat.le_add_left _ _) (he.edge e)
    have hs' := Nat.mul_le_mul_left (2 * P * H) hs
    simp only [mul_add] at hs'
    have := hm v
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * P * H by positivity)
    omega
  · have ht := (he.site v).trans (hn v)
    have hcost := s'.energy_le P H v
    have ha := Nat.le_mul_of_pos_left (sumA (s'.scene.cell v).stations) hp
    have hb := Nat.le_mul_of_pos_left ((s'.ledger P H).mobile v) (show 0 < 1 + 2 * g by omega)
    have huniq : ((s'.ports v).map Prod.fst).Nodup := by rw [h.ports_eq]; exact unique v
    have hw : portWeight s'.scene.level (s'.scene.cell v).ports ≤
        (1 + 2 * g) * ∑ e ∈ s.edges v, (s'.ledger P H).seam e := by
      rw [s'.portWeight_eq_sum v huniq, h.edges_eq]
      refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega))
      exact sum_le_sum fun e _ => Nat.le_mul_of_pos_left _ hp
    unfold Ledger.cost at ht
    unfold Cell.bigA
    omega

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
end

/-!
# Distinguishing private residues from untouched auxiliary marks

A fresh residue reads the numbered wire created by a crossing. It has
zero first-sphere energy. Residues without a numbered wire have never
been moved or fused, so retain their original bounds on both energies.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
open Finset Function
open scoped Classical

variable {F T V E X : Type} {r t P g H U : ℕ}

def thinStation (u : Station F r t (Tag V T) X) : Prop :=
  u.label.role = .residue ∧ ∀ k ∈ u.label.reads, k.isLeft

def thinCount (us : List (Station F r t (Tag V T) X)) :=
  (us.map fun u => if thinStation u then 1 else 0).sum

def heavyCount (us : List (Station F r t (Tag V T) X)) :=
  (us.map fun u => if thinStation u then 0 else 1).sum

private theorem parts (us : List (Station F r t (Tag V T) X)) :
    thinCount us + heavyCount us = us.length := by
  induction us with
  | nil => rfl
  | cons a as ih =>
    unfold thinCount heavyCount at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    split_ifs <;> omega

namespace Stage
variable [Field F] {s s' : Stage F r t T V E X}

theorem Step.counts (h : Step P g H U s s') (z : V) :
    thinCount (s'.scene.cell z).stations ≤ thinCount (s.scene.cell z).stations ∧
      heavyCount (s'.scene.cell z).stations + (∑ e ∈ s.edges z, s.hits e) ≤
        heavyCount (s.scene.cell z).stations + ∑ e ∈ s.edges z, s'.hits e := by
  have hsize := h.stations_le z
  have hp := parts (s.scene.cell z).stations
  have hp' := parts (s'.scene.cell z).stations
  suffices ht : thinCount (s'.scene.cell z).stations = thinCount (s.scene.cell z).stations ∨
      (thinCount (s'.scene.cell z).stations + 1 = thinCount (s.scene.cell z).stations ∧
        (s'.scene.cell z).stations.length < (s.scene.cell z).stations.length ∧ s'.hits = s.hits) by
    rcases ht with ht | ⟨ht, hl, he⟩
    · omega
    · rw [he]; omega
  cases h with
  | perm v ls hs =>
    left
    by_cases he : z = v
    · subst z
      simp only [put, Scene.put, update_self, thinCount]
      exact (hs.symm.map _).sum_eq
    · simp [put, Scene.put, he]
  | expire v c u hv ha =>
    left
    by_cases he : z = v <;> simp [freeze, put, Scene.put, he, hv, Cell.insert, thinCount, thinStation, ha]
  | merge v c a b n hv ha _ j q =>
    by_cases he : z = v
    · subst z
      have hb : ¬thinStation b := by simp [thinStation, ha]
      have hm : ¬thinStation (mergeAt a b (a.label.join b.label) q) := by
        by_cases h : a.label.role = .collector <;> simp [thinStation, mergeAt, Surface.merge, Tag.join, ha, h]
      by_cases ha' : thinStation a
      · right
        simp [put, Scene.put, hv, Cell.insert, thinCount, hb, hm, ha', add_comm]
        rfl
      · left
        simp [put, Scene.put, hv, Cell.insert, thinCount, hb, hm, ha']
        rfl
    · left
      simp [put, Scene.put, he]
  | cross v w j L R u a S i n hv hw ne _ _ ha =>
    left
    by_cases h : z = w
    · simp [advance, Scene.crossed, h, hw, Passage.right, Cell.insert, Cell.pull, Station.pull,
        Passage.arrives, transfer, Tag.take, thinCount, thinStation, Function.comp_def]
    by_cases h' : z = v
    · simp [advance, Scene.crossed, h', ne, hv, ha, Passage.left, Cell.insert, Cell.pull, Station.pull,
        Passage.leaves, residue, Tag.leave, thinCount, thinStation, Function.comp_def]
    simp [advance, Scene.crossed, h, h', Cell.pull, Station.pull, thinCount, thinStation, Function.comp_def]

theorem Reach.counts (h : s.Reach P g H U s') (v : V) :
    thinCount (s'.scene.cell v).stations ≤ thinCount (s.scene.cell v).stations ∧
      heavyCount (s'.scene.cell v).stations + (∑ e ∈ s.edges v, s.hits e) ≤
        heavyCount (s.scene.cell v).stations + ∑ e ∈ s.edges v, s'.hits e := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | tail r q ih =>
    have hs := q.counts v
    rw [Reach.edges_eq r] at hs
    omega

theorem Reach.hidden_le (h : s.Reach P g H U s') {M : ℕ} (init : ∀ k ∈ s.hidden, k ≤ M)
    (bnd : ∀ y, s.Reach P g H U y → ∀ v a, a ∈ (y.scene.cell v).stations → a.b ≤ M) :
    ∀ k ∈ s'.hidden, k ≤ M := by
  induction h with
  | refl => exact init
  | tail r q ih =>
    cases q with
    | perm => exact ih
    | expire => exact ih
    | merge => exact ih
    | cross v w j L R u a S i n hv =>
      intro k hk
      rcases List.mem_cons.mp hk with he|he
      · rw [he]; exact bnd _ r v u (by simp [hv, Cell.insert])
      · exact ih k he

/-- A residue either has the initial auxiliary energy bounds or has
zero first-sphere energy. The numbered-wire read distinguishes them. -/
def Residues (s : Stage F r t T V E X) (A B : ℕ) : Prop :=
  ∀ v u, u ∈ (s.scene.cell v).stations → u.label.role = .residue →
    if thinStation u then u.a ≤ A ∧ u.b ≤ B else u.a = 0

theorem Step.residues (h : Step P g H U s s') {A B : ℕ} (initial : s.Residues A B) :
    s'.Residues A B := by
  cases h with
  | perm v ls hs =>
    intro z (b : s.St) hb hr
    apply initial z b _ hr
    by_cases he : z = v
    · subst z
      simp only [put, Scene.put, update_self] at hb
      exact hs.mem_iff.mpr hb
    · simp [put, Scene.put, he] at hb
      exact hb
  | expire v c u hv =>
    intro z (b : s.St) hb hr
    apply initial z b _ hr
    by_cases he : z = v
    · subst z
      simp only [freeze, put, Scene.put, update_self, Cell.insert] at hb
      rcases List.mem_cons.mp hb with rfl | hm
      · cases hr
      · rw [hv]; exact List.mem_cons_of_mem _ hm
    · simp [freeze, put, Scene.put, he] at hb
      exact hb
  | merge v c a u n hv ha _ j q =>
    intro z (b : s.St) hb hr
    apply initial z b _ hr
    by_cases he : z = v
    · subst z
      simp only [put, Scene.put, update_self, Cell.insert] at hb
      rcases List.mem_cons.mp hb with rfl | hm
      · by_cases h : a.label.role = .collector <;>
          simp [mergeAt, Surface.merge, Tag.join, h, ha] at hr
      · rw [hv]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
    · simp [put, Scene.put, he] at hb
      exact hb
  | cross v w j L R u a S i n hv hw ne =>
    intro z (b : Station F r t (Tag V T) (Stack X t s.hidden × Level t u.b)) hb hr
    by_cases hz : z = w
    · subst z
      simp only [advance, Scene.crossed, update_self, Passage.right, Cell.insert, Cell.pull] at hb
      rcases List.mem_cons.mp hb with rfl | hm
      · cases hr
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
        exact initial w q (by rw [hw]; exact hq) hr
    by_cases hz' : z = v
    · subst z
      simp only [advance, Scene.crossed, update_of_ne ne, update_self, Passage.left, Cell.insert, Cell.pull] at hb
      rcases List.mem_cons.mp hb with rfl | hm
      · simp [thinStation, Passage.leaves, residue, Tag.leave]
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
        exact initial v q (by rw [hv]; exact List.mem_cons_of_mem _ hq) hr
    simp only [advance, Scene.crossed, update_of_ne hz, update_of_ne hz', Cell.pull] at hb
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    exact initial z q hq hr

theorem Reach.residues (h : s.Reach P g H U s') {A B : ℕ} (initial : s.Residues A B) :
    s'.Residues A B := by
  induction h with
  | refl => exact initial
  | tail _ q ih => exact q.residues ih

omit [Field F] in
theorem Residues.classify {A B : ℕ} (h : s.Residues A B) (stop : s.Stopped) (v : V)
    (u : s.St) (hu : u ∈ (s.scene.cell v).stations) :
    (thinStation u → u.a ≤ A ∧ u.b ≤ B) ∧
    (¬thinStation u → u.label.role ≠ .collector → u.a = 0) := by
  refine ⟨fun ht => by simpa [ht] using h v u hu ht.1, fun ht hc => ?_⟩
  cases hr : u.label.role with
  | active i => exact (stop v u hu i hr).elim
  | collector => exact (hc hr).elim
  | residue => simpa [ht] using h v u hu hr

end Stage
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

/-! # Finite expansions with a common scalar for all exterior assignments -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset
open scoped Classical
variable {F T V E X : Type} [Field F] [Fintype V] [Fintype E] {r t P : ℕ}

theorem trace_mul (t : ℕ) (x : X) (l : List ℕ) (a : F) (f : Stack X t l → F) :
    traceStack t x l (fun y => a * f y) = a * traceStack t x l f := by
  induction l with
  | nil => rfl
  | cons n l ih => simp only [traceStack, ← mul_sum, ih]

theorem trace_sum {I : Type} [Fintype I] (t : ℕ) (x : X) (l : List ℕ)
    (f : I → Stack X t l → F) :
    traceStack t x l (fun y => ∑ i, f i y) = ∑ i, traceStack t x l (f i) := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    simp only [traceStack, ← ih]
    congr 1
    funext y
    exact sum_comm

namespace Stage

def observe (s : Stage F r t T V E X) (P : ℕ) (v : V) (f : Test F r t) (x : X) :=
  traceStack t x s.hidden (s.scene.observe P v f)

theorem observe_forms (s : Stage F r t T V E X) (v : V) : s.observe P v forms = s.value P := by
  unfold observe value
  rw [funext (s.scene.observe_forms v)]

/-- A bounded linear combination of stages, valid as a table identity. -/
def Terms (P : ℕ) (good : Stage F r t T V E X → Prop) (n : ℕ) (f : X → F) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : I → F) (y : I → Stage F r t T V E X),
    Fintype.card I ≤ n ∧ (∀ i, good (y i)) ∧ ∀ x, f x = ∑ i, c i * (y i).value P x

namespace Terms
variable {good : Stage F r t T V E X → Prop} {n m : ℕ} {f : X → F}

theorem mono (h : Terms P good n f) (e : n ≤ m) : Terms P good m f := by
  obtain ⟨I, fi, c, y, hc, hy, hf⟩ := h
  exact ⟨I, fi, c, y, hc.trans e, hy, hf⟩

theorem one {s : Stage F r t T V E X} (h : good s) : Terms P good 1 (s.value P) :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => s, by simp, fun _ => h, by simp⟩

theorem scale (h : Terms P good n f) (a : F) : Terms P good n (fun x => a * f x) := by
  obtain ⟨I, fi, c, y, hc, hy, hf⟩ := h
  exact ⟨I, fi, fun i => a * c i, y, hc, hy, fun x => by simp only [hf, mul_sum, mul_assoc]⟩

theorem combine {I : Type} [Fintype I] (c : I → F) (u : I → X → F)
    (hu : ∀ i, Terms P good n (u i)) : Terms P good (Fintype.card I * n) (fun x => ∑ i, c i * u i x) := by
  unfold Terms at hu ⊢
  choose A hA k y hk hy he using hu
  let _ := hA
  refine ⟨Σ i, A i, inferInstance, fun i => c i.1 * k i.1 i.2, fun i => y i.1 i.2,
    ?_, fun i => hy i.1 i.2, fun x => ?_⟩
  · rw [Fintype.card_sigma]
    simpa using sum_le_sum (s := univ) (fun i _ => hk i)
  · simp only [he, mul_sum, Fintype.sum_sigma, mul_assoc]

end Terms
end Stage
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

/-! # Preservation of positions and the moving clock -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset Function
open scoped Classical
variable {F T V E X : Type} {r t P g H U : ℕ}

@[simp] theorem Cell.positions_insert (c : Cell F r t T E X) (u : Station F r t T X) :
    (c.insert u).positions = u.pos :: c.positions := rfl

@[simp] theorem Cell.positions_pull {Y K : Type} (c : Cell F r t T E X) (f : Y → X) (q : T → K) :
    (c.pull f q).positions = c.positions := by simp [Cell.positions, Cell.pull, Station.pull, Function.comp_def]

namespace Stage

variable {s : Stage F r t T V E X}

private theorem valid_of_one (hd : ∀ v, (s.scene.cell v).positions.Nodup)
    (hc : ∀ v, ∃ u ∈ (s.scene.cell v).stations, u.label.role = .collector)
    (v : V) (u : s.St) (hu : u.label.role.clock ≤ U)
    (h : ∀ w b, b ∈ (s.scene.cell w).stations → b.label.role.clock ≠ 0 → w = v ∧ b = u) :
    s.Valid U := by
  refine ⟨hd, hc, ?_, ?_⟩
  · intro w b hb
    by_cases hz : b.label.role.clock = 0
    · simp [hz]
    rw [(h w b hb hz).2]
    exact hu
  · intro w b hb hb' w' a ha ha'
    obtain ⟨rfl, rfl⟩ := h w b hb hb'
    exact h w' a ha ha'

theorem Valid.choose (h : s.Valid U) (hs : ¬ s.Stopped) :
    ∃ (v : V) (a b : List s.St) (u : s.St) (n : ℕ),
      (s.scene.cell v).stations = a ++ u :: b ∧ u.label.role = .active n ∧
        n ≤ U ∧ s.Ready v (a ++ b) := by
  have pick : ∃ v u, u ∈ (s.scene.cell v).stations ∧ (∃ n, u.label.role = .active n) ∧
      (∀ w t, t ∈ (s.scene.cell w).stations → t.label.role.clock ≠ 0 → w = v ∧ t = u) := by
    by_cases pos : ∃ v u, u ∈ (s.scene.cell v).stations ∧ u.label.role.clock ≠ 0
    · obtain ⟨v, u, hu, hc⟩ := pos
      refine ⟨v, u, hu, ?_, h.focus v u hu hc⟩
      cases e : u.label.role <;> simp_all [Role.clock]
    · push Not at pos
      unfold Stopped at hs
      push Not at hs
      obtain ⟨v, u, hu, n, hn⟩ := hs
      exact ⟨v, u, hu, ⟨n, hn⟩, fun w t ht hc => (hc (pos w t ht)).elim⟩
  obtain ⟨v, u, hu, ⟨n, hn⟩, hp⟩ := pick
  obtain ⟨a, b, hb⟩ := List.append_of_mem hu
  have hnd : u ∉ a ++ b := by
    have h' := (List.nodup_append.mp (h.distinct v)).1.of_map Station.pos
    rw [hb] at h'
    exact (List.nodup_cons.mp (List.perm_middle.nodup_iff.mp h')).1
  refine ⟨v, a, b, u, n, hb, hn, by simpa [hn, Role.clock] using h.bound v u hu, ?_, ?_⟩
  · intro t ht
    by_contra h'
    have he : t ∈ (s.scene.cell v).stations := by rw [hb]; exact List.perm_middle.mem_iff.mpr (.tail _ ht)
    exact hnd ((hp v t he h').2 ▸ ht)
  · intro w hw t ht
    by_contra h'
    exact hw (hp w t ht h').1

theorem Valid.perm (h : s.Valid U) (v : V) (ls : List s.St) (hl : (s.scene.cell v).stations.Perm ls) :
    (s.put v ⟨(s.scene.cell v).ports, ls⟩).Valid U := by
  let s' := s.put v ⟨(s.scene.cell v).ports, ls⟩
  have mem (w : V) (u : s.St) : u ∈ (s'.scene.cell w).stations ↔ u ∈ (s.scene.cell w).stations := by
    change u ∈ (update s.scene.cell v ⟨(s.scene.cell v).ports, ls⟩ w).stations ↔ _
    by_cases hv : w = v
    · subst w; simpa using hl.mem_iff.symm
    · simp [hv]
  change s'.Valid U
  refine ⟨?_, ?_, fun w u hu => h.bound w u ((mem w u).mp hu), ?_⟩
  · intro w
    by_cases hv : w = v
    · subst w
      simpa [s', put, Scene.put, Cell.positions] using
        ((hl.map Station.pos).append_right ((s.scene.cell v).ports.map Prod.snd)).nodup_iff.mp
          (h.distinct v)
    · simpa [s', put, Scene.put, hv] using h.distinct w
  · intro w
    obtain ⟨u, hu, he⟩ := h.collector w
    exact ⟨u, (mem w u).mpr hu, he⟩
  · exact fun w u hu hc w' b hb hb' => h.focus w u ((mem w u).mp hu) hc w' b ((mem w' b).mp hb) hb'

private theorem Valid.place (hs : s.Valid U) (v : V) (c : s.Ct) (u : s.St) (n : ℕ)
    (hr : s.Ready v c.stations) (hc : ∃ a ∈ (c.insert u).stations, a.label.role = .collector)
    (hd : (c.insert u).positions.Nodup) (hu : u.label.role.clock ≤ U) :
    ({s.put v (c.insert u) with expired := n}).Valid U := by
  refine valid_of_one ?_ ?_ v u hu ?_
  · intro w
    change (update s.scene.cell v (c.insert u) w).positions.Nodup
    by_cases e : w = v
    · subst w; simpa using hd
    · rw [update_of_ne e]; exact hs.distinct w
  · intro w
    change ∃ a ∈ (update s.scene.cell v (c.insert u) w).stations, a.label.role = .collector
    by_cases e : w = v
    · subst w; rw [update_self]; exact hc
    · rw [update_of_ne e]; exact hs.collector w
  · intro w b hb hn
    change b ∈ (update s.scene.cell v (c.insert u) w).stations at hb
    by_cases e : w = v
    · subst w
      rw [update_self] at hb
      rcases List.mem_cons.mp hb with h|h
      · exact ⟨rfl, h⟩
      · exact (hn (hr.1 _ h)).elim
    · rw [update_of_ne e] at hb
      exact (hn (hr.2 w e _ hb)).elim

theorem Valid.freeze (hs : s.Valid U) (v : V) (c : s.Ct) (u : s.St)
    (hv : s.scene.cell v = c.insert u) (hr : s.Ready v c.stations) :
    (s.freeze v c u).Valid U := by
  unfold Stage.freeze
  apply hs.place v c _ _ hr
  · exact ⟨_, List.mem_cons_self, rfl⟩
  · simpa only [hv, Cell.positions_insert] using hs.distinct v
  · exact Nat.zero_le U

variable [Field F]

theorem Valid.merge (hs : s.Valid U) (v : V) (c : s.Ct) (a b : s.St) (n : ℕ)
    (hv : s.scene.cell v = (c.insert b).insert a) (ha : b.label.role = .active n)
    (hr : s.Ready v (a :: c.stations)) (q : ℤ × ℤ) :
    (s.put v (c.insert (mergeAt a b (a.label.join b.label) q))).Valid U := by
  let y := mergeAt a b (a.label.join b.label) q
  have ready : s.Ready v c.stations := ⟨fun t ht => hr.1 t (.tail _ ht), hr.2⟩
  apply hs.place v c y s.expired ready
  · by_cases h : a.label.role = .collector
    · exact ⟨y, List.mem_cons_self, by simp [y, mergeAt, Surface.merge, Tag.join, h]⟩
    obtain ⟨u, hu, hc⟩ := hs.collector v
    rw [hv] at hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact (h hc).elim
    rcases List.mem_cons.mp hu with rfl|hu
    · simp [ha] at hc
    · exact ⟨u, .tail _ hu, hc⟩
  · have h := hs.distinct v
    rw [hv, Cell.positions_insert, Cell.positions_insert] at h
    exact ((List.Sublist.refl _).cons b.pos |>.cons_cons a.pos).nodup h
  · have h := hs.bound v b (by rw [hv]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    change (a.label.join b.label).role.clock ≤ U
    unfold Tag.join
    split_ifs with he
    · simp [he, Role.clock]
    · exact h

theorem Valid.advance (hs : s.Valid U) (v w : V) (j : E) (L R : s.Sock)
    (u : s.St) (a : Passage P u) (S : Lower F r) (i : a.Branch) (n : ℕ)
    (hv : s.scene.cell v = (L.plug j a.z).insert u) (hw : s.scene.cell w = R.plug j a.y)
    (ne : v ≠ w) (ha : u.label.role = .active n) (hn : n < U) (ready : s.Ready v L.stations)
    (hl : i.2.1.val ∉ (L.plug j a.z).positions) (hr : a.root i.2.2.2 ∉ (R.plug j a.y).positions) :
    (s.advance a v w j L R S i).Valid U := by
  let s' := s.advance a v w j L R S i
  let l : s'.St := a.leaves (Tag.leave s.hidden.length) i
  let z : s'.St := a.arrives (u.label.take s.hidden.length) S i
  let f : Stack X t s'.hidden → Stack X t s.hidden := Prod.fst
  let c (i : V) := if i = v then L.plug j a.z else s.scene.cell i
  have old (k) : (c k).positions.Nodup ∧
      (∃ u ∈ (c k).stations, u.label.role = .collector) ∧ ∀ u ∈ (c k).stations, u.label.role.clock = 0 := by
    by_cases e : k = v
    · subst k
      unfold c; rw [if_pos rfl]
      have h := hs.distinct v
      obtain ⟨p, hp, ht⟩ := hs.collector v
      rw [hv, Cell.positions_insert] at h
      rw [hv] at hp
      rcases List.mem_cons.mp hp with rfl|hp
      · simp [ha] at ht
      · exact ⟨(List.nodup_cons.mp h).2, ⟨p, hp, ht⟩, ready.1⟩
    · unfold c; rw [if_neg e]
      exact ⟨hs.distinct k, hs.collector k, ready.2 k e⟩
  let add (k : V) : List s'.St := if k = v then [l] else if k = w then [z] else []
  have eqn (k : V) : s'.scene.cell k =
      ⟨(c k).ports, add k ++ (c k).stations.map (Station.pull · f id)⟩ := by
    by_cases e : k = v
    · subst k
      simp only [s', Stage.advance, Scene.crossed, update_of_ne ne, update_self, c, add, ↓reduceIte]
      rfl
    by_cases e' : k = w
    · subst k
      simp only [s', Stage.advance, Scene.crossed, update_self, c, add, if_neg e, ↓reduceIte, hw]
      rfl
    simp only [s', Stage.advance, Scene.crossed, update_of_ne e', update_of_ne e, c, add,
      if_neg e, if_neg e']
    rfl
  change s'.Valid U
  refine valid_of_one ?_ ?_ w z ?_ ?_
  · intro k
    rw [eqn]
    have h := (old k).1
    simp only [Cell.positions, List.map_append, List.map_map, Function.comp_def, Station.pull,
      List.append_assoc]
    change ((add k).map Station.pos ++ (c k).positions).Nodup
    by_cases e : k = v
    · subst k
      rw [show add v = [l] by simp [add]]
      change (i.2.1.val :: (c v).positions).Nodup
      exact h.cons (by simpa [c] using hl)
    by_cases e' : k = w
    · subst k
      rw [show add w = [z] by simp [add, e]]
      change (a.root i.2.2.2 :: (c w).positions).Nodup
      exact h.cons (by simpa [c, e, hw] using hr)
    simpa [add, e, e'] using h
  · intro k
    obtain ⟨u, hu, hr⟩ := (old k).2.1
    rw [eqn]
    exact ⟨u.pull f id, List.mem_append_right _ (List.mem_map_of_mem hu), hr⟩
  · change u.label.role.clock + 1 ≤ U
    simpa [ha, Role.clock] using hn
  · intro k b hb hb'
    rw [eqn] at hb
    rcases List.mem_append.mp hb with hm|hm
    · unfold add at hm
      split_ifs at hm with hv' hw'
      · rw [List.mem_singleton.mp hm] at hb'
        exact (hb' rfl).elim
      · exact ⟨hw', List.mem_singleton.mp hm⟩
      · contradiction
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      exact (hb' ((old k).2.2 u hu)).elim

end Stage
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

/-! # Finite choices for interpolation and fresh marks -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset Motion
open scoped Classical
variable {F T V E X : Type} {r t P g H U M N : ℕ}

def window (P g H N : ℕ) := P * N + N + g * (P * N + N + 2 * P * H) + 1

theorem pairs_card {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) {j : ℤ}
    (hj : j ≤ (g * (P * N + N + 2 * P * H) : ℕ)) :
    (pairs P a b j).card ≤ window P g H N := by
  unfold pairs
  dsimp only
  split_ifs with he
  · simp
  apply card_image_le.trans
  apply (card_filter_le _ _).trans
  rw [card_range]
  have e := Nat.mul_le_mul_left P ha
  unfold window
  omega

theorem orders_card {D : F → ℕ} {seams S : Finset F} {collector : F} {L : ℕ}
    (hD : ∀ i, D i ≤ P * N + N) (hL : L ≤ P * N + N + 2 * P * H) (hS : S.card ≤ M) :
    Fintype.card (Σ i : S, Fin (orders seams collector D g L i.val)) ≤ M * window P g H N := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : S, window P g H N := by
      refine sum_le_sum fun i _ => ?_
      rw [Fintype.card_fin]
      have := hD i.val
      have := Nat.mul_le_mul_left g hL
      unfold orders window
      split_ifs <;> omega
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (window P g H N) hS

namespace Cell

variable (c : Cell F r t T E X)

def sites := c.positions.toFinset
def inserts := (c.stations.map Station.pos).toFinset
def seams := (c.ports.map Prod.snd).toFinset

@[simp] theorem sites_eq : c.sites = c.inserts ∪ c.seams := by simp [sites, inserts, seams, positions]
theorem inserts_sub : c.inserts ⊆ c.sites := by rw [sites_eq]; exact subset_union_left
theorem seams_sub : c.seams ⊆ c.sites := by rw [sites_eq]; exact subset_union_right
theorem mem_inserts {u} (h : u ∈ c.stations) : u.pos ∈ c.inserts :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)
theorem mem_seams {i} (h : i ∈ c.ports) : i.2 ∈ c.seams :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)
theorem disjoint (h : c.positions.Nodup) : Disjoint c.inserts c.seams := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact (List.nodup_append.mp h).2.2 x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl

theorem order_bounds (d : E → ℕ) (h : c.bigA d + sumB c.stations ≤ N) :
    c.orderA d ≤ N ∧ c.orderB ≤ N := by
  unfold orderA orderB bigA at *
  omega

theorem sizes (h : c.positions.length ≤ M) : c.sites.card ≤ M :=
  (List.toFinset_card_le _).trans h

end Cell

variable [Field F]
theorem powered_iff (p l : ℕ) [ExpChar F p] (A : Finset F) (x : F) :
    x ^ (p ^ l) ∈ powered (p ^ l) A ↔ x ∈ A := by
  simp only [powered, mem_image, (power_injective p l).eq_iff, exists_eq_right]

/-- Positions for a fresh evaluation exclude the full cell, even
stationary positions that are regular for the particular sphere. -/
def fresh [Fintype F] (s : Finset F) := univ \ s

omit [Field F] in
theorem fresh_size [Fintype F] {s : Finset F} (hs : s.card ≤ M) (h : M * (2 * N + 1) < Fintype.card F) :
    M * (2 * N) < (fresh s).card := by
  rw [fresh, card_sdiff_of_subset (subset_univ s), card_univ]
  rw [mul_add, mul_one] at h
  omega

def breadth (P g H M N K : ℕ) := (M + 1) * window P g H N ^ 2 * (N + 1) * K ^ 2

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

/-! # Isolating a seam in a fixed loopless layout -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset Motion
open scoped Classical
variable {F T V E X : Type} {r t g : ℕ}

namespace Socket

theorem exists_of_mem {c : Cell F r t T E X} {j : E} {z : F} (h : (j, z) ∈ c.ports) :
    ∃ L : Socket F r t T E X, L.plug j z = c := by
  obtain ⟨a, b, e⟩ := List.append_of_mem h
  exact ⟨⟨a, b, c.stations⟩, by simp [plug, ← e]⟩

variable (L : Socket F r t T E X) (j : E) (z : F)

theorem mem : (j, z) ∈ (L.plug j z).ports := by simp [plug]

theorem unused (h : ((L.plug j z).ports.map Prod.fst).Nodup) : Unused j L.base.ports := by
  have e := (List.perm_middle.map Prod.fst).nodup_iff.mp h
  intro k hk h'
  exact (List.nodup_cons.mp e).1 (List.mem_map.mpr ⟨k, hk, h'⟩)

theorem bigA (d : E → ℕ) : (L.plug j z).bigA d = d j + L.base.bigA d := by
  simp only [plug, base, Cell.bigA, portWeight, List.map_append, List.sum_append,
    List.map_cons, List.sum_cons]
  omega

theorem sites : (L.plug j z).sites = insert z L.base.sites := by
  ext k
  simp [plug, base, Cell.sites, Cell.positions]

theorem avoids (hd : (L.plug j z).positions.Nodup) : z ∉ L.base.sites := by
  have h : (L.plug j z).positions.Perm (z :: L.base.positions) := by
    simp only [Cell.positions, plug, base, List.map_append, List.map_cons, ← List.append_assoc]
    exact List.perm_middle
  exact fun h' => (List.nodup_cons.mp (h.nodup_iff.mp hd)).1 (List.mem_toFinset.mp h')

end Socket

theorem Stage.Layout.partner {s : Stage F r t T V E X} {src dst : E → V}
    (hl : s.Layout src dst g) {v : V} {i : E} {z : F} (h : (i, z) ∈ s.ports v) :
    ∃ (w : V) (y : F) (R : s.Sock), v ≠ w ∧ s.scene.cell w = R.plug i y ∧
      (∀ k, k ≠ v → k ≠ w → Unused i (s.ports k)) := by
  have h₁ := (hl.incident v i).mp (List.mem_map.mpr ⟨_, h, rfl⟩)
  let w := if src i = v then dst i else src i
  have e (k : V) : i ∈ (s.ports k).map Prod.fst ↔ k = v ∨ k = w := by
    rw [hl.incident]
    unfold w
    grind
  have ne : v ≠ w := by have := hl.loopless i; unfold w; grind
  obtain ⟨⟨_, y⟩, hy, rfl⟩ := List.mem_map.mp ((e w).mpr (.inr rfl))
  obtain ⟨R, hr⟩ := Socket.exists_of_mem hy
  refine ⟨w, y, R, ne, hr.symm, fun k hv hw a ha he => ?_⟩
  exact ((e k).mp (List.mem_map.mpr ⟨a, ha, he⟩)).elim hv hw

variable [Field F]

theorem Cell.fixed_erase (c : Cell F r t T E X) (p l : ℕ) [ExpChar F p] (z : F)
    (hz : z ∉ c.sites) (S B : Finset F) (hS : c.sites ⊆ S) (hB : c.inserts ⊆ B) :
    c.Fixed (p ^ l) ((powered (p ^ l) S).erase (z ^ (p ^ l))) B := by
  have h (y : F) (hy : y ∈ c.sites) : y ^ (p ^ l) ∈ (powered (p ^ l) S).erase (z ^ (p ^ l)) :=
    mem_erase.mpr ⟨(power_injective p l).ne (fun e => hz (e ▸ hy)), mem_image_of_mem _ (hS hy)⟩
  exact ⟨fun _ hx => h _ (c.seams_sub (c.mem_seams hx)), fun _ hx =>
    ⟨h _ (c.inserts_sub (c.mem_inserts hx)), hB (c.mem_inserts hx)⟩⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

/-! # Productive local changes under the trace on ordinary wires -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage

open Finset Function Motion
open scoped Classical
variable {F T V E X : Type} [Field F] [Fintype V] [Fintype E] {r t P g H U M N : ℕ}
variable {s q : Stage F r t T V E X}

def Gain (s : Stage F r t T V E X) (P g H U : ℕ) (q : Stage F r t T V E X) : Prop :=
  s.Reach P g H U q ∧ q.Valid U ∧ q.potential U < s.potential U

theorem Terms.transfer {f : X → F} {k : ℕ} (h : Terms P (q.Gain P g H U) k f)
    (he : Step P g H U s q) (hle : q.potential U = s.potential U) :
    Terms P (s.Gain P g H U) k f := by
  obtain ⟨I, fi, w, y, hc, hy, hf⟩ := h
  exact ⟨I, fi, w, y, hc, fun i => ⟨(hy i).1.head he, (hy i).2.1, (hy i).2.2.trans_eq hle⟩, hf⟩

theorem freeze_value (v : V) (c : s.Ct) (u : s.St)
    (he : s.scene.cell v = c.insert u) : s.value P = (s.freeze v c u).value P := by
  have e (x : Stack X t s.hidden) : s.scene.value P x = (s.freeze v c u).scene.value P x := by
    unfold Scene.value eval
    apply sum_congr rfl
    intro y _
    refine prod_congr rfl fun k _ => ?_
    by_cases h : k = v
    · subst k
      simp only [freeze, put, Scene.put, update_self, he]
      rfl
    · simp only [freeze, put, Scene.put, update_of_ne h]
  unfold value
  rw [funext e]
  rfl

theorem freeze_terms (hv : s.Valid U) (v : V) (c : s.Ct) (u : s.St)
    (he : s.scene.cell v = c.insert u) (ha : u.label.role = .active U)
    (hr : s.Ready v c.stations) : Terms P (s.Gain P g H U) 1 (s.value P) := by
  rw [freeze_value v c u he]
  exact Terms.one ⟨.single (.expire _ _ _ _ he ha hr), hv.freeze v c u he hr,
    s.potential_expire v c u he ha⟩

def reord (s : Stage F r t T V E X) (v : V) (a b c : List s.St) :=
  s.put v ⟨(s.scene.cell v).ports, b ++ a ++ c⟩

theorem rotate_terms (v : V) (f : Test F r t) (hf : Signed f) (a b c : List s.St)
    (hs : (s.scene.cell v).stations = a ++ b ++ c) {k : ℕ}
    (ht : Terms P ((s.reord v a b c).Gain P g H U) k ((s.reord v a b c).observe P v f)) :
    Terms P (s.Gain P g H U) k (s.observe P v f) := by
  have e : s.observe P v f = fun x => (-1 : F) ^ (sumA a * sumA b + sumB a * sumB b) *
      (s.reord v a b c).observe P v f x := by
    funext x
    unfold observe
    rw [funext (s.scene.rotate v f hf a b c hs), trace_mul]
    rfl
  rw [e]
  have perm : (s.scene.cell v).stations.Perm (b ++ a ++ c) := by
    rw [hs]
    exact List.perm_append_comm.append_right c
  exact (ht.transfer (.perm _ _ _ perm) (s.potential_perm v _ perm)).scale _

theorem merge_terms (p l : ℕ) [ExpChar F p] (hP : P = p ^ l) (hvalid : s.Valid U)
    (v : V) (c : s.Ct) (a b : s.St) (n : ℕ) (hv : s.scene.cell v = (c.insert b).insert a)
    (ha : b.label.role = .active n) (hr : s.Ready v (a :: c.stations))
    (A B : Finset F) (ha' : a.pos ^ P ∈ A) (hb' : a.pos ∈ B) (hm : b.pos ^ P ∉ A) (hm' : b.pos ∉ B)
    (hc : c.Fixed P (A.erase (a.pos ^ P)) (B.erase a.pos)) (j : ℤ)
    (hj : j ≤ if a.label.role = .collector then (g * (energyOf P b + 2 * P * H) : ℕ) else 0) :
    Terms P (s.Gain P g H U) (merges P a b ((s.scene.cell v).orderA s.scene.level)
      (s.scene.cell v).orderB j).card (s.observe P v (coefficient P A B a.pos j)) := by
  subst P
  let I := merges (p ^ l) a b ((s.scene.cell v).orderA s.scene.level) (s.scene.cell v).orderB j
  let z (q : I) := mergeAt a b (a.label.join b.label) q.val
  refine ⟨I, inferInstance, fun _ => 1, fun q => s.put v (c.insert (z q)), by simp [I], ?_, ?_⟩
  · intro q
    exact ⟨.single (.merge _ _ _ _ _ n hv ha hr j _ q.property hj),
      hvalid.merge v c a b n hv ha hr q.val, s.potential_merge _ _ _ _ _ hv ha rfl⟩
  · intro x
    unfold observe
    have h := s.scene.merge p l v c a b hv (a.label.join b.label) A B ha' hb' hm hm' hc j
    rw [funext h, trace_sum]
    simp only [one_mul]
    rfl

theorem cross_terms (p l : ℕ) [ExpChar F p] (hP : P = p ^ l) (hvalid : s.Valid U)
    (v w : V) (j : E) (L R : s.Sock) (u : s.St) (a : Passage P u) (n : ℕ)
    (hv : s.scene.cell v = (L.plug j a.z).insert u) (hw : s.scene.cell w = R.plug j a.y)
    (ne : v ≠ w) (he : s.scene.level j = a.e) (hH : a.H = H) (ha : u.label.role = .active n)
    (hn : n < U) (hr : s.Ready v L.stations)
    (fits : a.Fits L.base R.base s.scene.level) (hl : Unused j L.base.ports) (hr' : Unused j R.base.ports)
    (other : ∀ z, z ≠ v → z ≠ w → Unused j (s.scene.cell z).ports)
    (freshL : ∀ i : a.U, i.val ∉ (L.plug j a.z).positions)
    (freshR : ∀ i : a.V, a.root i ∉ (R.plug j a.y).positions) :
    Terms P (s.Gain P g H U) (Fintype.card a.Branch) (s.observe P v a.coeff) := by
  let S := lowering F r
  let f := a.signed s.scene.level L R p l hP
  have hf := s.scene.cross a v w j L R (Tag.leave s.hidden.length)
    (u.label.take s.hidden.length) p l hP fits ne he hv hw hl hr' other
  refine ⟨a.Branch, inferInstance, f, s.advance a v w j L R S, le_rfl, fun i => ?_, fun x => ?_⟩
  · exact ⟨.single (.cross _ _ _ _ _ _ _ _ _ _ n hv hw ne he hH ha hn hr rfl),
      hvalid.advance v w j L R u a S i n hv hw ne ha hn hr (freshL _) (freshR _),
      s.potential_advance _ _ _ _ _ _ _ _ _ hv hw ne ha hn⟩
  · unfold observe
    rw [funext hf, trace_sum]
    exact sum_congr rfl fun i _ => trace_mul _ _ _ _ _

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Cardinality -/

section
/-! # Polynomial cardinality estimates for local data -/

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
def Poly (f : ℕ → ℕ) := ∃ k : ℕ, ∀ d, f d ≤ (d + 2) ^ k

theorem Poly.const (a : ℕ) : Poly (fun _ => a) :=
  ⟨a, fun _ => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) a)⟩

theorem Poly.var : Poly (fun d => d) := ⟨1, by simp⟩

theorem Poly.add {f g : ℕ → ℕ} (a : Poly f) (b : Poly g) : Poly (fun d => f d + g d) := by
  obtain ⟨i, hi⟩ := a
  obtain ⟨j, hj⟩ := b
  refine ⟨max i j + 1, fun d => ?_⟩
  have hf := (hi d).trans (Nat.pow_le_pow_right (by omega) (le_max_left i j))
  have hg := (hj d).trans (Nat.pow_le_pow_right (by omega) (le_max_right i j))
  rw [pow_succ]
  exact (Nat.add_le_add hf hg).trans (by rw [← Nat.mul_two]; gcongr; omega)

theorem Poly.mul {f g : ℕ → ℕ} (a : Poly f) (b : Poly g) : Poly (fun d => f d * g d) := by
  obtain ⟨i, hi⟩ := a
  obtain ⟨j, hj⟩ := b
  exact ⟨i + j, fun d => by rw [pow_add]; exact Nat.mul_le_mul (hi d) (hj d)⟩

theorem Poly.pow {f : ℕ → ℕ} (a : Poly f) (n : ℕ) : Poly (fun d => f d ^ n) := by
  obtain ⟨i, hi⟩ := a
  exact ⟨i * n, fun d => by rw [pow_mul]; exact Nat.pow_le_pow_left (hi d) _⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
end

/-! # A designated active insertion and its stationary marks -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset Motion
open scoped Classical
variable {F T V E X : Type} {r t P g H U M N : ℕ}

def width (P g H N K : ℕ) := window P g H N * (N + 1) * K ^ 2

structure Move (s : Stage F r t T V E X) where
  atCell : V
  rest : s.Ct
  mover : s.St
  clock : ℕ
  cell : s.scene.cell atCell = rest.insert mover
  role : mover.label.role = .active clock
  ready : s.Ready atCell rest.stations

namespace Move

variable {s : Stage F r t T V E X} (u : Move s)

theorem distinct (hv : s.Valid U) : u.rest.positions.Nodup ∧ u.mover.pos ∉ u.rest.sites := by
  have h := hv.distinct u.atCell
  rw [u.cell, Cell.positions_insert, List.nodup_cons] at h
  exact ⟨h.2, fun e => h.1 (List.mem_toFinset.mp e)⟩

theorem collector (hv : s.Valid U) : ∃ a ∈ u.rest.stations, a.label.role = .collector := by
  obtain ⟨a, ha, h⟩ := hv.collector u.atCell
  rw [u.cell] at ha
  rcases List.mem_cons.mp ha with rfl|ha
  · simp [u.role] at h
  · exact ⟨a, ha, h⟩

theorem room (hr : s.Room M N) :
    u.rest.sites.card ≤ M ∧ u.mover.a + u.mover.b + u.rest.bigA s.scene.level + sumB u.rest.stations ≤ N := by
  obtain ⟨h, k⟩ := hr u.atCell
  rw [u.cell, Cell.positions_insert, List.length_cons] at h
  refine ⟨u.rest.sizes (by omega), ?_⟩
  rw [u.cell] at k
  simp only [Cell.bigA, Cell.insert, sumA, sumB, List.map_cons, List.sum_cons] at k ⊢
  omega

def threshold (P H : ℕ) := energyOf P u.mover + 2 * P * H

theorem threshold_le (hr : s.Room M N) : u.threshold P H ≤ P * N + N + 2 * P * H := by
  have h := (u.room hr).2
  have e := Nat.mul_le_mul_left P (by omega : u.mover.a ≤ N)
  unfold threshold energyOf
  omega

variable [Field F]

def order (P : ℕ) := poleOrder P ((s.scene.cell u.atCell).orderA s.scene.level)
  (s.scene.cell u.atCell).orderB u.rest.inserts

omit [Field F] in
theorem order_le (hr : s.Room M N) (z : F) : u.order P z ≤ P * N + N := by
  obtain ⟨h₁, h₂⟩ := (s.scene.cell u.atCell).order_bounds s.scene.level (hr u.atCell).2
  have h := Nat.mul_le_mul_left P h₁
  unfold order poleOrder
  split_ifs <;> omega

def test (P : ℕ) (z : F) (j : ℤ) : Test F r t := coefficient P (powered P u.rest.sites) u.rest.inserts z j

end Move
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

/-! # Selecting the destination of an insertion collision -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset Function Motion Stage
open scoped Classical
variable {F T V E X : Type} {r t P g H U M N : ℕ} {s : Stage F r t T V E X}

theorem Stage.Room.perm (h : s.Room M N) (v : V) (ls : List s.St) (hl : (s.scene.cell v).stations.Perm ls) :
    (s.put v ⟨(s.scene.cell v).ports, ls⟩).Room M N := by
  intro w
  by_cases hv : w = v
  · subst w
    have hA := (hl.map Station.a).sum_eq
    have hB := (hl.map Station.b).sum_eq
    have hn := hl.length_eq
    simpa only [put, Scene.put, update_self, Cell.positions, List.length_append, List.length_map,
      Cell.bigA, sumA, sumB, hA, hB, hn] using h v
  · simpa only [put, Scene.put, update_of_ne hv] using h w

variable [Field F] [Fintype V] [Fintype E]

theorem Move.absorb (u : Move s) (p l : ℕ) [ExpChar F p]
    (hv : s.Valid U) (hr : s.Room M N) (a : s.St) (ha : a ∈ u.rest.stations) (j : ℤ)
    (hj : j ≤ if a.label.role = .collector then (g * u.threshold (p ^ l) H : ℕ) else 0) :
    Terms (p ^ l) (s.Gain (p ^ l) g H U) (width (p ^ l) g H N (M * (2 * N) + 1))
      (s.observe (p ^ l) u.atCell (u.test (p ^ l) a.pos j)) := by
  let P := p ^ l
  obtain ⟨ls, rs, hc⟩ := List.append_of_mem ha
  let c : s.Ct := ⟨u.rest.ports, ls ++ rs⟩
  let n := s.reord u.atCell (u.mover :: ls) [a] rs
  have hk : (s.scene.cell u.atCell).stations = (u.mover :: ls) ++ [a] ++ rs := by
    simp [u.cell, Cell.insert, hc]
  have perm : (s.scene.cell u.atCell).stations.Perm ([a] ++ (u.mover :: ls) ++ rs) := by
    rw [hk]
    exact List.perm_append_comm.append_right rs
  have hv' : n.Valid U := hv.perm _ _ perm
  have hr' : n.Room M N := hr.perm _ _ perm
  have e : n.scene.cell u.atCell = (c.insert u.mover).insert a := by
    simp [n, reord, put, Scene.put, u.cell, c, Cell.insert]
  have ready : n.Ready u.atCell (a :: c.stations) := by
    constructor
    · intro b hb
      apply u.ready.1
      rw [hc]
      exact List.perm_middle.mem_iff.mpr hb
    · intro w hw b hb
      apply u.ready.2 w hw
      simp only [n, reord, put, Scene.put, update_of_ne hw] at hb
      exact hb
  have he : u.rest.positions.Perm (a.pos :: c.positions) := by
    simp only [Cell.positions, hc, c, List.map_append, List.map_cons, List.append_assoc,
      List.cons_append]
    exact List.perm_middle
  have h₁ : a.pos ∉ c.sites := fun h =>
    (List.nodup_cons.mp (he.nodup_iff.mp (u.distinct hv).1)).1 (List.mem_toFinset.mp h)
  have h₂ : c.sites ⊆ u.rest.sites := fun i hi =>
    List.mem_toFinset.mpr (he.mem_iff.mpr (.tail _ (List.mem_toFinset.mp hi)))
  have h₃ : c.inserts ⊆ u.rest.inserts.erase a.pos := by
    intro z hz
    refine mem_erase.mpr ⟨fun h => h₁ (h ▸ c.inserts_sub hz), ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    apply u.rest.mem_inserts
    rw [hc]
    exact List.perm_middle.mem_iff.mpr (.tail _ hi)
  let A := powered P u.rest.sites
  let B := u.rest.inserts
  have aB : a.pos ∈ B := u.rest.mem_inserts ha
  have old := merge_terms p l rfl hv' u.atCell c a u.mover u.clock e u.role ready A B
    (mem_image_of_mem _ (u.rest.inserts_sub aB)) aB
    ((powered_iff p l _ _).not.mpr (u.distinct hv).2)
    (fun h => (u.distinct hv).2 (u.rest.inserts_sub h))
    (c.fixed_erase p l a.pos h₁ _ _ h₂ h₃) j hj
  refine rotate_terms u.atCell _ (coefficient_signed _ _ _ _ _) _ _ _ hk (old.mono ?_)
  have bound : j ≤ (g * (P * N + N + 2 * P * H) : ℕ) := by
    have ht := Nat.mul_le_mul_left g (u.threshold_le (P := P) (H := H) hr)
    unfold P at *
    split_ifs at hj <;> omega
  obtain ⟨hA, hB⟩ := (n.scene.cell u.atCell).order_bounds n.scene.level (hr' u.atCell).2
  refine (card_filter_le _ _).trans ((pairs_card hA hB bound).trans ?_)
  unfold width
  exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by positivity))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

/-! # Availability and size of a seam crossing -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset Motion Stage
open scoped Classical
variable {F T V E X : Type} [Field F] [Fintype F] [Fintype E] [Fintype V]
  {r t P g H U M N : ℕ} {s : Stage F r t T V E X}

omit [Field F] [Fintype F] in
theorem hop_card (d e m : ℕ) (j : ℤ) (A B : Finset F) (K : ℕ)
    (ha : A.card ≤ K) (hb : B.card ≤ K) (hd : d ≤ N) (hm : m ≤ N) (hj : j ≤ 0) :
    Fintype.card (Hop P d e m j A B) ≤ width P g H N K := by
  have h : (crossings P d e m j).card ≤ window P g H N :=
    (card_filter_le _ _).trans (pairs_card hd (Nat.zero_le _) (hj.trans (Int.natCast_nonneg _)))
  simp only [Hop, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  calc
    _ ≤ window P g H N * (K * ((N + 1) * K)) :=
      Nat.mul_le_mul h (Nat.mul_le_mul ha (Nat.mul_le_mul (Nat.succ_le_succ hm) hb))
    _ = _ := by unfold width; ring

theorem Move.exit (u : Move s) (p l : ℕ) [ExpChar F p] {src dst : E → V}
    (hl : s.Layout src dst g) (hv : s.Valid U) (hr : s.Room M N) (hc : u.clock < U)
    (hs : M * (2 * N + 1) < Fintype.card F) (i : E) (z : F) (hi : (i, z) ∈ u.rest.ports)
    (j : ℤ) (hj : u.threshold (p ^ l) H ≤ -j) :
    Terms (p ^ l) (s.Gain (p ^ l) g H U) (width (p ^ l) g H N (M * (2 * N) + 1))
      (s.observe (p ^ l) u.atCell (u.test (p ^ l) z j)) := by
  let P := p ^ l
  have hi' : (i, z) ∈ s.ports u.atCell := by unfold ports; rw [u.cell]; exact hi
  obtain ⟨w, y, R, ne, hw, other⟩ := hl.partner hi'
  obtain ⟨L, hL⟩ := Socket.exists_of_mem hi
  let A := u.rest.sites
  let B := u.rest.inserts
  let C := (s.scene.cell w).sites
  have vz : z ∈ u.rest.seams := u.rest.mem_seams hi
  have vy : y ∈ C := by unfold C; rw [hw, Socket.sites]; exact mem_insert_self _ _
  have hz : z ∉ B := disjoint_right.mp (u.rest.disjoint (u.distinct hv).1) vz
  have hA : A.card ≤ M := (u.room hr).1
  have hB : B.card ≤ M := (card_le_card u.rest.inserts_sub).trans hA
  have hC : C.card ≤ M := (s.scene.cell w).sizes (hr w).1
  obtain ⟨U', hu', hcu⟩ := exists_subset_card_eq (Nat.succ_le_of_lt (fresh_size hA hs))
  obtain ⟨W', hw', hcw⟩ := exists_subset_card_eq (Nat.succ_le_of_lt (fresh_size hC hs))
  let V' := powered P W'
  have hcv : V'.card = M * (2 * N) + 1 := (card_image_of_injective _ (power_injective p l)).trans hcw
  have hAf : M * (2 * N) < U'.card := by omega
  have hCf : M * (2 * N) < V'.card := by omega
  have bound₁ : u.mover.a + u.mover.b + (s.scene.level i + L.base.bigA s.scene.level) +
      sumB L.stations ≤ N := by
    have h := (u.room hr).2
    rw [← hL, Socket.bigA] at h
    exact h
  have bound₂ : s.scene.level i + R.base.bigA s.scene.level ≤ N := by
    have h := (hr w).2
    rw [hw, Socket.bigA] at h
    omega
  choose f hf hf' using fun j : V' => mem_image.mp j.property
  let a : Passage P u.mover :=
    { z := z, y := y, A := powered P A, B := B, C := powered P C, U := U', V := V'
      root := f, hroot := hf'
      hz := mem_image_of_mem _ (u.rest.seams_sub vz)
      hy := mem_image_of_mem _ vy
      hb := hz
      hu := (powered_iff p l A _).not.mpr (u.distinct hv).2
      hu' := fun h => (u.distinct hv).2 (u.rest.inserts_sub h)
      hU := disjoint_left.mpr fun k hk e => (mem_sdiff.mp (hu' hk)).2 (u.rest.inserts_sub e)
      hV := disjoint_left.mpr (by
        intro k hk e
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hk
        exact (mem_sdiff.mp (hw' hy)).2 ((powered_iff p l C y).mp e))
      e := s.scene.level i, a := L.base.bigA s.scene.level, b := sumB L.stations
      c := R.base.bigA s.scene.level
      sizeU := (Nat.mul_le_mul hB (by omega)).trans_lt hAf
      sizeV := (Nat.mul_le_mul (card_image_le.trans hC) (by omega)).trans_lt hCf
      H := H, j := j, low := hj }
  have fits : a.Fits L.base R.base s.scene.level := by
    refine ⟨?_, ⟨R.base.inserts, ?_⟩, rfl, rfl, rfl⟩
    · have e : A = insert z L.base.sites := by unfold A; rw [← hL, Socket.sites]
      have hz := L.avoids i z (hL.symm ▸ (u.distinct hv).1)
      exact L.base.fixed_erase p l z hz A B (by rw [e]; exact subset_insert _ _)
        (by unfold B; rw [← hL]; rfl)
    · have e : C = insert y R.base.sites := by unfold C; rw [hw, Socket.sites]
      have hy := R.avoids i y (hw ▸ hv.distinct w)
      exact R.base.fixed_erase p l y hy C R.base.inserts (by rw [e]; exact subset_insert _ _) Subset.rfl
  have vhere : s.scene.cell u.atCell = (L.plug i z).insert u.mover := by rw [hL, u.cell]
  have vl : Unused i L.base.ports := L.unused i z (by
    have h := hl.unique u.atCell; rw [ports, vhere] at h; exact h)
  have vr : Unused i R.base.ports := R.unused i y (by
    have h := hl.unique w; rw [ports, hw] at h; exact h)
  have ready : s.Ready u.atCell L.stations := by
    have h := u.ready; rw [← hL] at h; exact h
  have old := cross_terms (g := g) p l rfl hv u.atCell w i L R u.mover a u.clock
    vhere hw ne rfl rfl u.role hc ready fits vl vr other
    (fun k hk => (mem_sdiff.mp (hu' k.2)).2 (List.mem_toFinset.mpr (hL ▸ hk)))
    (fun k hk => (mem_sdiff.mp (hw' (hf k))).2 (List.mem_toFinset.mpr (hw.symm ▸ hk)))
  apply old.mono
  exact hop_card ((s.scene.level i + u.mover.a + L.base.bigA s.scene.level) / 2)
    (s.scene.level i) u.mover.a j U' V' _ hcu.le hcv.le (by omega) (by omega) (by omega)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

/-! # One productive step at any active insertion -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset Motion Stage
open scoped Classical
variable {F T V E X : Type} [Field F] [Fintype F] [Fintype E] [Fintype V]
  {r t g H U M N : ℕ} {s : Stage F r t T V E X} {src dst : E → V}

/-- The number of branches in one step is bounded independently of the
actual field cardinality. -/
def branches (P g H M N : ℕ) := breadth P g H M N (M * (2 * N) + 1)

theorem branches_pos (P g H M N : ℕ) : 0 < branches P g H M N := by
  unfold branches breadth window
  positivity

theorem Move.run (u : Move s) (p l : ℕ) [ExpChar F p] (hl : s.Layout src dst g)
    (hv : s.Valid U) (hr : s.Room M N) (hs : M * (2 * N + 1) < Fintype.card F) :
    Terms (p ^ l) (s.Gain (p ^ l) g H U) (branches (p ^ l) g H M N) (s.value (p ^ l)) := by
  let P := p ^ l
  let K := M * (2 * N) + 1
  by_cases old : u.clock = U
  · exact (freeze_terms hv u.atCell u.rest u.mover u.cell (u.role.trans (by rw [old])) u.ready).mono
      (branches_pos _ _ _ _ _)
  have ht : u.clock < U := by
    have he := hv.bound u.atCell u.mover (by rw [u.cell]; exact List.mem_cons_self)
    rw [u.role] at he
    exact lt_of_le_of_ne he old
  obtain ⟨c, hc, hc'⟩ := u.collector hv
  let Z := u.rest.sites
  let B := u.rest.inserts
  let D := u.rest.seams
  have cz : c.pos ∈ Z := u.rest.inserts_sub (u.rest.mem_inserts hc)
  have cd : c.pos ∉ D := disjoint_left.mp (u.rest.disjoint (u.distinct hv).1) (u.rest.mem_inserts hc)
  have hd : D.card ≤ g := by
    have e := hl.degree u.atCell
    rw [ports, u.cell] at e
    exact (List.toFinset_card_le _).trans ((List.length_map _).le.trans e)
  let L := u.threshold P H
  obtain ⟨w, hw⟩ := s.scene.reconstruct p l u.atCell Z B D u.rest.inserts_sub u.rest.seams_sub
    c.pos cz cd g L hd u.mover.pos (u.distinct hv).2 (by
      rw [u.cell]; intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact .inl rfl
      · exact .inr (u.rest.mem_inserts ha)) (by
      rw [u.cell]; exact fun _ h => u.rest.seams_sub (u.rest.mem_seams h))
  let I := Σ y : Z, Fin (orders D c.pos (u.order P) g L y.val)
  let order (i : I) : ℤ := (i.2.val : ℤ) - u.order P i.1.val
  let term (i : I) := s.observe P u.atCell (u.test P i.1.val (order i))
  have eqn : s.value P = fun x => ∑ i : I, w i * term i x := by
    funext x
    unfold value
    rw [funext hw, trace_sum]
    exact sum_congr rfl fun i _ => trace_mul _ _ _ _ _
  have inter (i : I) : Terms P (s.Gain P g H U) (width P g H N K) (term i) := by
    let z := i.1.val
    have hi : i.2.val < orders D c.pos (u.order P) g L z := i.2.isLt
    change Terms _ _ _ (s.observe P u.atCell (u.test P z (order i)))
    by_cases seam : z ∈ D
    · have he : (L : ℤ) ≤ -(order i) := by
        conv at hi => rhs; rw [orders, if_pos seam]
        dsimp only [order, z] at *
        omega
      obtain ⟨⟨j, y⟩, hj, hy⟩ := List.mem_map.mp (List.mem_toFinset.mp seam)
      exact u.exit p l hl hv hr ht hs j z (hy ▸ hj) _ he
    conv at hi => rhs; rw [orders, if_neg seam]
    by_cases dest : z = c.pos
    · rw [if_pos dest] at hi
      have he : order i ≤ (g * L : ℕ) := by dsimp only [order, z] at *; omega
      rw [dest]
      exact u.absorb p l hv hr c hc _ (by rw [if_pos hc']; exact he)
    rw [if_neg dest] at hi
    have he : order i ≤ 0 := by dsimp only [order, z] at *; omega
    have hz : z ∈ B := by
      have hz : z ∈ u.rest.sites := i.1.property
      rw [Cell.sites_eq] at hz
      exact (mem_union.mp hz).resolve_right seam
    obtain ⟨a, ha, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    rw [← heq]
    exact u.absorb p l hv hr a ha _ (by split_ifs <;> omega)
  have bound : Fintype.card I ≤ M * window P g H N :=
    orders_card (u.order_le hr) (u.threshold_le hr) (u.room hr).1
  rw [eqn]
  refine (Terms.combine w term inter).mono ?_
  calc
    _ ≤ (M + 1) * window P g H N * width P g H N K :=
      Nat.mul_le_mul_right _ (bound.trans (Nat.mul_le_mul_right _ (Nat.le_succ M)))
    _ = _ := by unfold branches breadth width K P; ring

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

/-!
# Elimination of all active insertions

Each productive step lowers an integer potential. The bound counts
only outer choices. All seam states and ordinary residue indices
remain inside the terms.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage

open Finset
open scoped Classical
variable {F T V E X : Type} [Field F] [Fintype F] [Fintype V] [Fintype E]
  {r t g H U M N : ℕ} {src dst : E → V} (s : Stage F r t T V E X)

private theorem one_step (p l : ℕ) [ExpChar F p] (hl : s.Layout src dst g)
    (hv : s.Valid U) (hr : s.Room M N) (hs : M * (2 * N + 1) < Fintype.card F)
    (active : ¬s.Stopped) :
    Terms (p ^ l) (s.Gain (p ^ l) g H U) (branches (p ^ l) g H M N) (s.value (p ^ l)) := by
  obtain ⟨v, a, b, u, n, hc, ha, _, hk⟩ := hv.choose active
  let y := s.reord v a [u] b
  have perm : (s.scene.cell v).stations.Perm ([u] ++ a ++ b) := by
    rw [hc]
    exact List.perm_middle
  have step : s.Step (p ^ l) g H U y := .perm s v _ perm
  have valid : y.Valid U := hv.perm v _ perm
  have room : y.Room M N := hr.perm v _ perm
  let c : y.Ct := ⟨(s.scene.cell v).ports, a ++ b⟩
  have he : y.scene.cell v = c.insert u := by simp [y, reord, put, Scene.put, Cell.insert, c]
  have ready : y.Ready v c.stations := by
    refine ⟨hk.1, fun w hw t ht => hk.2 w hw t ?_⟩
    simp only [y, reord, put, Scene.put, Function.update_of_ne hw] at ht
    exact ht
  let m : Move y := ⟨v, c, u, n, he, ha, ready⟩
  have go := m.run (H := H) p l (step.layout hl) valid room hs
  rw [← observe_forms y v] at go
  rw [← observe_forms s v]
  exact rotate_terms v forms forms_signed a [u] b (by simpa using hc) go

/-- Eliminate every mover, uniformly over ordinary inputs. The local
room requirement follows from the initial bounds in `Reach.room`. -/
theorem complete (p l : ℕ) [ExpChar F p] (hl : s.Layout src dst g) (hv : s.Valid U)
    (room : ∀ y, s.Reach (p ^ l) g H U y → y.Room M N) (hF : M * (2 * N + 1) < Fintype.card F) :
    Terms (p ^ l) (fun y => s.Reach (p ^ l) g H U y ∧ y.Valid U ∧ y.Stopped)
      (branches (p ^ l) g H M N ^ s.potential U) (s.value (p ^ l)) := by
  let P := p ^ l
  let good (y) := s.Reach P g H U y ∧ y.Valid U ∧ y.Stopped
  let k := branches P g H M N
  have hk : 0 < k := branches_pos _ _ _ _ _
  have layout (y) (h : s.Reach P g H U y) : y.Layout src dst g := by
    induction h with
    | refl => exact hl
    | tail _ h ih => exact h.layout ih
  have go (n : ℕ) (y : Stage F r t T V E X) (hy : s.Reach P g H U y) (valid : y.Valid U)
      (hdecr : y.potential U ≤ n) : Terms P good (k ^ n) (y.value P) := by
    induction n using Nat.strong_induction_on generalizing y with
    | h n ih =>
      by_cases stop : y.Stopped
      · exact (Terms.one (good := good) ⟨hy, valid, stop⟩).mono (pow_pos hk _)
      obtain ⟨I, fi, c, z, hc, hz, he⟩ :=
        y.one_step (H := H) p l (layout y hy) valid (room y hy) hF stop
      cases n with
      | zero =>
        have e (i : I) : False := by have := (hz i).2.2; omega
        have : IsEmpty I := ⟨e⟩
        exact ⟨I, fi, c, z, by simp, fun i => (e i).elim, he⟩
      | succ n =>
        have h (i : I) : Terms P good (k ^ n) ((z i).value P) := by
          obtain ⟨reach, hv, lt⟩ := hz i
          exact ih n (by omega) (z i) (hy.trans reach) hv (by omega)
        rw [funext he, pow_succ']
        exact (Terms.combine c _ h).mono (Nat.mul_le_mul_right _ hc)
  exact go _ s .refl hv le_rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
end

/-!
# Scales of one local concentration

The accuracy parameter `q` sets the private-wire rate. There are `d*b`
public species and `d` private ones. Their ratio `b` equals the
Frobenius power `P` times `q^4`. Only the number of blocks `d`
grows with the input scale `T`.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale

open Routing.Private

def q (ℓ D : ℕ) := D ^ (ℓ + 32)
def size (ℓ D : ℕ) := q ℓ D ^ 8
def chunks (ℓ D : ℕ) := q ℓ D ^ 2
def probes (ℓ D : ℕ) := 1600 * D * size ℓ D
def energy (ℓ D R : ℕ) := R * size ℓ D ^ 2
def budget (g : ℕ) := 10000000 * (1 + 4 * g) * (energyConstant + 1)
def rate (ℓ D : ℕ) := 1 / (4 * (q ℓ D : ℝ))

/-- Enough distinct points for all original and auxiliary marks. -/
def slots (ℓ D g : ℕ) := 100 * D + 2 * g + probes ℓ D + 1

def room (ℓ D g : ℕ) := slots ℓ D g + budget g * D ^ 2
def depth (ℓ D g m R : ℕ) := budget g * D ^ 2 * m * energy ℓ D R

structure Scales (g ℓ D T P b d : ℕ) : Prop where
  large : 2 * budget g ≤ D
  pos : 0 < P
  block : b = P * q ℓ D ^ 4
  divides : chunks ℓ D ∣ d
  many : q ℓ D ^ 4 ≤ d * b
  lower : d * b * size ℓ D ≤ T
  upper : T ≤ 2 * (d * b * size ℓ D)

theorem budget_large (g : ℕ) : 10000000 ≤ budget g := by
  unfold budget
  calc
    10000000 = 10000000 * 1 * 1 := by norm_num
    _ ≤ _ := by gcongr <;> omega

namespace Scales
variable {g ℓ D T P b d : ℕ} (h : Scales g ℓ D T P b d)
include h

theorem bound : 10000000 ≤ D := (budget_large _).trans ((Nat.le_mul_of_pos_left _ (by decide)).trans h.large)
theorem Dpos : 0 < D := lt_of_lt_of_le (by decide) h.bound
theorem Dle : D ≤ q ℓ D := by
  simpa only [q, pow_one] using Nat.pow_le_pow_right h.Dpos (by omega : 1 ≤ ℓ + 32)
theorem qpos : 0 < q ℓ D := h.Dpos.trans_le h.Dle
theorem apos : 0 < size ℓ D := pow_pos h.qpos _
theorem Mpos : 0 < chunks ℓ D := pow_pos h.qpos _
theorem Rpos : 0 < d * b := (pow_pos h.qpos _).trans_le h.many
theorem Tpos : 0 < T := (Nat.mul_pos h.Rpos h.apos).trans_le h.lower
theorem Hpos : 0 < energy ℓ D (d * b) := Nat.mul_pos h.Rpos (pow_pos h.apos _)
theorem rate_pos : 0 < rate ℓ D := by have := h.qpos; unfold rate; positivity

theorem smallR : d * b * D ^ 2 ≤ T := by
  refine (Nat.mul_le_mul_left _ ?_).trans h.lower
  exact (Nat.pow_le_pow_left h.Dle 2).trans (Nat.pow_le_pow_right h.qpos (by decide))

theorem smallH : energy ℓ D (d * b) ≤ T * size ℓ D := by
  simpa only [energy, pow_two, mul_assoc] using Nat.mul_le_mul_right (size ℓ D) h.lower

theorem smallM : chunks ℓ D ≤ d * b :=
  (Nat.pow_le_pow_right h.qpos (by decide : 2 ≤ 4)).trans h.many

omit h in
theorem overhead : energyConstant + 1 ≤ budget g := by
  unfold budget
  apply Nat.le_mul_of_pos_left
  positivity

theorem degree : 2 * g ≤ D := by
  have hl := h.large
  have : 10000000 * (1 + 4 * g) ≤ budget g := Nat.le_mul_of_pos_right _ (by omega)
  omega

end Scales
end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
end

/-! # Polynomial bounds for the local expansion at one occupied cell -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale

open Sphere.Surface Routing.Private

def initialChoices (ℓ D b d : ℕ) := ((d * b + 1) * (d * (energyConstant * b ^ 2) + 1)) ^ probes ℓ D
def moveChoices (g ℓ D m b d : ℕ) :=
  branches m (2 * g) (energy ℓ D (d * b)) (room ℓ D g) (depth ℓ D g m (d * b)) ^
    ((2 + 2 * D ^ 5) * (100 * D + probes ℓ D + 1))
def finalChoices (g ℓ D m b d : ℕ) :=
  (depth ℓ D g m (d * b) + 1) ^ (chunks ℓ D * (2 * g + 2 * room ℓ D g))

private theorem polynomial (g ℓ D m b : ℕ) :
    Poly (fun d => room ℓ D g * (2 * depth ℓ D g m (d * b) + 1) + 1 +
      initialChoices ℓ D b d * moveChoices g ℓ D m b d * finalChoices g ℓ D m b d) := by
  let M := room ℓ D g
  let H d := energy ℓ D (d * b)
  let N d := depth ℓ D g m (d * b)
  have he : Poly H := (Poly.var.mul (.const b)).mul (.const _)
  have hd : Poly N := (Poly.const _).mul he
  have hf : Poly (fun d => M * (2 * N d + 1) + 1) :=
    ((Poly.const M).mul (((Poly.const 2).mul hd).add (.const 1))).add (.const 1)
  have h₁ : Poly (initialChoices ℓ D b) :=
    (((Poly.var.mul (.const b)).add (.const 1)).mul
      ((Poly.var.mul (.const _)).add (.const 1))).pow _
  have hr : Poly (fun d => m * N d + N d) := ((Poly.const m).mul hd).add hd
  have hw : Poly (fun d => window m (2 * g) (H d) (N d)) :=
    (hr.add ((Poly.const _).mul (hr.add ((Poly.const _).mul he)))).add (.const 1)
  have hk : Poly (fun d => M * (2 * N d) + 1) :=
    ((Poly.const M).mul ((Poly.const 2).mul hd)).add (.const 1)
  have h₂ : Poly (moveChoices g ℓ D m b) :=
    ((((Poly.const (M + 1)).mul (hw.pow 2)).mul (hd.add (.const 1))).mul (hk.pow 2)).pow _
  have h₃ : Poly (finalChoices g ℓ D m b) := (hd.add (.const 1)).pow _
  exact hf.add ((h₁.mul h₂).mul h₃)

theorem choice_bound (g ℓ D m b : ℕ) :
    ∃ A : ℕ, ∀ {T d : ℕ}, Scales g ℓ D T m b d →
      room ℓ D g * (2 * depth ℓ D g m (d * b) + 1) < A * (1 + T) ^ A ∧
      initialChoices ℓ D b d * moveChoices g ℓ D m b d * finalChoices g ℓ D m b d ≤
        2 ^ (A * (1 + Nat.clog 2 (T + 1))) := by
  obtain ⟨k, hk⟩ := polynomial g ℓ D m b
  refine ⟨2 ^ k, fun {T d} sc => ?_⟩
  have ht : d ≤ T := by
    have := sc.Rpos
    exact (Nat.le_mul_of_pos_right d (Nat.pos_of_mul_pos_left sc.Rpos)).trans
      ((Nat.le_mul_of_pos_right _ sc.apos).trans sc.lower)
  have ub := (hk d).trans (Nat.pow_le_pow_left (by omega : d + 2 ≤ 2 * (1 + T)) k)
  have hb : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  constructor
  · have h : (2 * (1 + T)) ^ k ≤ 2 ^ k * (1 + T) ^ (2 ^ k) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb)
    exact (Nat.lt_of_succ_le (Nat.le_add_right _ _)).trans_le (ub.trans h)
  · refine (Nat.le_add_left _ _).trans (ub.trans ?_)
    calc
      _ ≤ (2 ^ (1 + Nat.clog 2 (T + 1))) ^ k := by
        apply Nat.pow_le_pow_left
        rw [pow_add, pow_one, Nat.add_comm 1 T]
        exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
      _ ≤ _ := by rw [← pow_mul, Nat.mul_comm]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hb)

end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
end

/-!
# Choosing a field and block sizes

The planting field, positions, Frobenius power and block size can all
be fixed before the width tends to infinity. Rounding the number of
blocks to a multiple of the chunk count loses at most half the width.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale

open Filter Finset Sphere

private theorem large_subfield (k : Type) [Field k] [Finite k] (M : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra k F)
      (_ : Algebra F (AlgebraicClosure k)), M ≤ Fintype.card F := by
  classical
  let x : Fin M ↪ AlgebraicClosure k := Fin.valEmbedding.trans (Infinite.natEmbedding _)
  let K := IntermediateField.adjoin k (Set.range x)
  have : Finite (Set.range x) := Set.finite_range _ |>.to_subtype
  have : Module.Finite k K := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : Finite K := Module.finite_of_finite k
  let _ : Fintype K := Fintype.ofFinite K
  let f (i : Fin M) : K := ⟨x i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
    by simpa using Fintype.card_le_of_injective f (fun _ _ h => x.injective (congrArg Subtype.val h))⟩

variable {g ℓ D : ℕ}

private theorem scales_eventual (large : 2 * budget g ≤ D)
    (P b : ℕ) (hp : 0 < P) (hb : b = P * q ℓ D ^ 4) (d₀ : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∃ d ≥ d₀, Scales g ℓ D T P b d := by
  have hd : 0 < D := by have := budget_large g; omega
  have hq : 0 < q ℓ D := pow_pos hd _
  have ha : 0 < size ℓ D := pow_pos hq _
  have hm : 0 < chunks ℓ D := pow_pos hq _
  have hb' : 0 < b := by rw [hb]; positivity
  let v := chunks ℓ D * b * size ℓ D
  have hv : 0 < v := by unfold v; positivity
  filter_upwards [eventually_ge_atTop ((d₀ + 1) * v)] with T hT
  have h : d₀ + 1 ≤ T / v := (Nat.le_div_iff_mul_le hv).mpr hT
  let d := chunks ℓ D * (T / v)
  have h₀ : d₀ + 1 ≤ d := h.trans (Nat.le_mul_of_pos_left _ hm)
  have he : d * b * size ℓ D = T / v * v := by unfold d v; ring
  refine ⟨d, by omega, large, hp, hb, ⟨T / v, rfl⟩, ?_, ?_, ?_⟩
  · exact (show q ℓ D ^ 4 ≤ b by rw [hb]; exact Nat.le_mul_of_pos_left _ hp).trans
      (Nat.le_mul_of_pos_left b (by omega))
  · rw [he]; exact Nat.div_mul_le_self _ _
  · rw [he]
    have hh := Nat.le_mul_of_pos_left v (by omega : 0 < T / v)
    have := Nat.div_add_mod' T v
    have := Nat.mod_lt T hv
    omega

def Ready (F : Type) [Field F] (ℓ D g P b d : ℕ) : Prop :=
  ∀ (B T E X : Type) (_ : Field B) (_ : Algebra F B) (u : Template F B T E X (d * b)),
    (∑ i, 4 * u.width i) ≤ probes ℓ D → u.stations ≤ 100 * D → u.ports ≤ 2 * g →
    Nonempty (u.Patch P (probes ℓ D) (rate ℓ D))

theorem choose (k : Type) [Field k] [Finite k] (sync : Prices.SharedPrice (AlgebraicClosure k))
    (large : 2 * budget g ≤ D) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra k F)
      (p l b : ℕ) (_ : CharP F p) (_ : Fact p.Prime),
      ∀ᶠ T : ℕ in atTop, ∃ d, Scales g ℓ D T (p ^ l) b d ∧ Ready F ℓ D g (p ^ l) b d := by
  have hd : 0 < D := by have := budget_large g; omega
  have hq : 0 < q ℓ D := pow_pos hd _
  have ha : 0 < size ℓ D := pow_pos hq _
  have : NeZero (probes ℓ D) := ⟨by unfold probes; positivity⟩
  obtain ⟨F, _, _, _, _, hF⟩ := large_subfield k (slots ℓ D g)
  obtain ⟨p, hp⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨b₀, hb⟩ := eventually_atTop.mp
    (Template.patches (F := F) (n := probes ℓ D) sync (show 0 < rate ℓ D by unfold rate; positivity))
  let b := p ^ b₀ * q ℓ D ^ 4
  have hp' : 0 < p := (Fact.out : p.Prime).pos
  have big : b₀ ≤ b := (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)).trans (Nat.le_mul_of_pos_right _ (pow_pos hq _))
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp (hb b big)
  refine ⟨F, inferInstance, inferInstance, inferInstance, p, b₀, b, hp, inferInstance, ?_⟩
  filter_upwards [scales_eventual large _ b (pow_pos hp' b₀) rfl d₀] with T hT
  obtain ⟨d, hd, hs⟩ := hT
  refine ⟨d, hs, ?_⟩
  intro B V E X _ _ u hw hu hv
  apply hd₀ d hd _ ?_ B V E X inferInstance inferInstance u hw (by unfold slots at hF; omega)
  exact (iterateFrobenius F p b₀).injective

end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
end


