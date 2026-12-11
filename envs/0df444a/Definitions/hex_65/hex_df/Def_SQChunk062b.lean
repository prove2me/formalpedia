-- Prove2me | Definitions.hex_65.hex_df.Def_SQChunk062b
-- name    : SQChunk062b
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T03:45:21.612198+00:00
-- url     : https://prove2.me/theorems/65df8fe6-77a0-5f1d-bcba-815327b91db0
-- title:
--   SQChunk062b
-- statement:
--   SQChunk062b is the next chunk in the square_exponent development, following the published chunk SQChunk061b. It contains the same statements and proofs as the staged 062b development importing only the published 061b predecessor (plus Mathlib).

import Definitions.hex_89.hex_a3.Def_SQChunk061b
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Assembly.SpanTiles -/

/-! The cost of packing host records is linear in the transported width. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Payload.Script
open Coloring Transcript

def cost (m k m' k' p w v c c' : ℕ) :=
  50000 * (k + k' + 2) * (c + c' + (2 ^ m + 2 ^ m') * (v + (101 + m + m' + w + k') ^ 60) + 2 ^ (m + p) * (m' + p))

variable {m V k m' V' k' p w n v c c' : ℕ}

private theorem bound (ha : (item w p n).width ≤ v) :
    rawCost m V k m' V' k' p w n v c c' ≤ cost m k m' k' p w v c c' := by
  let K := k + k' + 2
  let N := 2 ^ m + 2 ^ m'
  let B := (101 + m + m' + w + k') ^ 60
  let X := c + c' + N * (v + B) + 2 ^ (m + p) * (m' + p)
  let I := (item w p n).width
  let C := Fintype.card (Slot (2 ^ m) V k)
  let C' := Fintype.card (Slot (2 ^ m') V' k')
  let a := (Fragments.Input w p n).width
  let P := (PeerLayout.input m m' p w).width
  have hi : I = a + w := by simp only [I, a, Format.width_pair, Format.width_addr]
  have hv : N * I ≤ N * (v + B) := Nat.mul_le_mul_left _ (ha.trans (Nat.le_add_right _ _))
  have hs : (Script m m' p w n).width ≤ X := by
    have e : (Script m m' p w n).width = N * I + 2 ^ (m + p) * (m' + p) := by
      simp only [Script, PeerLayout.input, PeerLayout.lengths, I, Fragments.Input,
        Format.width_pair, Format.width_vec, Format.width_addr, N]
      ring
    rw [e]
    unfold X
    omega
  have hP : P ≤ X := by
    rw [Format.width_pair] at hs
    exact (Nat.le_add_right _ _).trans hs
  have hf : (first m m' p w n).width ≤ 3 * X := by
    have e : (first m m' p w n).width = N * (w + I) + P := by
      simp only [first, Redistribute.input, Format.width_pair, Format.width_vec, Format.width_addr, N, I, P]
      ring
    rw [e]
    have hb : N * (w + I) ≤ 2 * X := calc
      _ ≤ N * (2 * I) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (hv.trans (by unfold X; omega))
    omega
  have hb : C + C' ≤ K * N := by
    unfold C C' N
    rw [mul_add]
    exact Nat.add_le_add ((Transcript.card_slots ..).trans (Nat.mul_le_mul_right _ (by omega)))
      ((Transcript.card_slots ..).trans (Nat.mul_le_mul_right _ (by omega)))
  have hh : (C + C') * (I + B) ≤ K * X := calc
    _ ≤ (K * N) * (v + B) := Nat.mul_le_mul hb (Nat.add_le_add_right ha _)
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by unfold X; omega)
  have hrec : ((payloadBank m V k m' V' k').records w p n).width = (C + C') * a := by
    simp only [Bank.records, Fmt.width_pi, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    change Fintype.card (Slot (2 ^ m) V k ⊕ Slot (2 ^ m') V' k') * a = _
    rw [Fintype.card_sum]
  have hmove : (moved m V k m' V' k' p w n).width = (C + C') * I + P := by
    simp only [I, C, C', P, moved, Format.width_pair, Redistribute.output, Fmt.width_pi, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, add_mul]
  have hstage : (staged m V k m' V' k' p w n).width = (C + C') * a + (P + C' * w) := by
    unfold staged
    rw [Format.width_pair, hrec, Format.width_pair, Fmt.width_pi]
    simp only [Format.width_addr, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rfl
  have hpow : (100 + (w + k' + 1)) ^ 2 ≤ B :=
    (Nat.pow_le_pow_left (by omega : 100 + (w + k' + 1) ≤ 101 + m + m' + w + k') _).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hr (l b c₀ : ℕ) (hl : l ≤ m + m') (hn : 2 ^ l ≤ N) (hb : b + 1 ≤ K) (hc : c₀ ≤ c + c') :
      Redistribute.cost l b w v c₀ ≤ 10000 * (K * X) := by
    have hp : (101 + l + w) ^ 60 ≤ B := Nat.pow_le_pow_left (by omega) _
    have hle : Redistribute.budget l w v ≤ N * (v + B) := Nat.mul_le_mul hn (Nat.add_le_add_left hp v)
    unfold Redistribute.cost
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hb ((Nat.add_le_add hc hle).trans (Nat.le_add_right _ _)))
  have hr₁ := hr m k c (by omega) (Nat.le_add_right _ _) (by omega) (by omega)
  have hr₂ := hr m' k' c' (by omega) (Nat.le_add_left _ _) (by omega) (by omega)
  have hX : X ≤ K * X := Nat.le_mul_of_pos_left _ (by omega)
  have hsize : cost m k m' k' p w v c c' = 50000 * (K * X) := mul_assoc ..
  unfold rawCost
  rw [hsize, hrec, hstage, hmove]
  have he := Nat.mul_le_mul_left C' hpow
  rw [hi] at hh ⊢
  linarith only [he, hh, hr₁, hr₂, hX, hP, hf, hs, Nat.zero_le (C * w), Nat.zero_le (C' * w),
    Nat.zero_le (C * B), Nat.zero_le (C' * B), Nat.zero_le ((C + C') * a), Nat.zero_le (K * X)]

theorem realize {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}
    (hu : 3 ≤ u) (ht : Radix.Tag F m v c) (ht' : Radix.Tag F m' v c')
    (ha : (item w p n).width ≤ v) :
    Map F u L (Script m m' p w n) (Out m V k m' V' k' p w n) pack (cost m k m' k' p w v c c') :=
  (build hu ht ht' ha).mono (bound ha)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Payload.Script
end

/-! # Correctness criteria on logical host records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Payload.Script

open Coloring
open scoped Classical
variable {m V k m' V' k' d p w n : ℕ} {x : Payload m V k} {y : Payload m' V' k'}
  {M : Traffic x y d} {hd : d ≤ 2 ^ p} {q : (Script m m' p w n).obj}

structure Bounds (z : (Fragments.Input w p n).obj) : Prop where
  inside : ∀ i, let a := z.2 i
    a.2.1.val + a.2.2.1.val ≤ (z.1 a.1).val
  apart : ∀ i j t, (z.2 i).1 = (z.2 j).1 →
    Intervals.covers (z.2 i).2 t → Intervals.covers (z.2 j).2 t → j = i

def At (z : B n → (Fragments.Entry w p).obj) (port : B p) (pos value : ℕ) : Prop :=
  ∃ i, (z i).1 = port ∧ Intervals.covers (z i).2 pos ∧
    (z i).2.2.2.val + (pos - (z i).2.1.val) = value

structure Valid (M : Traffic x y d) (hd : d ≤ 2 ^ p) (q : (Script m m' p w n).obj) : Prop where
  peer : PeerLayout.Fits M hd q.1
  left : ∀ s, Bounds (q.1.1.1.2 s, q.2.1 s)
  right : ∀ s, Bounds (q.1.1.2.2 s, q.2.2 s)
  send : ∀ e j, At (q.2.1 (M.src e).1) ((M.src e).2.castLE hd) j.val (M.send e j).val
  get : ∀ e j, At (q.2.2 (M.dst e).1) ((M.dst e).2.castLE hd) j.val (M.get e j).val

theorem Valid.pieces (h : Valid M hd q) : M.links.Pieces hd (pack q).1 := by
  let t := pack (V := V) (k := k) (V' := V') (k' := k') q
  have hempty : Bounds (empty w p n) := by
    constructor
    · simp [empty]
    · simp [Intervals.covers, empty]
  have hs (s) : Bounds (t.1 s) := by
    unfold t
    rcases s with s | s
    · cases he : x.seat.read s with
      | none => rw [empty_source h.peer s he]; exact hempty
      | some a => rw [(x.seat.valid _ _).mp he, source h.peer a]; exact h.left a
    · cases he : y.seat.read s with
      | none => rw [empty_destination h.peer s he]; exact hempty
      | some a => rw [(y.seat.valid _ _).mp he, destination h.peer a]; exact h.right a
  refine ⟨fits h.peer, fun s => (hs s).inside, fun s => (hs s).apart, ?_⟩
  rintro ⟨e, _|_⟩ j
  · change At (t.1 (.inl (x.seat.write (M.src e).1))).2 ((M.src e).2.castLE hd) j.val (M.send e j).val
    unfold t
    rw [source h.peer]
    exact h.send _ _
  · change At (t.1 (.inr (y.seat.write (M.dst e).1))).2 ((M.dst e).2.castLE hd) j.val (M.get e j).val
    unfold t
    rw [destination h.peer]
    exact h.get _ _

def decode (hd : d ≤ 2 ^ p) : (Script m m' p w n).obj →
    (PeerLayout.S m V k m' V' k' d).control.obj := command hd ∘ pack

theorem Valid.represents (h : Valid M hd q) : M.links.Represents (decode hd q) :=
  Script.represents hd M h.peer h.pieces

theorem Valid.carries (h : Valid M hd q) (a : (Fmt.payload m V k).obj) (b : (Fmt.payload m' V' k').obj) :
    (PeerLayout.S m V k m' V' k' d).Carries (decode hd q) a b ↔ M.links.Matches a b :=
  Bank.Links.Represents.carries M.links h.represents a b

theorem decode_net {F : Type} [Field F] {u : ℕ} {L : Set (Table F)} {v c c' : ℕ}
    (hu : 3 ≤ u) (hd : d ≤ 2 ^ p) (ht : Radix.Tag F m v c) (ht' : Radix.Tag F m' v c')
    (ha : (item w p n).width ≤ v) :
    Map F u L (Script m m' p w n) (PeerLayout.S m V k m' V' k' d).control
      (decode hd) (cost m k m' k' p w v c c' + commandCost m V k m' V' k' d p w n) := by
  have h := realize (V := V) (V' := V') (k := k) (k' := k') (L := L) hu ht ht' ha
  have hc := command_net (m := m) (m' := m') (V := V) (V' := V') (k := k) (k' := k')
    (w := w) (n := n) hd (F := F) (L := L) hu
  unfold decode
  exact h.comp hc

end OAI.LinearAlgebra.MatrixExponent.Assembly.Payload.Script
end

/-! The positive spans of each contact partition its channel positions. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring Finset

variable {w p n : ℕ} (x : (Input w p n).obj)

abbrev port (i : B n) := (x i).1
abbrev len (i : B n) := (x i).2.1.val
abbrev pos (i : B n) := (x i).2.2.1
abbrev offset (i : B n) := (x i).2.2.2.val
def extent (c : B p) := ((pack x).1 c).val
def start (i : B n) := ((pack x).2 i).2.1.val

def Unique : Prop := ∀ i j, 0 < len x i → 0 < len x j →
  port x i = port x j → pos x i = pos x j → i = j

theorem inside (hx : Fits x) (i : B n) : start x i + len x i ≤ extent x (port x i) := by
  rw [start, starts _ hx, extent, lengths _ hx]
  let f := univ.filter fun j => port x j = port x i ∧ pos x j < pos x i
  change (∑ j ∈ f, len x j) + len x i ≤ _
  rw [add_comm, ← sum_insert (by simp [f] : i ∉ f)]
  exact sum_le_sum_of_subset (insert_subset (by simp) (by
    intro j hj
    simpa using (mem_filter.mp hj).2.1))

theorem earlier_le (hx : Fits x) {i j : B n} (hc : port x i = port x j)
    (ho : pos x i < pos x j) : start x i + len x i ≤ start x j := by
  rw [start, start, starts _ hx, starts _ hx]
  let f := univ.filter fun u => port x u = port x i ∧ pos x u < pos x i
  change (∑ u ∈ f, len x u) + len x i ≤ _
  rw [add_comm, ← sum_insert (by simp [f] : i ∉ f)]
  refine sum_le_sum_of_subset (insert_subset (mem_filter.mpr ⟨mem_univ _, hc, ho⟩) ?_)
  intro u hu
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.1.trans hc, (mem_filter.mp hu).2.2.trans ho⟩

theorem bounds (hx : Fits x) (hu : Unique x) : Payload.Script.Bounds (pack x) := by
  refine ⟨inside _ hx, fun i j t h hi hj => ?_⟩
  change port x i = port x j at h
  change start x i ≤ t ∧ t < start x i + len x i at hi
  change start x j ≤ t ∧ t < start x j + len x j at hj
  rcases lt_trichotomy (pos x i) (pos x j) with hlt|he|hgt
  · have := earlier_le x hx h hlt
    omega
  · exact (hu _ _ (by omega) (by omega) h he).symm
  · have := earlier_le x hx h.symm hgt
    omega

abbrev Block (c : B p) := Σ i : {i // port x i = c}, Fin (len x i.val)

def index (hx : Fits x) (c : B p) (i : Block x c) : Fin (extent x c) :=
  ⟨start x i.1.val + i.2.val, (Nat.add_lt_add_left i.2.isLt _).trans_le
    ((inside x hx _).trans_eq (congrArg (extent x) i.1.2))⟩

theorem index_covers (hx : Fits x) (c : B p) (i : Block x c) :
    Intervals.covers ((pack x).2 i.1.val).2 (index x hx c i).val :=
  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.2.isLt _⟩

theorem index_bijective (hx : Fits x) (hu : Unique x) (c : B p) :
    Function.Bijective (index x hx c) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ he
    have ha := index_covers x hx c ⟨i, a⟩
    have hb := index_covers x hx c ⟨j, b⟩
    rw [he] at ha
    have eq : j = i := Subtype.ext ((bounds x hx hu).apart i.val j.val _ (i.2.trans j.2.symm) ha hb)
    subst j
    have h := congrArg Fin.val he
    have : a = b := Fin.ext (Nat.add_left_cancel h)
    rw [this]
  · simp only [Block, Fintype.card_sigma, Fintype.card_fin]
    rw [extent, lengths _ hx]
    exact (sum_subtype _ (by simp) (len x)).symm

def channel (hx : Fits x) (hu : Unique x) (c : B p) : Block x c ≃ Fin (extent x c) :=
  Equiv.ofBijective (index x hx c) (index_bijective x hx hu c)

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! Local bank conditions for one side of a payload transfer. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan

open Coloring Finset
variable {E : Type} {m V k d p w n : ℕ}

abbrev Rows (m w p n : ℕ) := B m → (Input w p n).obj

def name (hd : d ≤ 2 ^ p) (place : E ↪ B m × Fin d) (e : E) := (place e).2.castLE hd

def size (hd : d ≤ 2 ^ p) (place : E ↪ B m × Fin d) (x : Rows m w p n) (e : E) :=
  extent (x (place e).1) (name hd place e)

structure Side (u : Payload m V k) (hd : d ≤ 2 ^ p) (place : E ↪ B m × Fin d)
    (x : Rows m w p n) : Prop where
  fits : ∀ b, Fits (x b)
  unique : ∀ b, Unique (x b)
  bound : ∀ b i, 0 < len (x b) i → offset (x b) i + len (x b) i ≤ u.length b
  apart : ∀ b i j a t, a < len (x b) i → t < len (x b) j →
    offset (x b) i + a = offset (x b) j + t → i = j
  assigned : ∀ b i, 0 < len (x b) i → ∃ e, (place e).1 = b ∧ name hd place e = port (x b) i

def Covers (u : Payload m V k) (x : Rows m w p n) : Prop :=
  ∀ b t, t < u.length b → ∃ i a, a < len (x b) i ∧ offset (x b) i + a = t

/-- A particular occurrence of a bit on a contact. -/
def Hit (x : (Input w p n).obj) (c : B p) (t z : ℕ) : Prop :=
  ∃ i a, port x i = c ∧ a < len x i ∧ start x i + a = t ∧ offset x i + a = z

namespace Hit
variable {x : (Input w p n).obj} {c : B p} {t z z' : ℕ}

theorem at_bit (h : Hit x c t z) : Payload.Script.At (pack x).2 c t z := by
  obtain ⟨i, a, hc, ha, rfl, rfl⟩ := h
  refine ⟨i, hc, ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ha _⟩, ?_⟩
  change offset x i + (start x i + a - start x i) = _
  omega

theorem determined (hx : Fits x) (hu : Unique x) (h : Hit x c t z) (h' : Hit x c t z') : z = z' := by
  obtain ⟨i, hi, ht, he⟩ := h.at_bit
  obtain ⟨j, hj, ht', he'⟩ := h'.at_bit
  have hij := (bounds x hx hu).apart i j t (hi.trans hj.symm) ht ht'
  subst j
  exact he.symm.trans he'

end Hit

namespace Side

variable {u : Payload m V k} {hd : d ≤ 2 ^ p} {place : E ↪ B m × Fin d} {x : Rows m w p n}
    (h : Side u hd place x)

include h in
theorem filled (e : E) (t : Fin (size hd place x e)) :
    ∃ v : Fin (u.length (place e).1), Hit (x (place e).1) (name hd place e) t.val v.val := by
  let Y := x (place e).1
  let c := name hd place e
  obtain ⟨⟨i, a⟩, ha⟩ := (index_bijective Y (h.fits _) (h.unique _) c).2 t
  have hb := (Nat.add_lt_add_left a.isLt (offset Y i.val)).trans_le
    (h.bound _ _ (Nat.zero_lt_of_lt a.isLt))
  exact ⟨⟨_, hb⟩, i.val, a.val, i.2, a.isLt, congrArg Fin.val ha, rfl⟩

include h in
theorem separate {e e' : E} {a b v : ℕ} (he : (place e).1 = (place e').1)
    (ha : Hit (x (place e).1) (name hd place e) a v)
    (hb : Hit (x (place e').1) (name hd place e') b v) : e = e' ∧ a = b := by
  rw [he] at ha
  obtain ⟨i, k, hi, hk, ht, hu⟩ := ha
  obtain ⟨j, l, hj, hl, ht', hu'⟩ := hb
  have hij := h.apart _ _ _ _ _ hk hl (hu.trans hu'.symm)
  subst j
  have hn : name hd place e = name hd place e' := hi.symm.trans hj
  have hkl : k = l := Nat.add_left_cancel (hu.trans hu'.symm)
  have hv := congrArg Fin.val hn
  exact ⟨place.injective (Prod.ext he (Fin.ext hv)), by rw [← ht, ← ht', hkl]⟩

def point (e : E) : Fin (size hd place x e) ↪ Fin (u.length (place e).1) where
  toFun t := (h.filled e t).choose
  inj' := by
    intro a b he
    have ha := (h.filled e a).choose_spec
    have hb := (h.filled e b).choose_spec
    change (h.filled e a).choose = (h.filled e b).choose at he
    rw [he] at ha
    exact Fin.ext (h.separate rfl ha hb).2

theorem spec (e : E) (t : Fin (size hd place x e)) :
    Hit (x (place e).1) (name hd place e) t.val (h.point e t).val :=
  (h.filled e t).choose_spec

theorem used (e : E) (i : B n) (hi : port (x (place e).1) i = name hd place e)
    (a : ℕ) (ha : a < len (x (place e).1) i) :
    ∃ t : Fin (size hd place x e), t.val = start (x (place e).1) i + a ∧
      (h.point e t).val = offset (x (place e).1) i + a := by
  let t := index _ (h.fits _) _ ⟨⟨i, hi⟩, ⟨a, ha⟩⟩
  exact ⟨t, rfl, Hit.determined (h.fits _) (h.unique _) (h.spec e t) ⟨i, a, hi, ha, rfl, rfl⟩⟩

include h in
theorem occupied (b : B m) (c : B p) (hc : 0 < extent (x b) c) :
    ∃ e, (place e).1 = b ∧ name hd place e = c := by
  obtain ⟨⟨i, a⟩, _⟩ := (index_bijective _ (h.fits b) (h.unique b) c).2 ⟨0, hc⟩
  obtain ⟨e, he, hi⟩ := h.assigned b i.val (Nat.zero_lt_of_lt a.isLt)
  exact ⟨e, he, hi.trans i.2⟩

theorem onto (hc : Covers u x) (j : u.Bit) :
    ∃ e t, (⟨(place e).1, h.point e t⟩ : u.Bit) = j := by
  obtain ⟨b, ⟨t, ht⟩⟩ := j
  obtain ⟨i, a, ha, rfl⟩ := hc b t ht
  obtain ⟨e, rfl, he⟩ := h.assigned b i (Nat.zero_lt_of_lt ha)
  obtain ⟨j, _, hj⟩ := h.used e i he.symm a ha
  exact ⟨e, j, congrArg (Sigma.mk _) (Fin.ext hj)⟩

end Side
end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! Pairing spans by order gives the same offsets at both ends. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring Finset

variable {w p n : ℕ} (x : (Input w p n).obj)

def amount (c : B p) (o : B n) := ∑ i with port x i = c ∧ pos x i = o, len x i

theorem amount_pos (c : B p) (o : B n) (h : 0 < amount x c o) :
    ∃ i, 0 < len x i ∧ port x i = c ∧ pos x i = o := by
  obtain ⟨i, hi, he⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨i, Nat.pos_of_ne_zero he, (mem_filter.mp hi).2⟩

theorem amount_at (hu : Unique x) (i : B n) (hi : 0 < len x i) :
    amount x (port x i) (pos x i) = len x i := by
  refine sum_eq_single i (fun j hj hn => ?_) (by simp)
  obtain ⟨hc, ho⟩ := (mem_filter.mp hj).2
  by_contra! hz
  exact hn (hu _ _ (Nat.pos_of_ne_zero hz) hi hc ho)

private theorem grouped (c : B p) (s : Finset (B n)) :
    ∑ j ∈ s, amount x c j = ∑ i with port x i = c ∧ pos x i ∈ s, len x i := by
  simpa only [amount, filter_filter] using
    sum_fiberwise_eq_sum_filter (univ.filter (fun i => port x i = c)) s (pos x) (len x)

theorem extent_eq (h : Fits x) (c : B p) : extent x c = ∑ j, amount x c j := by
  rw [extent, lengths _ h, grouped]
  simp only [mem_univ, and_true]

theorem start_eq_sum (h : Fits x) (i : B n) :
    start x i = ∑ j ∈ Iio (pos x i), amount x (port x i) j := by
  rw [start, starts _ h, grouped]
  simp only [mem_Iio]

variable {E : Type} {m V k m' V' k' d : ℕ}

def Match (hd : d ≤ 2 ^ p) (src : E ↪ B m × Fin d) (dst : E ↪ B m' × Fin d)
    (x : Rows m w p n) (y : Rows m' w p n) : Prop :=
  ∀ e o, amount (x (src e).1) (name hd src e) o = amount (y (dst e).1) (name hd dst e) o

variable {hd : d ≤ 2 ^ p} {src : E ↪ B m × Fin d} {dst : E ↪ B m' × Fin d}
    {x : Rows m w p n} {y : Rows m' w p n} {u : Payload m V k} {v : Payload m' V' k'}
    (hx : Side u hd src x) (hy : Side v hd dst y) (h : Match hd src dst x y)

include hx hy h in
theorem Match.size_eq (e : E) : size hd src x e = size hd dst y e := by
  unfold size
  rw [extent_eq _ (hx.fits _), extent_eq _ (hy.fits _)]
  exact sum_congr rfl fun j _ => h e j

structure Paired (hd : d ≤ 2 ^ p) (src : E ↪ B m × Fin d) (dst : E ↪ B m' × Fin d)
    (x : Rows m w p n) (y : Rows m' w p n) (e : E) (i j : B n) : Prop where
  source : port (x (src e).1) i = name hd src e
  target : port (y (dst e).1) j = name hd dst e
  order : pos (x (src e).1) i = pos (y (dst e).1) j
  left : 0 < len (x (src e).1) i
  right : 0 < len (y (dst e).1) j

include hx hy h in
theorem Match.aligned {e : E} {i j : B n} (hp : Paired hd src dst x y e i j) :
    len (x (src e).1) i = len (y (dst e).1) j ∧ start (x (src e).1) i = start (y (dst e).1) j := by
  constructor
  · rw [← amount_at _ (hx.unique _) i hp.left, ← amount_at _ (hy.unique _) j hp.right,
      hp.source, hp.target, hp.order]
    exact h _ _
  · rw [start_eq_sum _ (hx.fits _), start_eq_sum _ (hy.fits _), hp.source, hp.target, hp.order]
    exact sum_congr rfl fun j _ => h e j

include hx h in
theorem Match.partner {e : E} {i : B n} (hc : port (x (src e).1) i = name hd src e)
    (hi : 0 < len (x (src e).1) i) : ∃ j, Paired hd src dst x y e i j := by
  have he := amount_at _ (hx.unique _) i hi
  rw [hc, h] at he
  obtain ⟨j, hj, hc', ho⟩ := amount_pos _ _ _ (he.symm ▸ hi)
  exact ⟨j, hc, hc', ho.symm, hi, hj⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! Construct actual payload transfers from matched local span lists. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring

variable {E : Type} {w p n m V k m' V' k' d : ℕ}
variable {hd : d ≤ 2 ^ p} {src : E ↪ B m × Fin d} {dst : E ↪ B m' × Fin d}
    {x : Rows m w p n} {y : Rows m' w p n} {u : Payload m V k} {v : Payload m' V' k'}
    (hx : Side u hd src x) (hy : Side v hd dst y) (h : Match hd src dst x y) (hc : Covers v y)

def traffic : Payload.Traffic u v d where
  E := E
  src := src
  dst := dst
  length := size hd src x
  send := hx.point
  get e := (finCongr (h.size_eq hx hy e)).toEmbedding.trans (hy.point e)
  disjoint_send e e' i j he hv := hx.separate he (hx.spec e i) (hv.symm ▸ hx.spec e' j)
  disjoint_get e e' i j he hv := by
    let i' := i.cast (h.size_eq hx hy e)
    let j' := j.cast (h.size_eq hx hy e')
    change (hy.point e i').val = (hy.point e' j').val at hv
    exact hy.separate he (hy.spec e i') (hv.symm ▸ hy.spec e' j')
  covers j := by
    obtain ⟨e, t, ht⟩ := hy.onto hc j
    exact ⟨e, t.cast (h.size_eq hx hy e).symm, ht⟩

def assemble (u : B m → B w) (v : B m' → B w) (x : Rows m w p n) (y : Rows m' w p n)
    (peer : B (m + p) → B (m' + p)) : (Payload.Script m m' p w n).obj :=
  ((((u, fun i => (pack (x i)).1), (v, fun i => (pack (y i)).1)), peer),
    (fun i => (pack (x i)).2), (fun i => (pack (y i)).2))

theorem valid (a : B m → B w) (b : B m' → B w) (peer : B (m + p) → B (m' + p))
    (ha : ∀ i, (a i).val = u.length i) (hb : ∀ i, (b i).val = v.length i)
    (hp : ∀ e, 0 < size hd src x e → peer (PeerLayout.post hd (src e)) = PeerLayout.post hd (dst e)) :
    Payload.Script.Valid (traffic hx hy h hc) hd (assemble a b x y peer) := by
  refine ⟨⟨ha, hb, fun _ => rfl, fun e => (h.size_eq hx hy e).symm,
    hx.occupied, hy.occupied, hp⟩, fun _ => bounds _ (hx.fits _) (hx.unique _),
    fun _ => bounds _ (hy.fits _) (hy.unique _), fun e j => (hx.spec e j).at_bit,
    fun e j => (hy.spec e (j.cast (h.size_eq hx hy e))).at_bit⟩

theorem get_of_paired {e : E} {i j : B n} (hp : Paired hd src dst x y e i j) {a : ℕ}
    (ha : a < len (x (src e).1) i) :
    ∃ t : Fin ((traffic hx hy h hc).length e), t.val = start (x (src e).1) i + a ∧
      ((traffic hx hy h hc).send e t).val = offset (x (src e).1) i + a ∧
      ((traffic hx hy h hc).get e t).val = offset (y (dst e).1) j + a := by
  obtain ⟨he, hs⟩ := h.aligned hx hy hp
  obtain ⟨t, ht, hu⟩ := hx.used e i hp.source a ha
  obtain ⟨r, hr, hv⟩ := hy.used e j hp.target a (ha.trans_eq he)
  have eq : t.cast (h.size_eq hx hy e) = r := Fin.ext (ht.trans (by rw [hs, hr]))
  refine ⟨t, ht, hu, ?_⟩
  change (hy.point e (t.cast (h.size_eq hx hy e))).val = _
  rwa [eq]

theorem transmission (e : E) (t : Fin ((traffic hx hy h hc).length e)) :
    ∃ i j a, Paired hd src dst x y e i j ∧ a < len (x (src e).1) i ∧
      ((traffic hx hy h hc).send e t).val = offset (x (src e).1) i + a ∧
      ((traffic hx hy h hc).get e t).val = offset (y (dst e).1) j + a := by
  obtain ⟨i, a, hp, ha, ht, _⟩ := hx.spec e t
  obtain ⟨j, hj⟩ := h.partner hx hp (Nat.zero_lt_of_lt ha)
  obtain ⟨r, hr, hs, hg⟩ := get_of_paired hx hy h hc hj ha
  rw [show t = r from Fin.ext (ht.symm.trans hr.symm)]
  exact ⟨i, j, a, hj, ha, hs, hg⟩

/-- This equivalence applies to bit equality and to arbitrary predicates
on the two bank addresses. -/
theorem carries_iff (P : E → ℕ → ℕ → Prop) :
    (∀ e t, P e ((traffic hx hy h hc).send e t).val ((traffic hx hy h hc).get e t).val) ↔
      ∀ e i j, Paired hd src dst x y e i j → ∀ a, a < len (x (src e).1) i →
        P e (offset (x (src e).1) i + a) (offset (y (dst e).1) j + a) := by
  constructor
  · intro H e i j hp a ha
    obtain ⟨t, _, hs, hg⟩ := get_of_paired hx hy h hc hp ha
    rw [← hs, ← hg]
    exact H e t
  · intro H e t
    obtain ⟨i, j, a, hp, ha, hs, hg⟩ := transmission hx hy h hc e t
    rw [hs, hg]
    exact H _ _ _ hp _ ha

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! # Verifying a command against the two named exterior boundaries -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Coloring
open scoped Classical

variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} (p : S.Presentation x G) (q : U.Presentation y H)
  {V k V' k' : ℕ} (hx : S.Fits x V k) (hy : U.Fits y V' k')

def transferTo := S.transfer U hx hy (p.boundary ∘ q.boundary.symm)

theorem transfer_named (i : slots a ⊕ slots b) :
    p.transferTo q hx hy (U.index y hy (q.boundary i)) = S.index x hx (p.boundary i) := by
  simp only [transferTo, transfer, Function.comp_apply, Equiv.symm_apply_apply]

variable {l w n : ℕ} (cmd : (Payload.Script S.m U.m l w n).obj)

def Supplies : Prop :=
  ∃ M : Payload.Traffic (S.payload x hx) (U.payload y hy) (2 ^ l),
    Payload.Script.Valid M le_rfl cmd ∧ ∀ e t, p.transferTo q hx hy (M.target e t) = M.source e t

variable {p q hx hy cmd}
local notation "Z" => PeerLayout.S S.m V k U.m V' k' (2 ^ l)

theorem Supplies.carries (hs : p.Supplies q hx hy cmd) (i : Val a) (j : Val b)
    (out : (Fmt.payload U.m V' k').obj) :
    (Z).Carries (Payload.Script.decode le_rfl cmd) (S.store x hx (p.exterior i j)) out ↔
      U.store y hy (q.exterior i j) = out := by
  obtain ⟨M, hv, he⟩ := hs
  have hp : (p.exterior i j ∘ (S.index x hx).symm) ∘ p.transferTo q hx hy =
      q.exterior i j ∘ (U.index y hy).symm := by
    funext z
    obtain ⟨t, rfl⟩ := (U.index y hy).surjective z
    obtain ⟨k, rfl⟩ := q.boundary.surjective t
    simp only [Function.comp_apply, transfer_named, Equiv.symm_apply_apply, exterior_boundary]
  unfold store
  exact (hv.carries _ _).trans ((M.matches_iff _ he _ _).trans (by rw [hp, eq_comm]))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

/-! # Compiling endpoint words for a fixed list of payload contacts -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring
open scoped Classical

abbrev Ports (m m' : ℕ) (E D : Format) := Format.pair (.vec m E) (.vec m' D)

variable {m m' w p n : ℕ} (q : B (m + p) → B (m' + p))
local notation "I" => entries w p n
local notation "R" => Row w p n
local notation "S" => Payload.Script m m' p w n

def organize (x : (Ports m m' R R).obj) : (S).obj :=
  ((((fun i => (x.1 i).1, fun i => (x.1 i).2.1), (fun i => (x.2 i).1, fun i => (x.2 i).2.1)), q),
    (fun i => (x.1 i).2.2), (fun i => (x.2 i).2.2))

def emit (x : (Ports m m' I I).obj) : (S).obj :=
  assemble (total ∘ x.1) (total ∘ x.2) (offsets ∘ x.1) (offsets ∘ x.2) q

def emitCost (m m' w p n : ℕ) :=
  (2 ^ m + 2 ^ m') * (2 ^ (n + p) * (100 + (2 * n + p + w)) ^ 140) +
    ((Ports m m' (Row w p n) (Row w p n)).width + 34 * (Payload.Script m m' p w n).width)

private theorem send (F : Type) [Field F] : Circuit F (Ports m m' R R) S (organize q)
    ((Ports m m' R R).width + 34 * (S).width) := by
  apply Window.Tile.project_const
  rintro ((((⟨i, j⟩|⟨i, j⟩)|(⟨i, j⟩|⟨i, j⟩))|⟨i, j⟩)|⟨i, j⟩|⟨i, j⟩)
  · exact .inl ⟨.inl (i, .inl j), fun _ => rfl⟩
  · exact .inl ⟨.inl (i, .inr (.inl j)), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inl j), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inl j)), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr (m' + p)).code (q i) j, fun _ => rfl⟩
  · exact .inl ⟨.inl (i, .inr (.inr j)), fun _ => rfl⟩
  · exact .inl ⟨.inr (i, .inr (.inr j)), fun _ => rfl⟩

theorem emit_net (F : Type) [Field F] :
    Circuit F (Ports m m' I I) S (emit q) (emitCost m m' w p n) := by
  let M := 2 ^ (n + p) * (100 + (2 * n + p + w)) ^ 140
  obtain ⟨k, hk, he⟩ := cheap_entries F w p n
  have make : Circuit F I R compile M := hk.mono (by unfold M; omega)
  have both := (Circuit.map _ (fun _ : B m => make)).par (Circuit.map _ (fun _ : B m' => make))
  have go := both.comp (send (w := w) (n := n) q F)
  have equal : (organize q ∘ Prod.map (fun (x : (Format.vec m I).obj) i => compile (x i))
    (fun (x : (Format.vec m' I).obj) i => compile (x i))) = emit q := rfl
  rw [equal] at go
  simpa only [emitCost, add_mul] using go

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-!
# Returning length declarations to a parent host

Append a query for each key after all the children's messages. The
first row of each key is a live message if present and an empty query
otherwise. A separate tag excludes zero-length declarations.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Scatter
open Coloring

abbrev Family (w z n : ℕ) := Format.vec z (entries w z n)
abbrev depth (z n : ℕ) := 1 + (z + n)
abbrev Key (n : ℕ) := Format.pair .bit (.addr n)

variable {z n w : ℕ}

def address : B (depth z n) ≃ B 1 × B z × B n :=
  (Assembly.Match.rowIndex 1 (z + n)).trans ((Equiv.refl _).prodCongr (Assembly.Match.rowIndex z n))

def query (i : B n) : B (depth z n) := address.symm (1, 0, i)

def body (x : (Family w z n).obj) (t : B (depth z n)) : (header w z n).obj :=
  let a := address t
  if a.1 = 0 then (a.2.1, (x a.2.1 a.2.2).2) else (0, 0, a.2.2)

def mark (t : B (depth z n)) (v : (header w z n).obj) : (Key n).obj :=
  (if (address t).1 = 0 then decide (v.2.1 = 0) else false, v.2.2)

def keys (x : (Family w z n).obj) := (Key n).keys (fun t => mark t (body x t))

def run (x : (Family w z n).obj) (i : B n) := body x (groupFirst (keys x) (query i))

private theorem first_key (x : (Family w z n).obj) (i : B n) :
    let t := groupFirst (keys x) (query i)
    mark t (body x t) = (false, i) := by
  have h := (Key n).serial.injective (first_spec (keys x) (query i)).1
  exact h.trans (by simp [mark, query, body])

theorem origin (x : (Family w z n).obj) (i : B n) (hi : 0 < (run x i).2.1.val) :
    ∃ c j, 0 < (x c j).2.1.val ∧ (x c j).2.2 = i ∧ run x i = (c, (x c j).2) := by
  let t := groupFirst (keys x) (query i)
  change 0 < (body x t).2.1.val at hi
  by_cases he : (address t).1 = 0
  · have hk : (body x t).2.2 = i := congrArg Prod.snd (first_key x i)
    simp only [body, he, ite_true] at hi hk
    exact ⟨_, _, hi, hk, if_pos he⟩
  · simp [body, he] at hi

theorem positive (x : (Family w z n).obj) (c : B z) (j : B n)
    (hj : 0 < (x c j).2.1.val) : 0 < (run x (x c j).2.2).2.1.val := by
  let i := (x c j).2.2
  let t := groupFirst (keys x) (query i)
  let r : B (depth z n) := address.symm (0, c, j)
  have hn : (x c j).2.1 ≠ 0 := (show 0 < (x c j).2.1 from hj).ne'
  have eq : keys x r = keys x (query i) := by
    simp [keys, Format.keys, r, query, mark, body, hn, i]
  have hle : t ≤ r := (first_spec _ _).2 _ eq
  have he : (address t).1 = 0 := by
    by_contra he
    apply hle.not_gt
    rw [← address.symm_apply_apply t]
    exact (Scheme.rowIndex_lt _ _).mpr (.inl (pos_iff_ne_zero.mpr he))
  have hk : (mark t (body x t)).1 = false := congrArg Prod.fst (first_key x i)
  simp only [mark, he, ite_true, decide_eq_false_iff_not] at hk
  exact (show 0 < (body x t).2.1 from pos_iff_ne_zero.mpr hk)

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Scatter
end

/-! # Moving old exterior spans to subintervals of new exterior spans -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring
open scoped Classical

variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} (p : S.Presentation x G) (q : U.Presentation y H)
  {z w n : ℕ}

abbrev Entries (m w z n : ℕ) := B m → (entries w z n).obj

/-- A single contact carries all bits assigned to a given child. The
physical rows at both ends use the old row index as their pairing key. -/
structure Spec (child : B U.m ≃ B S.m × B z) (shift : S.Span → U.Span)
    (skip : S.Span → ℕ) (left right : S.Span → B n)
    (send : Entries S.m w z n) (take : Entries U.m w z n) : Prop where
  parent : ∀ t, 0 < S.borderLen x t → (child (shift t).1.1).1 = t.1.1
  bits : ∀ i, let u := (p.boundary i).val; let v := (q.boundary i).val
    v.1 = shift u.1 ∧ v.2.val = skip u.1 + u.2.val
  ordered : ∀ t t', 0 < S.borderLen x t → 0 < S.borderLen x t' →
    t.1.1 = t'.1.1 → S.spanOrd t < S.spanOrd t' → left t < left t'
  merged : ∀ t t', 0 < S.borderLen x t → 0 < S.borderLen x t' →
    (shift t).1.1 = (shift t').1.1 → right t < right t' →
    U.spanOrd (shift t) < U.spanOrd (shift t') ∨
      (shift t = shift t' ∧ skip t + S.borderLen x t ≤ skip t')
  source : ∀ t, 0 < S.borderLen x t →
    let a := send t.1.1 (left t)
    a.1 = (child (shift t).1.1).2 ∧ a.2.1.val = S.borderLen x t ∧ a.2.2 = left t
  target : ∀ t, 0 < S.borderLen x t →
    let a := take (shift t).1.1 (right t)
    a.1 = 0 ∧ a.2.1.val = S.borderLen x t ∧ a.2.2 = left t
  sourceCover : ∀ v i, 0 < (send v i).2.1.val →
    ∃ t, 0 < S.borderLen x t ∧ t.1.1 = v ∧ left t = i
  targetCover : ∀ v i, 0 < (take v i).2.1.val →
    ∃ t, 0 < S.borderLen x t ∧ (shift t).1.1 = v ∧ right t = i

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! # Comparing the physical span order with the logical bank order -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Finset
open scoped Classical

namespace SpanPlan
variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj}
  {a b : Wire} {G : Diagram F a b} (p : S.Presentation r G) {z w n : ℕ}

abbrev Edge (a b : Wire) := slots a ⊕ slots b
abbrev here (i : Edge a b) := S.owner r (p.boundary i)
abbrev span (i : Edge a b) := (p.boundary i).val.1
abbrev sub (i : Edge a b) := (p.boundary i).val.2.val

structure Tiles (x : Entries S.m w z n) (row : Edge a b → B n) (off : Edge a b → ℕ) : Prop where
  bound : ∀ i, off i < (x (here p i) (row i)).2.1.val
  full : ∀ v j k, k < (x v j).2.1.val → ∃ i, here p i = v ∧ row i = j ∧ off i = k
  apart : ∀ i j, here p i = here p j → row i = row j → off i = off j → i = j
  sorted : ∀ i j, here p i = here p j → row i < row j ∨ row i = row j ∧ off i < off j →
    S.spanOrd (span p i) < S.spanOrd (span p j) ∨ span p i = span p j ∧ sub p i < sub p j

namespace Tiles
variable {p} {x : Entries S.m w z n} {row : Edge a b → B n} {off : Edge a b → ℕ}
  (h : Tiles p x row off) (v : B S.m)

private def orig (i : S.fiber r v) := p.boundary.symm i.val
private theorem local_host (i : S.fiber r v) : here p (orig (p:=p) v i) = v := by
  simp only [here, orig, Equiv.apply_symm_apply]; exact i.property

private abbrev L (x : Entries S.m w z n) (i : B n) := (x v i).2.1.val

private def tile : S.fiber r v ≃ Σ i : B n, Fin (L v x i) := by
  let g (i : S.fiber r v) := orig (p:=p) v i
  have host (i) : here p (g i) = v := local_host v i
  let f (i : S.fiber r v) : Σ j, Fin (L v x j) :=
    ⟨row (g i), ⟨off (g i), by simpa only [host] using h.bound (g i)⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j eq
    have e := h.apart (g i) (g j) ((host i).trans (host j).symm)
      (congrArg Sigma.fst eq) (congrArg (fun a => a.2.val) eq)
    exact Subtype.ext (p.boundary.symm.injective e)
  · rintro ⟨j, k⟩
    obtain ⟨i, hi, hj, hk⟩ := h.full _ _ k.val k.isLt
    refine ⟨⟨p.boundary i, hi⟩, ?_⟩
    apply Sigma.ext
    · simpa only [f, g, orig, Equiv.symm_apply_apply] using hj
    · apply (Fin.heq_ext_iff (by simp [f, g, orig, hj])).mpr
      simpa only [f, g, orig, Equiv.symm_apply_apply] using hk

include h in
theorem total_eq : (∑ i, (x v i).2.1.val) = S.load r v := by
  simpa only [Fintype.card_sigma, Fintype.card_fin, Scheme.load] using (Fintype.card_congr (h.tile v)).symm

variable {V k : ℕ} (hs : S.Fits r V k)

omit [Field F] in
private theorem index_lt (i j : S.exposed r) (hh : S.owner r i = S.owner r j)
    (ho : S.spanOrd i.val.1 < S.spanOrd j.val.1 ∨ i.val.1 = j.val.1 ∧ i.val.2.val < j.val.2.val) :
    (S.index r hs i).2.val < (S.index r hs j).2.val := by
  rw [S.index_val, S.index_val, hh]
  rcases ho with ho|⟨eq, hij⟩
  · have less : S.spanIndex i.val.1 < S.spanIndex j.val.1 := by
      change (Match.rowIndex _ _).symm
        ((Match.rowIndex S.h S.k).symm i.val.1.1.2, i.val.1.2) <
        (Match.rowIndex _ _).symm ((Match.rowIndex S.h S.k).symm j.val.1.1.2, j.val.1.2)
      simp [Scheme.spanOrd, Scheme.row, Scheme.rowIndex_lt, Prod.ext_iff] at ho ⊢
      tauto
    have small (u : S.exposed r) : u.val.2.val < S.extent r (S.owner r u) (S.spanIndex u.val.1) := by
      simp [Scheme.extent, Scheme.owner, u.property]
    have hi := small i
    rw [hh] at hi
    exact Routing.offset_lt (S.extent r (S.owner r j)) Fin.val
      (u := ⟨_, ⟨_, hi⟩⟩) (z := ⟨_, ⟨_, small j⟩⟩) less
  · rw [congrArg S.spanIndex eq]
    exact Nat.add_lt_add_left hij _

include h in
theorem ordinal (a : Edge a b) :
    (S.index r hs (p.boundary a)).2.val =
      (∑ j with j < row a, (x (here p a) j).2.1.val) + off a := by
  let v := here p a
  let e := (h.tile v).trans ((Routing.pack (L v x) Fin.val
    (fun _ _ _ _ he => Fin.ext he)).trans (finCongr (h.total_eq v)))
  let f (q : S.fiber r v) := orig (p:=p) v q
  have key (i j : S.fiber r v) (hi : e i < e j) :
      row (f i) < row (f j) ∨ row (f i) = row (f j) ∧ off (f i) < off (f j) := by
    rcases lt_trichotomy (row (f i)) (row (f j)) with lt|eq|gt
    · exact .inl lt
    · change Routing.offset (L v x) Fin.val (row (f i)) + off (f i) <
        Routing.offset (L v x) Fin.val (row (f j)) + off (f j) at hi
      exact .inr ⟨eq, by rw [eq] at hi; omega⟩
    · exact (hi.not_gt (Routing.offset_lt (L v x) Fin.val (u := h.tile v j) (z := h.tile v i) gt)).elim
  let idx (i : S.fiber r v) : Fin (S.load r v) :=
    ⟨(S.index r hs i.val).2.val, by
      have hb := (S.index r hs i.val).2.isLt
      change _ < S.load r (S.owner r i.val) at hb
      rwa [i.property] at hb⟩
  have mono : StrictMono (idx ∘ e.symm) := by
    intro i j hij
    let u := e.symm i
    let w := e.symm j
    have ho := h.sorted (f u) (f w) ((local_host v u).trans (local_host v w).symm)
      (key u w (by simpa [u, w] using hij))
    have ea (t : S.fiber r v) : p.boundary (f t) = t.val := p.boundary.apply_symm_apply _
    change (S.index r hs u.val).2.val < (S.index r hs w.val).2.val
    apply index_lt hs _ _ (u.property.trans w.property.symm)
    unfold span sub at ho
    rwa [ea u, ea w] at ho
  let i : S.fiber r v := ⟨p.boundary a, rfl⟩
  have he := congrFun mono.eq_id (e i)
  simp only [Function.comp_apply, Equiv.symm_apply_apply, id_eq] at he
  have hi := congrArg Fin.val he
  change _ = (∑ j with j < row (f i), (x v j).2.1.val) + off (f i) at hi
  rwa [show f i = a from p.boundary.symm_apply_apply a] at hi

end Tiles
end SpanPlan
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Assembly.SpanSupplies -/

/-!
# Selector validation before a partial computation

Only the first part of the network is specified on invalid selector
words. Subsequent stages need satisfy their contracts only on the
codes written by the branch selector.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

universe v
variable {F : Type} [Field F] {x y : Wire} {u m n : ℕ} {L : Set (Table F)}
  {X Y : Snapshot.{v} F x y} {C D : Format}

theorem Transforms.checked (hu : 3 ≤ u) (R : Selected X Y C)
    (head : X.state → C.obj → Val x → Val y → D.obj)
    (first : Computes F u L (X.port.pair C) D
      (fun p : (X.state × C.obj) × Val x × Val y => (X.encode p.1.1 p.2.1 p.2.2, p.1.2))
      (fun p => head p.1.1 p.1.2 p.2.1 p.2.2) (fun p => if ((R.index p.1.1).read p.1.2).isSome then 1 else 0) m)
    (second : Computes F u L D Y.port
      (fun p : (Σ s, R.choice s) × Val x × Val y => head p.1.1 ((R.index p.1.1).write p.1.2) p.2.1 p.2.2)
      (fun p => Y.encode (R.next p.1.1 p.1.2) p.2.1 p.2.2)
      (fun p => R.scalar p.1.1 p.1.2) n) :
    Transforms F u L X Y (m + n + 4 * C.width) := by
  let _ := Fintype.ofFinite D.obj
  obtain ⟨f, hf, ef⟩ := first
  obtain ⟨g, hg, eg⟩ := second
  refine Transforms.of_selector hu R (hf.comp hg) fun s a b c t => ?_
  have hc := ef ((s, c), a, b)
  dsimp only at hc
  simp only [hc, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  cases h : (R.index s).read c with
  | none => simp
  | some i =>
    rw [(R.index s).valid _ _ |>.mp h]
    simp only [Option.isSome_some, ite_true, Option.elim_some, one_mul]
    exact eg (⟨s, i⟩, a, b) t

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Running a command generator and moving the named exterior bits -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F] {I : Type*} {w s t : ℕ} {L : Set (Table F)}
  {X Y C A B : Format} {x : I → X.obj} {y : I → Y.obj} {c : I → C.obj}
  {a : I → A.obj} {b : I → B.obj} {weight : I → F}

theorem Computes.with_channels (h : Computes F w L X (.pair Y C) x (fun i => (y i, c i)) weight s)
    (k : Computes F w L (.pair C A) B (fun i => (c i, a i)) b (fun _ => 1) t) :
    Computes F w L (.pair X A) (.pair Y B) (fun i => (x i, a i)) (fun i => (y i, b i)) weight (s + t) := by
  let _ := Fintype.ofFinite C.obj
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, hj⟩ := k
  refine ⟨_, hf.with_channels hg, ?_⟩
  rintro i ⟨z, v⟩
  change (∑ t, f (x i) (z, t) * g (t, a i) v) =
    @ite F ((y i, b i) = (z, v)) (Classical.propDecidable _) (weight i) 0
  simp only [he, ite_mul, zero_mul]
  by_cases h : y i = z
  · simp only [Prod.mk.injEq, h, true_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hj, mul_ite, mul_one, mul_zero]
  · simp only [Prod.mk.injEq, h, false_and, ite_false, Finset.sum_const_zero]

variable {m V k m' V' k' p l n v c₁ c₂ : ℕ}
local notation "Ch" => PeerLayout.S m V k m' V' k' (2 ^ p)
local notation "Cmd" => Payload.Script m m' p l n

def shipCost (Y : Format) (m V k m' V' k' p l n v c₁ c₂ : ℕ) :=
  4 * Y.width + (Payload.Script.cost m k m' k' p l v c₁ c₂ +
    Payload.Script.commandCost m V k m' V' k' (2 ^ p) p l n)

theorem Computes.shipped {cmd : I → (Cmd).obj} {f : I → (Fmt.payload m V k).obj}
    {g : I → (Fmt.payload m' V' k').obj}
    (h : Computes F w L X (.pair Y Cmd) x (fun i => (y i, cmd i)) weight s)
    (ok : ∀ i b, (Ch).Carries (Payload.Script.decode le_rfl (cmd i)) (f i) b ↔ g i = b)
    (hw : 3 ≤ w) (sc : Radix.Tag F m v c₁) (dt : Radix.Tag F m' v c₂)
    (room : (Payload.Script.item l p n).width ≤ v)
    (run : Kernel F w L ((Ch).control.pair (Fmt.payload m V k)) (Fmt.payload m' V' k') ((Ch).kernel F) t) :
    Computes F w L (.pair X (Fmt.payload m V k)) (.pair Y (Fmt.payload m' V' k'))
      (fun i => (x i, f i)) (fun i => (y i, g i)) weight (s + shipCost Y m V k m' V' k' p l n v c₁ c₂ + t) := by
  let action : (Cmd).obj → (Ch).control.obj := Payload.Script.decode le_rfl
  have decode := Payload.Script.decode_net (V := V) (k := k) (V' := V') (k' := k')
    (L := L) hw (le_rfl : 2 ^ p ≤ 2 ^ p) sc dt room
  have keep := Map.circuit (L := L) hw (Circuit.id F Y)
  have move := Computes.of_map (x := fun i => (y i, cmd i))
    (y := fun i => (y i, action (cmd i))) (keep.par decode) (fun _ => rfl)
  have cmds := h.comp move
  simp only [mul_one] at cmds
  apply cmds.with_channels
  let _ : DecidableEq (Fmt.payload m' V' k').obj := Classical.typeDecidableEq _
  exact ⟨_, run, fun i b => if_congr (ok i b) rfl rfl⟩

universe v
theorem Transforms.deterministic {x y : Wire} {X Y : Snapshot.{v} F x y}
    (q : X.state → Y.state) (he : ∀ i, X.eval i = Y.eval (q i))
    (h : Computes F w L X.port Y.port
      (fun p : X.state × Val x × Val y => X.encode p.1 p.2.1 p.2.2)
      (fun p => Y.encode (q p.1) p.2.1 p.2.2) (fun _ => 1) n) :
    Transforms F w L X Y n := by
  obtain ⟨k, hk, hc⟩ := h
  refine ⟨k, hk, fun i => ⟨Unit, inferInstance, fun _ => q i, fun _ => 1, ?_, ?_⟩⟩
  · intro a b; simp only [he, Fintype.sum_unique, one_mul]
  · intro a b t; simpa only [Fintype.sum_unique] using hc (i, a, b) t

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Redistributing exposed spans to children of the same parent

A fixed table reads the old label and the block index. Its output
specifies the channel, length, and relative order at both ends.
The bank offsets are then prefix sums in the two displayed orders.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type} (S : Scheme F) (z w l : ℕ)

namespace SpanProgram
abbrev Paths := Format.vec l (SpanPlan.header w z (S.h + l))
abbrev Response := Format.pair (Paths S z w l) (.vec z (Paths S z w l))
abbrev Question := Format.pair (.addr S.ℓ) (.addr S.h)
abbrev Grid (A : Format) := Format.vec S.m (.vec S.h A)
abbrev Bank := SpanPlan.Ports S.m (S.m + z) (SpanPlan.entries w z (S.h + l)) (SpanPlan.entries w z (S.h + l))
end SpanProgram

abbrev SpanProgram := B S.ℓ → B S.h → (SpanProgram.Response S z w l).obj

namespace SpanProgram
variable {S z w l}
local notation "I" => Question S
local notation "O" => Response S z w l

def query (S : Scheme F) (x : S.format.obj) : (Grid S (Question S)).obj := fun v k => ((x v).2 k, k)

def reorder (x : (Grid S O).obj) : (Bank S z w l).obj :=
  (fun v j =>
    let a := Match.rowIndex S.h l j
    (x v a.1).1 a.2,
   fun v j =>
    let b := Match.rowIndex S.m z v
    let a := Match.rowIndex S.h l j
    (x b.1 a.1).2 b.2 a.2)

def peer (m z : ℕ) (i : B (m + z)) := (Match.rowIndex (m + z) z).symm (i, 0)

variable (g : SpanProgram S z w l) (x : S.format.obj)

def plan := reorder (S := S) (z := z) (w := w) (l := l) (fun v k => g ((x v).2 k) k)
abbrev send := (plan g x).1
abbrev take := (plan g x).2

def commands := SpanPlan.emit (peer S.m z) (plan g x)

variable [Field F]

def gate := lookup F I O (fun a b => @ite F (g a.1 a.2 = b) (Classical.propDecidable _) 1 0)

def size (S : Scheme F) (z w l : ℕ) := (Question S).width + (Response S z w l).width

def cost (S : Scheme F) (z w l : ℕ) :=
  4 * (S.format.width + 34 * (Grid S (Question S)).width) +
    2 ^ S.m * (2 ^ S.h * (1 + (Question S).width + (Response S z w l).width)) +
    4 * ((Grid S (Response S z w l)).width + 2 * (Bank S z w l).width) +
    4 * SpanPlan.emitCost S.m (S.m + z) w z (S.h + l)

theorem action {u : ℕ} {P : Set (Table F)} (hu : 3 ≤ u) (hw : size S z w l ≤ u) (hg : gate g ∈ P) :
    Map F u P S.format (Payload.Script S.m (S.m + z) z w (S.h + l)) (commands g) (cost S z w l) := by
  have start : Circuit F S.format (Grid S I) (query S)
      (S.format.width + 34 * (Grid S I).width) := by
    apply Window.Tile.project_const
    rintro ⟨v, k, j|j⟩
    · exact .inl ⟨(v, .inr (k, j)), fun _ => rfl⟩
    · exact .inr ⟨(Format.addr S.h).code k j, fun _ => rfl⟩
  have one : Map F u P I O (fun a => g a.1 a.2) (1 + (I).width + (O).width) := Kernel.lookup hw hg
  have all := Map.vec _ (fun _ : B S.m => Map.vec _ (fun _ : B S.h => one))
  have split : Circuit F (Grid S O) (Bank S z w l) reorder
      ((Grid S O).width + 2 * (Bank S z w l).width) := by
    let tap : (Bank S z w l).pins → (Grid S O).pins
      | .inl (v, j, t) => (v, (Match.rowIndex S.h l j).1, .inl ((Match.rowIndex S.h l j).2, t))
      | .inr (v, j, t) => ((Match.rowIndex S.m z v).1, (Match.rowIndex S.h l j).1,
          .inr ((Match.rowIndex S.m z v).2, (Match.rowIndex S.h l j).2, t))
    exact Circuit.project tap (by rintro _ (⟨v, j, t⟩|⟨v, j, t⟩) <;> rfl)
  have post := SpanPlan.emit_net (w := w) (n := S.h + l) (peer S.m z) F
  exact (((Map.circuit hu start).comp all).comp (Map.circuit hu split)).comp (Map.circuit hu post)

end SpanProgram
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! A sort and one parallel table read return the children's declarations. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Scatter
open Coloring

variable (F : Type) [Field F] (w z n : ℕ)
local notation "h" => depth z n
local notation "l" => 4 + 3 * (z + n + w)
local notation "M" => header w z n
local notation "C" => Format.vec (depth z n) (header w z n)

private theorem cheap_mark (j : B h) : Cheap F 0 (l) M (Key n) (mark j) 20 := by
  have ha : (M).width ≤ 2 ^ 0 * (100 + (l)) ^ 1 := by simp [header]; omega
  have hw : (Format.addr w).width ≤ 2 ^ 0 * (100 + (l)) ^ 1 := by simp; omega
  have hb : Format.bit.width ≤ 2 ^ 0 * (100 + (l)) ^ 1 := by simp; omega
  have i := Cheap.id F ha
  unfold mark
  by_cases he : (address j).1 = 0
  · simp only [if_pos he]
    have eq := (i.snd.fst.pair (Cheap.const F ha hw 0)).comp (cheap_eq F (show w ≤ l by omega))
    exact (eq.pair i.snd.snd).mono (by decide)
  · simp only [if_neg he]
    exact ((Cheap.const F ha hb false).pair i.snd.snd).mono (by decide)

private theorem body_net : Circuit F (Family w z n) C body ((Family w z n).width + 34 * (C).width) := by
  apply Window.Tile.project_const
  rintro ⟨j, i⟩
  by_cases he : (address j).1 = 0
  · cases i with
    | inl a =>
      refine .inr ⟨(Format.addr z).code (address j).2.1 a, ?_⟩
      intro x
      change (Format.addr z).code (body x j).1 a = _
      rw [body, if_pos he]
    | inr b =>
      refine .inl ⟨((address j).2.1, (address j).2.2, .inr b), ?_⟩
      intro x
      change (Format.pair (.addr w) (.addr n)).code (body x j).2 b = _
      rw [body, if_pos he]
      rfl
  · refine .inr ⟨(M).code (0, 0, (address j).2.2) i, ?_⟩
    intro x
    change (M).code (body x j) i = _
    rw [body, if_neg he]

theorem cheap : Cheap F h (l) (Family w z n) (entries w z n) run 200 := by
  have hm : (M).width ≤ l := by simp [header]; omega
  have big : (C).width ≤ 2 ^ h * (100 + (l)) ^ 1 := by
    rw [Format.width_vec, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have mid : (Family w z n).width ≤ (C).width := by
    simp only [Family, entries, Format.width_vec, ← mul_assoc, ← pow_add]
    gcongr <;> (try unfold depth) <;> omega
  have low : (entries w z n).width ≤ (C).width := by
    simp only [entries, Format.width_vec]
    gcongr <;> (try unfold depth) <;> omega
  have init : Cheap F h (l) (Family w z n) C body 2 := by
    refine ⟨_, body_net F w z n, ?_⟩
    calc
      _ ≤ 100 * (2 ^ h * (100 + (l)) ^ 1) := by omega
      _ ≤ _ := by rw [mul_comm 100, pow_succ (100 + (l)) 1, ← mul_assoc]; gcongr; omega
  have room : h + (Key n).width ≤ l := by simp [Key, depth]; omega
  have mark' := Cheap.map _ (fun j => cheap_mark F w z n j)
  have key := mark'.comp (cheap_keys (Key n) F h (k := l) (by omega))
  have find := key.comp ((cheap_first F h (Key n).width).widen room)
  have read := ((Cheap.id F big).pair find).comp (Cheap.lookup F h (l) M (by omega) hm)
  have out : Cheap F h (l) C (entries w z n) (fun x i => x (query i)) 2 :=
    Cheap.project F big (low.trans big) (fun i => (query i.1, i.2)) (fun _ _ => rfl)
  exact ((init.comp read).comp out).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Scatter
end

section
/-!
# Counting the controls for child payload transfers

The long address term is paid only per host and contact. The
per-occurrence arithmetic cost uses only the short coordinates.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring

namespace SpanPlan

variable (m m' w p n : ℕ)

private theorem width_row : (Row w p n).width = w + 2 ^ p * w + 2 ^ n * (p + 3 * w) := by
  simp only [Row, Fragments.Input, Fragments.Entry, Intervals.span, Format.width_pair, Format.width_vec, Format.width_addr]
  ring

theorem emit_price : emitCost m m' w p n =
    (2 ^ m + 2 ^ m') * (2 ^ (n + p) * (100 + (2 * n + p + w)) ^ 140 + 35 * (w + 2 ^ p * w + 2 ^ n * (p + 3 * w))) +
      34 * 2 ^ (m + p) * (m' + p) := by
  have hs : (Payload.Script m m' p w n).width =
      (2 ^ m + 2 ^ m') * (Row w p n).width + 2 ^ (m + p) * (m' + p) := by
    simp only [Payload.Script, PeerLayout.input, PeerLayout.lengths, Row, Fragments.Input,
      Format.width_pair, Format.width_vec, Format.width_addr]
    ring
  rw [emitCost, hs, Ports, Format.width_pair, Format.width_vec, Format.width_vec, width_row]
  generalize (100 + (2 * n + p + w)) ^ 140 = B
  ring

end SpanPlan

namespace SpanProgram
variable {F : Type} (S : Scheme F) (z w l : ℕ)

theorem size_eq : size S z w l = S.ℓ + S.h + (1 + 2 ^ z) * 2 ^ l * (z + w + (S.h + l)) := by
  simp only [size, Question, Response, Paths, SpanPlan.header, Format.width_vec, Format.width_pair, Format.width_addr]
  ring

theorem price : cost S z w l =
    4 * 2 ^ S.m * (2 ^ S.d * S.m) +
    2 ^ (S.m + S.h) * (1 + 4 * S.ℓ + 137 * (S.ℓ + S.h) + 13 * (1 + 2 ^ z) * 2 ^ l * (z + w + (S.h + l))) +
    4 * SpanPlan.emitCost S.m (S.m + z) w z (S.h + l) := by
  simp only [cost, Scheme.format, Grid, Question, Response, Paths, Bank,
    SpanPlan.Ports, SpanPlan.entries, SpanPlan.header, Format.width_pair, Format.width_vec, Format.width_addr, pow_add]
  ring

end SpanProgram
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Exterior spans tile both banks in logical order -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring
open scoped Classical

variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} {p : S.Presentation x G} {q : U.Presentation y H}
  {z w n : ℕ}

theorem sub_lt (p : S.Presentation x G) (i : Edge a b) :
    sub p i < S.borderLen x (span p i) := by
  rw [S.len_at x (p.boundary i)]
  exact (p.boundary i).val.2.isLt

theorem span_pos (p : S.Presentation x G) (i : Edge a b) :
    0 < S.borderLen x (span p i) := Nat.zero_lt_of_lt (sub_lt p i)

theorem exists_bit (p : S.Presentation x G) (t : S.Span) (k : ℕ)
    (hk : k < S.borderLen x t) : ∃ i, span p i = t ∧ sub p i = k := by
  unfold Scheme.borderLen at hk
  split_ifs at hk with ht
  · obtain ⟨i, he⟩ := p.boundary.surjective ⟨⟨t, ⟨k, hk⟩⟩, ht⟩
    exact ⟨i, congrArg (fun u => u.val.1) he, congrArg (fun u => u.val.2.val) he⟩
  · omega

private theorem bit_eq {i j : Edge a b} (hh : span p i = span p j) (hs : sub p i = sub p j) :
    i = j := by
  apply p.boundary.injective
  apply Subtype.ext
  exact Sigma.ext hh ((Fin.heq_ext_iff (congrArg (S.width x) hh)).mpr hs)

namespace Spec

variable {child : B U.m ≃ B S.m × B z} {shift : S.Span → U.Span}
  {skip : S.Span → ℕ} {left right : S.Span → B n}
  {send : Entries S.m w z n} {take : Entries U.m w z n}
  (h : Spec p q child shift skip left right send take)
include h

theorem left_inj {t t' : S.Span} (ht : 0 < S.borderLen x t) (ht' : 0 < S.borderLen x t')
    (hv : t.1.1 = t'.1.1) (he : left t = left t') : t = t' := by
  rcases lt_trichotomy (S.spanOrd t) (S.spanOrd t') with hh|hh|hh
  · exact ((h.ordered t t' ht ht' hv hh).ne he).elim
  · exact S.ext_span hv hh
  · exact ((h.ordered t' t ht' ht hv.symm hh).ne he.symm).elim

theorem right_inj {t t' : S.Span} (ht : 0 < S.borderLen x t) (ht' : 0 < S.borderLen x t')
    (hv : (shift t).1.1 = (shift t').1.1) (he : right t = right t') : t = t' := by
  apply h.left_inj ht ht'
  · rw [← h.parent _ ht, ← h.parent _ ht', hv]
  · rw [← (h.target _ ht).2.2, ← (h.target _ ht').2.2, hv, he]

private theorem moved (i : Edge a b) : here q i = (shift (span p i)).1.1 :=
  congrArg (fun t : U.Span => t.1.1) (h.bits i).1

theorem leftTiles : Tiles p send (left ∘ span p) (sub p) where
  bound i := (sub_lt p i).trans_eq (h.source _ (span_pos p i)).2.1.symm
  full v j k hk := by
    obtain ⟨t, ht, rfl, rfl⟩ := h.sourceCover v j (Nat.zero_lt_of_lt hk)
    obtain ⟨i, rfl, hi⟩ := exists_bit p t k (hk.trans_eq (h.source t ht).2.1)
    exact ⟨i, rfl, rfl, hi⟩
  apart i j hv he hs := bit_eq (h.left_inj (span_pos p i) (span_pos p j) hv he) hs
  sorted i j hv hh := by
    rcases hh with hl|⟨he, hs⟩
    · left
      change left (span p i) < left (span p j) at hl
      rcases lt_trichotomy (S.spanOrd (span p i)) (S.spanOrd (span p j)) with ho|ho|ho
      · exact ho
      · exact (hl.ne (congrArg left (S.ext_span hv ho))).elim
      · exact (hl.not_gt (h.ordered _ _ (span_pos p j) (span_pos p i) hv.symm ho)).elim
    · exact .inr ⟨h.left_inj (span_pos p i) (span_pos p j) hv he, hs⟩

theorem rightTiles : Tiles q take (right ∘ span p) (sub p) where
  bound i := by
    rw [h.moved i]
    exact (sub_lt p i).trans_eq (h.target _ (span_pos p i)).2.1.symm
  full v j k hk := by
    obtain ⟨t, ht, rfl, rfl⟩ := h.targetCover v j (Nat.zero_lt_of_lt hk)
    obtain ⟨i, rfl, hi⟩ := exists_bit p t k (hk.trans_eq (h.target t ht).2.1)
    exact ⟨i, h.moved i, rfl, hi⟩
  apart i j hv he hs := by
    rw [h.moved i, h.moved j] at hv
    exact bit_eq (h.right_inj (span_pos p i) (span_pos p j) hv he) hs
  sorted i j hv hh := by
    rw [h.moved i, h.moved j] at hv
    have hi : span q i = shift (span p i) ∧ sub q i = skip (span p i) + sub p i := h.bits i
    have hj : span q j = shift (span p j) ∧ sub q j = skip (span p j) + sub p j := h.bits j
    simp only [hi.1, hj.1, hi.2, hj.2]
    rcases hh with hl|⟨he, hs⟩
    · rcases h.merged _ _ (span_pos p i) (span_pos p j) hv hl with ho|⟨he, hk⟩
      · exact .inl ho
      · exact .inr ⟨he, by have := sub_lt p i; omega⟩
    · rw [h.right_inj (span_pos p i) (span_pos p j) hv he]
      exact .inr ⟨rfl, Nat.add_lt_add_left hs _⟩

end Spec
end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! # Matching the source and child entries of each exterior span -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring
open scoped Classical

def childDst (m z : ℕ) : B m ↪ B m × B z :=
  ⟨fun v => (v, 0), fun _ _ he => congrArg Prod.fst he⟩

namespace Spec
variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} {p : S.Presentation x G} {q : U.Presentation y H}
  {z w n : ℕ} {child : B U.m ≃ B S.m × B z} {shift : S.Span → U.Span}
  {skip : S.Span → ℕ} {left right : S.Span → B n}
  {send : Entries S.m w z n} {take : Entries U.m w z n}
  (h : Spec p q child shift skip left right send take)
include h

private theorem send_hit {v : B U.m} {i o : B n}
    (hp : 0 < len (offsets (send (child v).1)) i)
    (hc : port (offsets (send (child v).1)) i = (child v).2)
    (ho : pos (offsets (send (child v).1)) i = o) :
    ∃ t, 0 < S.borderLen x t ∧ left t = i ∧ left t = o ∧ (shift t).1.1 = v := by
  obtain ⟨t, ht, hv, hi⟩ := h.sourceCover _ _ hp
  obtain ⟨hs, _, he⟩ := h.source t ht
  rw [hv, hi] at hs he
  exact ⟨t, ht, hi, hi.trans (he.symm.trans ho),
    child.injective (Prod.ext ((h.parent _ ht).trans hv) (hs.symm.trans hc))⟩

private theorem take_hit {v : B U.m} {j o : B n}
    (hp : 0 < len (offsets (take v)) j)
    (ho : pos (offsets (take v)) j = o) :
    ∃ t, 0 < S.borderLen x t ∧ right t = j ∧ left t = o ∧ (shift t).1.1 = v := by
  obtain ⟨t, ht, hv, hj⟩ := h.targetCover _ _ hp
  have he := (h.target t ht).2.2
  rw [hv, hj] at he
  exact ⟨t, ht, hj, he.symm.trans ho, hv⟩

theorem is_pair {v : B U.m} {i j : B n}
    (hp : Paired le_rfl child.toEmbedding (childDst U.m z) (offsets ∘ send) (offsets ∘ take) v i j) :
    ∃ t, 0 < S.borderLen x t ∧ left t = i ∧ right t = j ∧ (shift t).1.1 = v := by
  obtain ⟨s, _, hi, ho, _⟩ := h.send_hit hp.left hp.source hp.order
  obtain ⟨t, ht, hj, he, hv⟩ := h.take_hit hp.right rfl
  exact ⟨t, ht, he.trans (ho.symm.trans hi), hj, hv⟩

theorem matched (hl : ∀ v, Unique (offsets (send v))) (hr : ∀ v, Unique (offsets (take v))) :
    Match le_rfl child.toEmbedding (childDst U.m z) (offsets ∘ send) (offsets ∘ take) := by
  intro v o
  let l := offsets (send (child v).1)
  let r := offsets (take v)
  change amount l (child v).2 o = amount r 0 o
  have agree (t : S.Span) (ht : 0 < S.borderLen x t) (ho : left t = o) (hv : (shift t).1.1 = v) :
      amount l (child v).2 o = amount r 0 o := by
    have hs := h.source t ht
    have hd := h.target t ht
    rw [← h.parent t ht, hv] at hs
    rw [hv] at hd
    have hs' : port l (left t) = _ ∧ len l (left t) = _ ∧ pos l (left t) = _ := hs
    have hd' : port r (right t) = _ ∧ len r (right t) = _ ∧ pos r (right t) = _ := hd
    have a := amount_at l (hl _) _ (hs'.2.1.symm ▸ ht)
    have b := amount_at r (hr _) _ (hd'.2.1.symm ▸ ht)
    rw [hs'.1, hs'.2.2, hs'.2.1, ho] at a
    rw [hd'.1, hd'.2.2, hd'.2.1, ho] at b
    exact a.trans b.symm
  by_cases hs : 0 < amount l (child v).2 o
  · obtain ⟨i, hi, hc, ho⟩ := amount_pos _ _ _ hs
    obtain ⟨t, ht, _, he, hv⟩ := h.send_hit hi hc ho
    exact agree t ht he hv
  by_cases hd : 0 < amount r 0 o
  · obtain ⟨j, hj, _, ho⟩ := amount_pos _ _ _ hd
    obtain ⟨t, ht, _, he, hv⟩ := h.take_hit hj ho
    exact agree t ht he hv
  omega

end Spec
end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! # Prefix-sum offsets fill the exterior bank exactly -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Tiles
open Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj}
  {a b : Wire} {G : Diagram F a b} {p : S.Presentation r G} {z w n V k : ℕ}
  {x : Entries S.m w z n} {row : Edge a b → B n} {off : Edge a b → ℕ}
  (h : Tiles p x row off) (hs : S.Fits r V k) (hk : k < w)
include h hs hk

theorem small (v : B S.m) : (∑ i, (x v i).2.1.val) < 2 ^ w := by
  rw [h.total_eq v]
  exact (hs.2 v).trans_lt (Nat.pow_lt_pow_right (by decide) hk)

theorem total_at (v : B S.m) : (total (x v)).val = (S.payload r hs).length v :=
  (total_val _ (h.small hs hk v)).trans (h.total_eq v)

theorem at_bit (i : Edge a b) :
    (S.index r hs (p.boundary i)).2.val = offset (offsets (x (here p i))) (row i) + off i := by
  rw [h.ordinal hs i]
  exact congrArg (· + off i) (offset_val _ (h.small hs hk _) _).symm

theorem covers : Covers (S.payload r hs) (offsets ∘ x) := by
  intro v t ht
  obtain ⟨i, hi⟩ := (p.boundary.trans (S.index r hs)).surjective ⟨v, ⟨t, ht⟩⟩
  have hv : here p i = v := congrArg Sigma.fst hi
  have ho : (S.index r hs (p.boundary i)).2.val = t := congrArg (fun z => z.2.val) hi
  rw [h.at_bit hs hk i, hv] at ho
  exact ⟨row i, off i, hv ▸ h.bound i, ho⟩

theorem side {E : Type} {d : ℕ} (hd : d ≤ 2 ^ z) (place : E ↪ B S.m × Fin d)
    (hu : ∀ v, Unique (offsets (x v)))
    (hp : ∀ v j, 0 < (x v j).2.1.val →
      ∃ e, (place e).1 = v ∧ name hd place e = (x v j).1) :
    Side (S.payload r hs) hd place (offsets ∘ x) := by
  have val v i : offset ((offsets ∘ x) v) i = Routing.offset (fun j => (x v j).2.1.val) Fin.val i :=
    offset_val _ (h.small hs hk v) i
  refine ⟨?_, hu, ?_, ?_, hp⟩
  · intro v c
    exact (sum_le_sum_of_subset (subset_univ _)).trans_lt (h.small hs hk v)
  · intro v i hi
    let l := len ((offsets ∘ x) v) i
    have hh := (Routing.offsetIndex (fun j => (x v j).2.1.val) Fin.val
      ⟨i, ⟨l - 1, Nat.sub_lt hi Nat.one_pos⟩⟩).isLt
    change Routing.offset _ _ i + (l - 1) < _ at hh
    rw [← val, h.total_eq] at hh
    change _ + l ≤ S.load r v
    omega
  · intro v i j a t hi hj he
    rw [val, val] at he
    let l := fun i => (x v i).2.1.val
    let e := Routing.pack l Fin.val (fun _ _ _ _ eq => Fin.ext eq)
    have eq : e ⟨i, ⟨a, hi⟩⟩ = e ⟨j, ⟨t, hj⟩⟩ := Fin.ext he
    exact congrArg Sigma.fst (e.injective eq)

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Tiles
end

/-!
# Transfer of independent exterior bits

The two prefix sums give each bit its physical address. Matching
rows by the old span index ensures the same bit is read at both ends
even when the destination merges spans or changes block numbers.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Spec
open Coloring
open scoped Classical

variable {F : Type} [Field F] {S U : Scheme F} {x : S.format.obj} {y : U.format.obj}
  {a b : Wire} {G H : Diagram F a b} {p : S.Presentation x G} {q : U.Presentation y H}
  {z w n V k V' k' : ℕ} {child : B U.m ≃ B S.m × B z} {shift : S.Span → U.Span}
  {skip : S.Span → ℕ} {left right : S.Span → B n}
  {send : Entries S.m w z n} {take : Entries U.m w z n}
  (h : Spec p q child shift skip left right send take)
  (hx : S.Fits x V k) (hy : U.Fits y V' k') (hs : k < w) (ht : k' < w)
include h

private theorem sourceUnique (v : B S.m) : Unique (offsets (send v)) := by
  intro i j hi hj _ he
  obtain ⟨t, ht, hv, rfl⟩ := h.sourceCover v i hi
  obtain ⟨t', ht', hv', rfl⟩ := h.sourceCover v j hj
  change (send v (left t)).2.2 = (send v (left t')).2.2 at he
  have hh := (h.source _ ht).2.2
  have hh' := (h.source _ ht').2.2
  rw [hv] at hh
  rw [hv'] at hh'
  rwa [hh, hh'] at he

private theorem targetUnique (v : B U.m) : Unique (offsets (take v)) := by
  intro i j hi hj _ he
  obtain ⟨t, ht, hv, rfl⟩ := h.targetCover v i hi
  obtain ⟨t', ht', hv', rfl⟩ := h.targetCover v j hj
  apply congrArg right
  apply h.left_inj ht ht'
  · rw [← h.parent _ ht, ← h.parent _ ht', hv, hv']
  · rw [← (h.target _ ht).2.2, ← (h.target _ ht').2.2, hv, hv']
    exact he

include hs in
private theorem srcSide : Side (S.payload x hx) le_rfl child.toEmbedding (offsets ∘ send) := by
  apply h.leftTiles.side hx hs le_rfl _ h.sourceUnique
  intro v j _
  exact ⟨child.symm (v, (send v j).1), by simp, by simp [name]⟩

include ht in
private theorem dstSide : Side (U.payload y hy) le_rfl (childDst U.m z) (offsets ∘ take) := by
  apply h.rightTiles.side hy ht le_rfl _ h.targetUnique
  intro v j hj
  obtain ⟨t, ht, rfl, rfl⟩ := h.targetCover v j hj
  exact ⟨(shift t).1.1, rfl, (h.target t ht).1.symm⟩

include hs ht in
theorem supplies :
    p.Supplies q hx hy
      (emit (fun i => (Match.rowIndex U.m z).symm (child.symm (Match.rowIndex S.m z i), 0))
        (send, take)) := by
  have a := h.srcSide hx hs
  have b := h.dstSide hy ht
  have c := h.matched h.sourceUnique h.targetUnique
  have d := h.rightTiles.covers hy ht
  let M := traffic a b c d
  refine ⟨M, ?_, ?_⟩
  · refine valid a b c d _ _ _ (h.leftTiles.total_at hx hs) (h.rightTiles.total_at hy ht) ?_
    intro e _
    change (Match.rowIndex U.m z).symm
      (child.symm (Match.rowIndex S.m z ((Match.rowIndex S.m z).symm (child e))), 0) =
        (Match.rowIndex U.m z).symm (e, 0)
    simp
  · intro e k
    obtain ⟨i, j, n, paired, hn, hi, hj⟩ := transmission a b c d e k
    obtain ⟨t, hp, rfl, rfl, hv⟩ := h.is_pair paired
    have hu : (child e).1 = t.1.1 := hv ▸ h.parent t hp
    change n < (send (child e).1 (left t)).2.1.val at hn
    rw [hu, (h.source t hp).2.1] at hn
    obtain ⟨z, hz, hoff⟩ := exists_bit p t n hn
    have hleft : here p z = (child e).1 := (congrArg (fun t : S.Span => t.1.1) hz).trans hu.symm
    have hright : here q z = e := (congrArg (fun u : U.Span => u.1.1) (h.bits z).1).trans
      ((congrArg (fun t => (shift t).1.1) hz).trans hv)
    have hl : S.index x hx (p.boundary z) = M.source e k := by
      refine Sigma.ext hleft ((Fin.heq_ext_iff (congrArg (S.payload x hx).length hleft)).mpr ?_)
      rw [h.leftTiles.at_bit hx hs, hleft, Function.comp_apply, hz, hoff]
      exact hi.symm
    have hr : U.index y hy (q.boundary z) = M.target e k := by
      refine Sigma.ext hright ((Fin.heq_ext_iff (congrArg (U.payload y hy).length hright)).mpr ?_)
      rw [h.rightTiles.at_bit hy ht, hright, Function.comp_apply, hz, hoff]
      exact hj.symm
    rw [← hr, ← hl, p.transfer_named]

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Spec
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Assembly.Merge.Program -/

/-!
# Concatenating spans at one station

The channel and direction identify the new lane. The two ends of
each contact order old spans by the lane at the source. Exposed spans
retain their old relative order on each side.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Coloring Finset
open scoped Classical

variable {F : Type} {d k e : ℕ}

abbrev Key (d : ℕ) := Option (B d) × Bool

def code (d : ℕ) : Key d ↪ B (d + 2) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Key, Fintype.card_prod, Fintype.card_option, Fintype.card_bool, Fintype.card_fin, pow_add]
    have := Nat.one_le_pow d 2 (by decide)
    omega))

def parse (i : B (d + 2)) : Key d := Function.invFun (code d) i

@[simp] theorem parse_code (p : Key d) : parse (code d p) = p :=
  Function.leftInverse_invFun (code d).injective _

variable (P : Pattern F d k e) (v : B k)

def lane (i : B e) := code d ((P.peer v i).map Prod.fst, P.direction v i)

def mate (i : B e) := ((P.peer v i).map fun z => z.2.2).getD i

def order (i : B e) := if P.direction v i then mate P v i else i

def length (s : B (d + 2)) := ∑ i with lane P v i = s, P.width v i

def offset (i : B e) :=
  ∑ j with lane P v j = lane P v i ∧ order P v j < order P v i, P.width v j

private theorem prefix_le (i : B e) (a : Finset (B e)) (ha : i ∈ a)
    (hall : ∀ j, lane P v j = lane P v i → order P v j < order P v i → j ∈ a) :
    offset P v i + P.width v i ≤ ∑ j ∈ a, P.width v j := by
  unfold offset
  rw [add_comm, ← sum_insert (by simp)]
  refine sum_le_sum_of_subset (insert_subset ha ?_)
  intro j hj
  exact hall j (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2

theorem inside (i : B e) : offset P v i + P.width v i ≤ length P v (lane P v i) :=
  prefix_le P v i _ (by simp) (fun _ h _ => mem_filter.mpr ⟨mem_univ _, h⟩)

theorem before {i j : B e} (h : lane P v i = lane P v j) (h' : order P v i < order P v j) :
    offset P v i + P.width v i ≤ offset P v j :=
  prefix_le P v i _ (mem_filter.mpr ⟨mem_univ _, h, h'⟩)
    (fun _ a b => mem_filter.mpr ⟨mem_univ _, a.trans h, b.trans h'⟩)

def index (p : P.Pin v) : Σ s, Fin (length P v s) :=
  ⟨lane P v p.1, offset P v p.1 + p.2.val,
    (Nat.add_lt_add_left p.2.isLt _).trans_le (inside P v p.1)⟩

theorem bijective (uniq : ∀ i j, 0 < P.width v i → 0 < P.width v j →
    lane P v i = lane P v j → order P v i = order P v j → i = j) :
    Function.Bijective (index P v) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨i, x⟩ ⟨j, y⟩ he
    have hc : lane P v i = lane P v j := congrArg Sigma.fst he
    have hw : offset P v i + x.val = offset P v j + y.val :=
      congrArg (fun p => p.2.val) he
    have hi := x.isLt
    have hj := y.isLt
    rcases lt_trichotomy (order P v i) (order P v j) with h|h|h
    · have := before P v hc h; omega
    · have h' := uniq _ _ (by omega) (by omega) hc h
      subst j
      rw [show x = y from Fin.ext (by omega)]
    · have := before P v hc.symm h; omega
  · simp only [Pattern.Pin, Fintype.card_sigma, Fintype.card_fin, length, sum_filter]
    rw [sum_comm]; simp

variable (back : B d → B d)

def pattern : Pattern F d k (d + 2) where
  width := length P
  direction _ s := (parse s).2
  peer v s := if length P v s = 0 then none else (parse s).1.map fun c =>
    (c, 0, code d (some (back c), !(parse s).2))
  value v x := P.value v fun i j => x (index P v ⟨i, j⟩).1 (index P v ⟨i, j⟩).2

end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end

/-! # Short labels for merging spans. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Coloring Finset
open scoped Classical

variable {F : Type} (S : Scheme F)

abbrev key := Format.pair (.addr S.ℓ) (.vec S.d (.addr S.d))

abbrev scheme : Scheme F :=
  { S with e := S.d + 2, ℓ := (key S).width,
           decode := fun c => let a := (key S).serial.symm c
             pattern (S.decode a.1) a.2 }

theorem label_width : (scheme S).ℓ = S.ℓ + 2 ^ S.d * S.d := by simp [key]

def back (r : S.format.obj) (i : B S.m) (j : B S.d) : B S.d :=
  ∑ k, if (r ((r i).1 j)).1 k = i then k else 0

def rows (r : S.format.obj) : (scheme S).format.obj :=
  fun i => ((r i).1, fun z => (key S).serial ((r i).2 z, back S r i))

abbrev template (D : Template F) : Template F :=
  { D with scheme := scheme D.scheme, order := Equiv.refl _ }

def record (D : Template F) (r : D.format.obj) : (template D).format.obj :=
  (rows D.scheme r.1, r.2)

variable (r : S.format.obj)

theorem at_row (v : S.Vtx) :
    (scheme S).pattern (rows S r) v = pattern (S.pattern r v) (back S r v.1) := by
  simp only [Scheme.pattern, rows, scheme, Equiv.symm_apply_apply]

theorem width (v : S.Vtx) (c : B (S.d + 2)) :
    (scheme S).width (rows S r) (v, c) = length (S.pattern r v) v.2.2 c := by
  rw [Scheme.width, at_row]; rfl

theorem direction (v : S.Vtx) (c : B (S.d + 2)) :
    (scheme S).direction (rows S r) (v, c) = (parse c).2 := by
  rw [Scheme.direction, at_row]; rfl

theorem peer (v : S.Vtx) (c : B (S.d + 2)) :
    (scheme S).peer (rows S r) (v, c) =
      if length (S.pattern r v) v.2.2 c = 0 then none else
      (parse c).1.map fun j => (((r v.1).1 j, v.2.1, 0),
        code S.d (some (back S r v.1 j), !(parse c).2)) := by
  rw [Scheme.peer, at_row]
  simp only [pattern]
  split
  · rfl
  · cases (parse c).1 <;> rfl

abbrev Recip := Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) r

theorem back_eq (hr : Recip S r) {i l : B S.m} {j k : B S.d}
    (hj : (r i).1 j = l) (hk : (r l).1 k = i) (hne : i ≠ l) : back S r i j = k := by
  have hu := hr i j (by rw [hj]; exact hne.symm)
  rw [hj] at hu
  have eq a : (r l).1 a = i ↔ a = k := ⟨fun h => hu.unique h hk, fun h => h ▸ hk⟩
  simp only [back, hj, eq, sum_ite_eq', mem_univ, ite_true]

abbrev band (v : S.Vtx) (i : B S.e) := lane (S.pattern r v) v.2.2 i
abbrev priority (v : S.Vtx) (i : B S.e) := order (S.pattern r v) v.2.2 i
abbrev start (v : S.Vtx) (i : B S.e) := offset (S.pattern r v) v.2.2 i

/-- On the destination side the source lane is unique by reciprocity. -/
theorem distinct (h : S.Proper r) (v : S.Vtx) (i j : B S.e)
    (hc : band S r v i = band S r v j) (hp : priority S r v i = priority S r v j)
    (hk : S.k = 0) : i = j := by
  have : Subsingleton (B S.k) := by rw [hk]; exact inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨he, hd⟩ := Prod.mk.inj ((code S.d).injective hc)
  unfold priority order at hp
  rw [hd] at hp
  split at hp
  · unfold mate at hp
    cases hi : (S.pattern r v).peer v.2.2 i with
    | none =>
      have hj : (S.pattern r v).peer v.2.2 j = none := by simpa [hi] using he.symm
      simpa [hi, hj] using hp
    | some a =>
      cases hj : (S.pattern r v).peer v.2.2 j with
      | none => simp [hi, hj] at he
      | some b =>
        have hab : a = b := Prod.ext (by simpa [hi, hj] using he)
          (Prod.ext (Subsingleton.elim ..) (by simpa [hi, hj] using hp))
        subst b
        have hi' : S.peer r (v, i) = some (((r v.1).1 a.1, v.2.1, a.2.1), a.2.2) := by simp [Scheme.peer, hi]
        have hj' : S.peer r (v, j) = some (((r v.1).1 a.1, v.2.1, a.2.1), a.2.2) := by simp [Scheme.peer, hj]
        exact congrArg Prod.snd (Option.some.inj ((h _ _ hi').1.symm.trans (h _ _ hj').1))
  · exact hp

end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end

/-! # Matching the two ordered lists of spans on a contact -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Coloring Finset
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {v w : S.Vtx} {c d : B S.d}

private abbrev other (S : Scheme F) (r : S.format.obj) (v : S.Vtx) := mate (S.pattern r v) v.2.2

structure Contact (S : Scheme F) (r : S.format.obj) (v w : S.Vtx) (c d : B S.d) : Prop where
  left : (r v.1).1 c = w.1
  right : (r w.1).1 d = v.1
  block : v.2.1 = w.2.1
  ne : v.1 ≠ w.1

theorem Contact.symm (h : Contact S r v w c d) : Contact S r w v d c :=
  ⟨h.right, h.left, h.block.symm, h.ne.symm⟩

variable {i j : B S.e}

theorem contact (pr : S.Proper r) (h : S.peer r (v, i) = some (w, j)) (ne : v.1 ≠ w.1) :
    ∃ c d, Contact S r v w c d := by
  have hw := (pr _ _ h).1
  unfold Scheme.peer at h hw
  obtain ⟨q, _, hq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨z, _, hz⟩ := Option.map_eq_some_iff.mp hw
  exact ⟨q.1, z.1, congrArg (fun x => x.1.1) hq, congrArg (fun x => x.1.1) hz,
    congrArg (fun x => x.1.2.1) hq, ne⟩

namespace Contact
variable (h : Contact S r v w c d) (pr : S.Proper r) (hr : Recip S r) (hk : S.k = 0)
include h

include hr in
theorem band_of (he : S.peer r (v, i) = some (w, j)) :
    band S r v i = code S.d (some c, S.direction r (v, i)) ∧ other S r v i = j := by
  obtain ⟨q, hq, ep⟩ := Option.map_eq_some_iff.mp he
  have ea : (r v.1).1 q.1 = w.1 := congrArg (fun x => x.1.1) ep
  have ej : q.2.2 = j := congrArg Prod.snd ep
  have ec : q.1 = c := (back_eq S r hr h.right ea h.ne.symm).symm.trans
    (back_eq S r hr h.right h.left h.ne.symm)
  simp [band, lane, other, mate, Scheme.direction, hq, ec, ej]

include hk in
private theorem peer_of {b : Bool} (hi : band S r v i = code S.d (some c, b)) :
    S.peer r (v, i) = some (w, other S r v i) ∧ S.direction r (v, i) = b := by
  have : Subsingleton (B S.k) := by rw [hk]; exact inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨hp, hd⟩ := Prod.mk.inj ((code S.d).injective hi)
  obtain ⟨q, hq, hc⟩ := Option.map_eq_some_iff.mp hp
  refine ⟨?_, hd⟩
  simp only [Scheme.peer, other, mate, hq, Option.map_some, Option.getD_some, hc, h.left, h.block,
    Subsingleton.elim q.2.1 w.2.2]

include pr hr hk in
private theorem pair {b : Bool} (hi : band S r v i = code S.d (some c, b)) :
    let j := other S r v i
    band S r w j = code S.d (some d, !b) ∧ other S r w j = i ∧
      priority S r v i = priority S r w j ∧ S.width r (v, i) = S.width r (w, j) := by
  intro j
  obtain ⟨hv, hd⟩ := h.peer_of hk hi
  obtain ⟨hw, he, hne⟩ := pr _ _ hv
  obtain ⟨hb, hm⟩ := h.symm.band_of hr hw
  have hs : S.direction r (w, j) = !b := by
    rw [hd] at hne
    change b ≠ S.direction r (w, j) at hne
    cases b <;> simpa using hne.symm
  refine ⟨hb.trans (by rw [hs]), hm, ?_, he⟩
  change (if S.direction r (v, i) then j else i) = (if S.direction r (w, j) then other S r w j else j)
  rw [hd, hs, hm]
  cases b <;> rfl

include pr hr hk in
private theorem sums (b : Bool) (f : B S.e → Prop) [DecidablePred f] :
    (∑ i with band S r v i = code S.d (some c, b) ∧ f (priority S r v i), S.width r (v, i)) =
    (∑ j with band S r w j = code S.d (some d, !b) ∧ f (priority S r w j), S.width r (w, j)) := by
  apply sum_bij' (fun i _ => other S r v i) (fun j _ => other S r w j)
  · intro i hi
    obtain ⟨hc, hf⟩ := (mem_filter.mp hi).2
    obtain ⟨ha, _, he, _⟩ := h.pair pr hr hk hc
    exact mem_filter.mpr ⟨mem_univ _, ha, he ▸ hf⟩
  · intro j hj
    obtain ⟨hd, hf⟩ := (mem_filter.mp hj).2
    obtain ⟨ha, _, he, _⟩ := h.symm.pair pr hr hk hd
    rw [Bool.not_not] at ha
    exact mem_filter.mpr ⟨mem_univ _, ha, he ▸ hf⟩
  · intro i hi; exact (h.pair pr hr hk (mem_filter.mp hi).2.1).2.1
  · intro j hj; exact (h.symm.pair pr hr hk (mem_filter.mp hj).2.1).2.1
  · intro i hi; exact (h.pair pr hr hk (mem_filter.mp hi).2.1).2.2.2

include pr hr hk in
theorem agree (hi : S.peer r (v, i) = some (w, j)) :
    band S r w j = code S.d (some d, !(S.direction r (v, i))) ∧
    length (S.pattern r v) v.2.2 (band S r v i) = length (S.pattern r w) w.2.2 (band S r w j) ∧
    start S r v i = start S r w j := by
  obtain ⟨hc, hj⟩ := h.band_of hr hi
  obtain ⟨hd, _, he, _⟩ := h.pair pr hr hk hc
  rw [hj] at hd he
  refine ⟨hd, ?_, ?_⟩
  · rw [hc, hd]
    have eq := h.sums pr hr hk (S.direction r (v, i)) (fun _ => True)
    simp only [and_true] at eq
    exact eq
  · have eq := h.sums pr hr hk (S.direction r (v, i)) (fun k => k < priority S r v i)
    rw [←hc, ←hd] at eq
    conv at eq => rhs; rw [he]
    exact eq

end Contact
end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end

/-! # Reciprocal contacts and payload offsets after merging -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Coloring Finset
open scoped Classical

variable {F : Type} (S : Scheme F) (r : S.format.obj)

/-- Every nonempty internal span crosses to a different host. -/
def Across := ∀ v w i j, 0 < S.width r (v, i) → S.peer r (v, i) = some (w, j) → v.1 ≠ w.1

def span (q : S.Span) : (scheme S).Span := (q.1, band S r q.1 q.2)

local notation "M" => scheme S
local notation "R" => rows S r

theorem side (q : S.Span) : (M).direction R (span S r q) = S.direction r q := by
  rw [span, direction, band, lane, parse_code]; rfl

theorem exterior {q : S.Span} (he : S.peer r q = none) : (M).peer R (span S r q) = none := by
  have h := Option.map_eq_none_iff.mp he
  rw [span, peer]
  simp [band, lane, h]

variable (pr : S.Proper r) (hr : Recip S r) (hk : S.k = 0) (ne : Across S r)
include pr hr hk ne

theorem linked {p q : S.Span} (hp : 0 < S.width r p) (he : S.peer r p = some q) :
    (M).peer R (span S r p) = some (span S r q) ∧
    (M).width R (span S r p) = (M).width R (span S r q) ∧
    start S r p.1 p.2 = start S r q.1 q.2 := by
  obtain ⟨v, i⟩ := p
  obtain ⟨w, j⟩ := q
  obtain ⟨c, d, h⟩ := contact pr he (ne v w i j hp he)
  obtain ⟨hb, hsize, hoff⟩ := h.agree pr hr hk he
  have ha := (h.band_of hr he).1
  refine ⟨?_, ?_, hoff⟩
  · have hn : length (S.pattern r v) v.2.2 (band S r v i) ≠ 0 := by
      have ht := inside (S.pattern r v) v.2.2 i
      change start S r v i + S.width r (v, i) ≤ length (S.pattern r v) v.2.2 (band S r v i) at ht
      omega
    have : Subsingleton (B S.k) := by rw [hk]; exact inferInstanceAs (Subsingleton (Fin 1))
    rw [span, peer, if_neg hn, ha, parse_code]
    simp only [span, Option.map_some, h.left, h.block, back_eq S r hr h.left h.right h.ne, hb,
      Subsingleton.elim (0 : B S.k) w.2.2]
  · exact (width S r _ _).trans (hsize.trans (width S r _ _).symm)

theorem proper : (M).Proper R := by
  rintro ⟨v, c⟩ y hy
  have hp : length (S.pattern r v) v.2.2 c ≠ 0 := by
    intro h
    have hh := (peer S r v c).symm.trans hy
    rw [if_pos h] at hh; cases hh
  obtain ⟨i, hi, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  have hl : band S r v i = c := (mem_filter.mp hi).2
  have hw : 0 < S.width r (v, i) := Nat.pos_of_ne_zero hpos
  have hx : (v, c) = span S r (v, i) := by simp only [span, hl]
  rw [hx] at hy ⊢
  cases he : S.peer r (v, i) with
  | none => rw [exterior S r he] at hy; cases hy
  | some q =>
    obtain ⟨hq, hl, _⟩ := linked S r pr hr hk ne hw he
    have hb := pr _ _ he
    have heq := Option.some.inj (hy.symm.trans hq)
    rw [heq]
    refine ⟨(linked S r pr hr hk ne (hw.trans_eq hb.2.1) hb.1).1, hl, ?_⟩
    simpa only [side] using hb.2.2

end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end

/-! # Local pin bijections and table values after merging -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Coloring
open scoped Classical

variable {F : Type} {d k e : ℕ} (P : Pattern F d k e) (Q : Pattern F d k (d + 2))
  (b : B d → B d) (h : Q = pattern P b)

private def rename (j : B k) (p : P.Pin j) : Q.Pin j :=
  ⟨lane P j p.1, offset P j p.1 + p.2.val, by
    rw [h]; exact (index P j p).2.isLt⟩

private theorem rename_bijective (j : B k) (hu : Function.Bijective (index P j)) :
    Function.Bijective (rename P Q b h j) := by subst Q; exact hu

private theorem rename_table (j : B k) (t : Q.Pin j → Bool) :
    Q.value j (fun q i => t ⟨q, i⟩) =
    P.value j (fun q i => t (rename P Q b h j ⟨q, i⟩)) := by subst Q; rfl

variable (S : Scheme F) (r : S.format.obj) (pr : S.Proper r) (hk : S.k = 0)
local notation "M" => scheme S
local notation "R" => rows S r

def pins (v : S.Vtx) : S.LocalPin r v ≃ (M).LocalPin R v :=
  Equiv.ofBijective (rename _ _ _ (at_row S r v) v.2.2)
    (rename_bijective _ _ _ (at_row S r v) v.2.2
      (bijective _ _ (fun i j _ _ hl ho => distinct S r pr v i j hl ho hk)))

theorem table (v : S.Vtx) (t : (M).LocalPin R v → Bool) :
    (M).table R v t = S.table r v (t ∘ pins S r pr hk v) :=
  rename_table _ _ _ (at_row S r v) v.2.2 t

variable [Field F] {x y : Wire} {G : Diagram F x y}
  (a : S.Seating r G)

def seat : (M).Seating R G where
  vertex := a.vertex
  pin v := (a.pin v).trans (pins S r pr hk (a.vertex v))
  cover p := a.cover (S.port r p.1.1 ((pins S r pr hk p.1.1).symm ⟨p.1.2, p.2⟩))
  sample v t := (table S r pr hk _ t).trans (a.sample v _)
  vacant v hv t := (table S r pr hk _ t).trans (a.vacant v hv _)

/-- All offsets refer to the original source lane, including at a
destination with a different local lane enumeration. -/
theorem seat_ends (t : G.End) :
    let p := a.ends t
    let q := (seat S r pr hk a).ends t
    q.1 = span S r p.1 ∧ q.2.val = start S r p.1.1 p.1.2 + p.2.val := by
  obtain ⟨⟨v, i⟩, rfl⟩ := G.portEquiv.surjective t
  dsimp only
  rw [Scheme.Seating.ends_at, Scheme.Seating.ends_at]
  exact ⟨rfl, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end

/-! # Merging the bundles of a loopless board -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F} {r : D.format.obj}
  {P : Rounds.Board F x y D.scheme.h} (p : D.Presents r P)
  (hl : ∀ e, P.diagram.source e ≠ P.diagram.target e)

local notation "S" => D.scheme
local notation "M" => scheme D.scheme
local notation "R" => rows D.scheme (Prod.fst r)

private theorem ends_host (t : P.diagram.End) :
    (p.pres.toSeating.ends t).1.1.1 = p.host (P.place (P.diagram.station t)).1 := by
  obtain ⟨⟨v, i⟩, rfl⟩ := P.diagram.portEquiv.surjective t
  rw [p.pres.toSeating.ends_at, Diagram.station_port]
  exact congrArg Prod.fst (p.vertex v)

include p hl in
theorem across : Across (S) r.1 := by
  have sep (e : P.diagram.E) :
      (p.pres.toSeating.ends (.inl (.inr e))).1.1.1 ≠
      (p.pres.toSeating.ends (.inr (.inr e))).1.1.1 := by
    rw [ends_host, ends_host]
    exact fun he => hl e (P.one (Prod.ext (p.host.injective he) (P.edge e).1.symm))
  intro v w i j hp he
  obtain ⟨t, ht⟩ := p.pres.toSeating.ends.surjective ⟨(v, i), 0, hp⟩
  have h : (p.pres.toSeating.ends t).1 = (v, i) := congrArg Sigma.fst ht
  rw [← h] at he
  rcases t with (q|q)|(q|q)
  · rw [p.pres.input] at he; cases he
  · have hw := Option.some.inj ((p.pres.internal q).1.symm.trans he)
    simpa only [h, hw] using sep q
  · rw [p.pres.output] at he; cases he
  · have hw := Option.some.inj (((p.pres.internal q).symm p.pres.proper).1.symm.trans he)
    simpa only [h, hw] using (sep q).symm

variable (hk : D.scheme.k = 0)

def presentation : (M).Presentation R P.diagram where
  toSeating := seat (S) r.1 p.pres.proper hk p.pres.toSeating
  proper := proper (S) r.1 p.pres.proper p.reciprocal hk (across p hl)
  internal e := by
    obtain ⟨h, h'⟩ := p.pres.internal e
    obtain ⟨he, _, ho⟩ := linked (S) r.1 p.pres.proper p.reciprocal hk (across p hl)
      (Nat.zero_lt_of_lt (p.pres.toSeating.ends (.inl (.inr e))).2.isLt) h
    have a := seat_ends (S) r.1 p.pres.proper hk p.pres.toSeating (.inl (.inr e))
    have b := seat_ends (S) r.1 p.pres.proper hk p.pres.toSeating (.inr (.inr e))
    exact ⟨by rw [a.1, b.1, he], by rw [a.2, b.2, ho, h']⟩
  input i := by
    rw [(seat_ends (S) r.1 p.pres.proper hk p.pres.toSeating _).1]
    exact exterior (S) r.1 (p.pres.input i)
  output i := by
    rw [(seat_ends (S) r.1 p.pres.proper hk p.pres.toSeating _).1]
    exact exterior (S) r.1 (p.pres.output i)

def present : (template D).Presents (record D r) P where
  pres := presentation p hl hk
  host := p.host
  vertex := p.vertex
  directed t := by
    have he := (seat_ends (S) r.1 p.pres.proper hk p.pres.toSeating t).1
    exact (congrArg ((M).direction R) he).trans ((side (S) r.1 _).trans (p.directed t))
  live := p.live
  closed := p.closed
  reciprocal := p.reciprocal
  edge := p.edge
  core := p.core
  load := p.load

theorem ends (t : P.diagram.End) :
    let x := p.pres.toSeating.ends t
    let y := (present p hl hk).pres.toSeating.ends t
    y.1 = span (S) r.1 x.1 ∧ y.2.val = start (S) r.1 x.1.1 x.1.2 + x.2.val :=
  seat_ends (S) r.1 p.pres.proper hk p.pres.toSeating t

end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end

/-! # Preparing the reciprocal channel array once per host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Coloring Finset

variable (F : Type) [Field F] {m d t : ℕ} (hm : m ≤ t) (hd : 2 ^ d ≤ t)
include hm hd

private theorem check_code (k : B d) :
    Cheap F 0 t (.pair (.addr m) (.addr m)) (.addr d)
      (fun x => if x.1 = x.2 then k else 0) 7 := by
  have hw : d ≤ t := Nat.lt_two_pow_self.le.trans hd
  have ha : (Format.pair (.addr m) (.addr m)).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp; ring_nf; omega
  have hb : (Format.pair (.addr d) (.addr d)).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp; ring_nf; omega
  have kk := Cheap.const F ha hb (k, 0)
  have h := (kk.pair (cheap_eq F hm)).comp ((cheap_select F d).widen hw)
  convert h.mono (d := 7) (by decide) using 1
  funext x
  simp

abbrev Masks (m d : ℕ) := Format.vec m (.vec d (.addr d))

def reverse (x : (Neighborhood.Rows m d).obj) : (Masks m d).obj :=
  fun i j => ∑ k, if x (x i j) k = i then k else 0

theorem cheap_reverse : Cheap F m t (Neighborhood.Rows m d) (Masks m d) reverse 24 := by
  have hw : d ≤ t := Nat.lt_two_pow_self.le.trans hd
  have hp : (Perm m).width ≤ 2 ^ m * (100 + t) ^ 2 :=
    (column_width m hm).trans (by gcongr <;> omega)
  have pos := Cheap.const F (Neighborhood.width hm hd) hp id
  have get := Cheap.lookup F m t (.addr m) hm (by simpa)
  have pair (j k : B d) : Cheap F m t (Neighborhood.Rows m d) (Column m d)
      (fun x i => if x (x i j) k = i then k else 0) 14 := by
    have col := ((Neighborhood.column F hm hd k).pair (Neighborhood.column F hm hd j)).comp get
    exact ((col.pair pos).zip.comp (Cheap.map _ fun _ => check_code F hm hd k)).mono (by decide)
  let D := Format.vec d (.vec d (.vec m (.addr d)))
  let A := Format.vec m (.vec d (.vec d (.addr d)))
  have ha : A.width ≤ 2 ^ m * (100 + t) ^ 3 := by
    simp only [A, Format.width_vec, Format.width_addr]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ t * (t * t) := by gcongr
      _ ≤ _ := by ring_nf; omega
  have eq : D.width = A.width := by simp only [D, A, Format.width_vec]; ring
  have all := Cheap.share _ (fun j => Cheap.share _ (pair j) hd) hd
  have swap : Cheap F m t D A (fun x i j k => x j k i) 4 :=
    Cheap.project F (eq.le.trans ha) ha (fun i => (i.2.1, i.2.2.1, i.1, i.2.2.2)) (fun _ _ => rfl)
  have sums : Cheap F 0 t (.vec d (Column d d)) (Column d d) (fun x j => ∑ k, x j k) 12 := by
    have lift {A D : Format} {f : A.obj → D.obj} {c} (h : Cheap F d t A D f c) :
        Cheap F 0 t A D f (c + 1) := by
      obtain ⟨n, hn, hc⟩ := h
      refine ⟨n, hn, hc.trans ?_⟩
      rw [pow_zero, one_mul, pow_succ']
      exact Nat.mul_le_mul_right _ (by omega)
    exact lift (Cheap.map _ fun _ => lift (SpanPlan.cheap_sum F hw))
  exact ((all.comp swap).comp (Cheap.map _ fun _ => sums)).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end

/-! # Local relabeling after reciprocal channels have been computed -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Coloring

variable {F : Type} [Field F] (D : Template F)

local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "Q" => Masks m d
local notation "A" => D.format.pair Q

private def nav (r : D.format.obj) : (Neighborhood.Rows m d).obj := D.nav r

private def emit (x : (A).obj) : (template D).format.obj :=
  (fun i => ((x.1.1 i).1, fun z => (key D.scheme).serial ((x.1.1 i).2 z, x.2 i)), x.1.2)

private theorem emit_net : Circuit F (A) (template D).format (emit D)
    ((A).width + 2 * (template D).format.width) := by
  let K := key D.scheme
  let e : slots (word K.width) ≃ K.pins :=
    @Fintype.equivOfCardEq _ _ (slotsFintype _) K.finite ((card_slots _).trans (wd_word _))
  have he (x : K.obj) (i) : (Format.addr K.width).code (K.serial x) i = K.code x (e i) := by
    rw [Format.serial, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  let pick (i : B m) (j : B D.scheme.h) : K.pins → (A).pins
    | .inl a => .inl (.inl (i, .inr (j, a)))
    | .inr a => .inr (i, a)
  let read : (template D).format.pins → (A).pins
    | .inl (i, .inl a) => .inl (.inl (i, .inl a))
    | .inl (i, .inr (j, a)) => pick i j (e a)
    | .inr a => .inl (.inr a)
  refine Circuit.project read ?_
  rintro x (⟨i, j | ⟨j, a⟩⟩ | z)
  · rfl
  · refine (he ((x.1.1 i).2 j, x.2 i) a).trans ?_
    change _ = (A).code x (pick i j (e a))
    cases e a <;> rfl
  · rfl

def cost := 8 * D.format.width + 2 * (template D).format.width + 2 * (2 ^ m * (100 + m + 2 ^ d) ^ 24)

/-- Long-address comparisons are shared by all blocks. Per occurrence
only the old label and the short reciprocal array are copied. -/
theorem record_net : Circuit F D.format (template D).format (record D) (cost D) := by
  have get : Circuit F D.format (Neighborhood.Rows m d) (nav D)
      (D.format.width + 2 * (Neighborhood.Rows m d).width) :=
    Circuit.project (fun q => .inl (q.1, .inl q.2)) (fun _ _ => rfl)
  obtain ⟨n, hn, hc⟩ := cheap_reverse F (Nat.le_add_right m (2 ^ d)) (Nat.le_add_left (2 ^ d) m)
  have c := ((Circuit.id F D.format).pair (get.comp hn)).comp (emit_net D)
  refine c.mono ?_
  unfold cost
  rw [show (A).width = D.format.width + (Q).width from Format.width_pair .., add_assoc 100]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end

/-!
# Merged exterior payloads

Each old span is one fragment. At the sending end use the old order.
At the receiving end group by destination lane, then old lane. Both
lists name each fragment by its sending index.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
open Coloring
open scoped Classical

variable {F : Type} (S : Scheme F) (r : S.format.obj)

theorem ordered {v : S.Vtx} {i j : B S.e}
    (hi : S.peer r (v, i) = none) (hj : S.peer r (v, j) = none)
    (hc : band S r v i = band S r v j) (ho : i < j) :
    start S r v i + S.width r (v, i) ≤ start S r v j := by
  apply before _ _ hc
  have hi' := Option.map_eq_none_iff.mp hi
  have hj' := Option.map_eq_none_iff.mp hj
  simpa [order, mate, hi', hj'] using ho

abbrev dim := S.k + (S.d + 2 + S.e)

abbrev cat {i j : ℕ} (a : B i) (b : B j) : B (i + j) := (Match.rowIndex i j).symm (a, b)

def slot (b : Bool) (P : Pattern F S.d S.k S.e) (v : B S.k) (i : B S.e) :=
  cat v (cat (if b then lane P v i else 0) i)

def pos (b : Bool) (t : S.Span) : B (S.h + dim S) :=
  cat t.1.2.1 (slot S b (S.pattern r t.1) t.1.2.2 t.2)

def fragment (w : ℕ) (b : Bool) (P : Pattern F S.d S.k S.e)
    (z : B S.h) (j : B (dim S)) : (SpanPlan.header w 0 (S.h + dim S)).obj :=
  let v := (Match.rowIndex S.k (S.d + 2 + S.e) j).1
  let i := (Match.rowIndex (S.d + 2) S.e (Match.rowIndex S.k (S.d + 2 + S.e) j).2).2
  let n := if P.peer v i = none ∧ j = slot S b P v i then P.width v i else 0
  (0, Fin.ofNat (2 ^ w) n, cat z (slot S false P v i))

def program (w : ℕ) : SpanProgram S 0 w (dim S) :=
  fun l z => (fragment S w false (S.decode l) z, fun _ => fragment S w true (S.decode l) z)

def list (w : ℕ) (b : Bool) (i : B S.m) (j : B (S.h + dim S)) :=
  let z := Match.rowIndex S.h (dim S) j
  fragment S w b (S.decode ((r i).2 z.1)) z.1 z.2

theorem send (w : ℕ) : (program S w).send r = list S r w false := rfl

theorem no_suffix {m : ℕ} (v : B m) : Match.rowIndex m 0 v = (v, 0) := by
  apply (Match.rowIndex m 0).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  change v.val = 0 + 1 * v.val
  omega

theorem take (w : ℕ) : (program S w).take r = list S r w true := by
  funext i j
  simp only [SpanProgram.take, SpanProgram.plan, SpanProgram.reorder, no_suffix, program, list]

theorem row_entry (w : ℕ) (b : Bool) (q : S.Span) :
    list S r w b q.1.1 (pos S r b q) =
      (0, Fin.ofNat (2 ^ w) (S.borderLen r q), pos S r false q) := by
  simp only [list, fragment, pos, slot, cat, Equiv.apply_symm_apply, Scheme.pattern, and_true]
  simp only [Scheme.borderLen, Scheme.peer, Scheme.pattern, Scheme.width, Option.map_eq_none_iff]

theorem row_cover (w : ℕ) (b : Bool) (i : B S.m) (j : B (S.h + dim S))
    (hj : 0 < (list S r w b i j).2.1.val) :
    ∃ q, 0 < S.borderLen r q ∧ q.1.1 = i ∧ pos S r b q = j := by
  obtain ⟨⟨z, a⟩, rfl⟩ := (Match.rowIndex S.h (dim S)).symm.surjective j
  let p := S.decode ((r i).2 z)
  let v := (Match.rowIndex S.k (S.d + 2 + S.e) a).1
  let n := (Match.rowIndex (S.d + 2) S.e (Match.rowIndex S.k (S.d + 2 + S.e) a).2).2
  simp only [list, Equiv.apply_symm_apply, fragment] at hj
  change 0 < (Fin.ofNat (2 ^ w) (if p.peer v n = none ∧ a = slot S b p v n then p.width v n else 0)).val at hj
  split at hj
  · rename_i he
    refine ⟨((i, z, v), n), ?_, rfl, ?_⟩
    · have hw := lt_of_lt_of_le hj (Nat.mod_le _ _)
      simp only [Scheme.borderLen, Scheme.peer, Option.map_eq_none_iff, Scheme.width]
      change 0 < if p.peer v n = none then p.width v n else 0
      rwa [if_pos he.1]
    · exact congrArg (cat z) he.2.symm
  · simp at hj

end OAI.LinearAlgebra.MatrixExponent.Assembly.Merge
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Network -/

/-! # Recovering both projected graph masks on the child address list -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F T : Type} (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (Δ C : ℕ)

abbrev ChildHeader := Format.vec (D.size a) (.pair (.pair .bit .bit) (Group.Flags (D.degree a Δ C)))

def childHeader (r : D.format.obj) : (D.ChildHeader a Δ C).obj :=
  fun i => ((D.childLive a r i, D.childFrozen a r i),
    fun j => (true, Child.coreFlags (D.childNav a ha Δ C r) (D.childCore a ha Δ r) i j))

variable [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ} {r : D.format.obj}
  {G : HostNet F L D.scheme.h u} (p : D.Encodes r G) (hd : 0 < Δ) (hc : Δ ≤ C)

local notation "H" => Child.host p.post.host (D.scheme.h - a)
local notation "nav" => D.childNav a ha Δ C r
local notation "meta" => D.childHeader a ha Δ C r
local notation "Q" => G.project a ha Δ C hc

theorem child_frozen (v : Site G.V (D.scheme.h - a)) :
    D.childFrozen a r (H v) = true ↔ G.frozen v.1 := by
  rw [childFrozen, Child.host_parts]
  exact p.frozen v.1

include hd hc in
theorem child_closed (v : Site G.V (D.scheme.h - a)) (j : B (D.degree a Δ C)) :
    nav (H v) j ∈ Set.range H := by
  obtain ⟨w, _, hw⟩ := ((D.child_presents a ha p).mem (D.bound_pos Δ C hd hc) v _).mp ⟨j, rfl⟩
  exact ⟨w, hw⟩

include hd in
theorem child_edge (v w : Site G.V (D.scheme.h - a)) :
    w ∈ (if D.full then (Q).N else (Q).C) v ↔
      ∃ j, nav (H v) j = H w ∧ ((meta (H v)).2 j).1 = true := by
  have he : (∃ j, nav (H v) j = H w) ↔ w ∈ cube (near (D.adj G) (D.bound Δ C)) v := by
    refine ((D.child_presents a ha p).mem (D.bound_pos Δ C hd hc) v _).trans ?_
    simp
  simp only [childHeader, and_true]
  rw [he]
  by_cases ht : D.full = true
  · rw [adj, bound, if_pos ht, if_pos ht, if_pos ht]
    rfl
  · rw [adj, bound, if_neg ht, if_neg ht, if_neg ht]
    rfl

include hd in
theorem child_core (v w : Site G.V (D.scheme.h - a)) :
    w ∈ (Q).C v ↔ ∃ j, nav (H v) j = H w ∧ ((meta (H v)).2 j).2 = true := by
  have he : (∃ j, D.childCore a ha Δ r (H v) j = H w) ↔ w ∈ (Q).C v := by
    refine ((D.core_presents a ha p).mem hd v _).trans ?_
    change (∃ u ∈ cube (near G.C Δ) v, H u = H w) ↔ w ∈ cube (near G.C Δ) v
    simp
  simp only [childHeader, Child.coreFlags, decide_eq_true_eq]
  constructor
  · intro hw
    have hh := D.child_hop a ha Δ C p hd hc v w hw
    exact ⟨_, hh, by rw [hh]; exact he.mpr hw⟩
  · rintro ⟨j, hj, k, hk⟩
    exact he.mp ⟨k, hk.trans hj⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-!
# Computing the common affine color on grouped records

The first pass only reads the interval tags and outgoing stubs. Each
group at a live host votes for all the colors at once. Unused hosts
always give a zero ballot.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (b : ℕ)

abbrev Candidate := Branches.format D.scheme.m a ((D.scheme.h - a) + D.scheme.e) b

abbrev Source := Window.Source D.scheme (D.scheme.h - a) b
abbrev Batch := Fmt.groups D.scheme.m D.scheme.d a (D.Source a b)

def light (i : B ((D.scheme.h - a) + 1)) (j : B (D.scheme.h - a)) := decide (thick (colorIndex (D.scheme.h - a) i) ((cellIndex (D.scheme.h - a)).symm j))

def recolor (x : (D.Source a b).obj) (c : B ((D.scheme.h - a) + 1)) : (D.Source a b).obj :=
  (x.1, x.2.1, D.light a c, x.2.2.2)

def score (x : (D.Source a b).obj) (c : B ((D.scheme.h - a) + 1)) : B ((D.scheme.h - a) + D.scheme.e + 1) :=
  let row := Match.rows (D.recolor a b x c).2.2
  ⟨(Finset.univ.filter fun i => row.control.1 i).card, by
    refine (Finset.card_filter_le _ _).trans_lt ?_
    rw [Finset.card_univ, Fintype.card_fin, pow_succ]
    have : 0 < (2 : ℕ) ^ ((D.scheme.h - a) + D.scheme.e) := by positivity
    omega⟩

abbrev Vote := Format.vec ((D.scheme.h - a) + 1) (.addr ((D.scheme.h - a) + D.scheme.e + 1))
def vote (x : Bool × (D.Source a b).obj) : (D.Vote a).obj :=
  if x.1 then D.score a b x.2 else fun _ => 0

def sample (r : D.format.obj) (X : (D.Batch a b).obj) (i : B (D.scheme.m + a)) :=
  let y := Match.rowIndex D.scheme.m a i
  (D.live r y.1, (X y.1).2 y.2)

def winner (r : D.format.obj) (X : (D.Batch a b).obj) : B ((D.scheme.h - a) + 1) :=
  elect ⊤ (fun c i => D.vote a b (D.sample a b r X i) c)

def scout (r : D.format.obj) (labels : (Window.Tags D.scheme a (D.scheme.h - a)).obj)
    (x : (D.Candidate a b).obj) : (D.Batch a b).obj :=
  Window.gather D.scheme a (D.scheme.h - a) b (D.position a ha) (r.1, labels, fun _ => false, x)

variable [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ} {r : D.format.obj}
  {G : HostNet F L D.scheme.h u} (p : D.Encodes r G)
  {Δ C k : ℕ} {cost : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ C k cost (G.regroup a ha).load)

theorem nav_eq (v : G.V) (t : B D.scheme.d) :
    p.post.host (p.post.nav v t) = D.nav r (p.post.host v) t := by
  have h : ∃ w, p.post.host w = (r.1 (p.post.host v)).1 t := p.closed v t
  rw [Scheme.Posting.nav, dif_pos h]
  exact h.choose_spec

variable (labels : (Window.Tags D.scheme a (D.scheme.h - a)).obj) (z : (D.Candidate a b).obj)
  (hl : ∀ v i j, labels (p.post.host v) (cellIndex a i) (cellIndex (D.scheme.h - a) j) = intervalCode (D.scheme.h - a) (g.here (v, i) j).2)

include hl in
theorem records (c : B ((D.scheme.h - a) + 1)) (v : G.V) (i : Cell a) :
    (D.recolor a b ((D.scout a ha b r labels z (p.post.host v)).2 (cellIndex a i)) c).2.2 =
      p.post.records a ha g (colorIndex (D.scheme.h - a) c) (v, i) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext j
    obtain ⟨j, rfl⟩ := (cellIndex (D.scheme.h - a)).surjective j
    let w := (splitCell a ha).symm (i, j)
    simp only [recolor, scout, Window.gather, Scheme.Posting.records, position, Equiv.symm_apply_apply]
    exact Prod.ext (hl v i j) (by rw [Scheme.Posting.localStub, p.block])
  · funext j t
    obtain ⟨j, rfl⟩ := (cellIndex (D.scheme.h - a)).surjective j
    simp only [recolor, scout, Window.gather, Scheme.Posting.records, Equiv.symm_apply_apply]
    change labels (D.nav r (p.post.host v) t) _ _ = _
    rw [← D.nav_eq p]
    exact hl _ _ _

include hl in
theorem winner_eq : colorIndex (D.scheme.h - a) (D.winner a b r (D.scout a ha b r labels z)) =
    p.post.color a ha g (Group.embed p.post.host a) := by
  let X := D.scout a ha b r labels z
  let f := Group.embed p.post.host a
  have he : (fun c i => D.vote a b (D.sample a b r X i) c) = ballots f (p.post.colorScore a ha g) := by
    funext c i
    by_cases h : i ∈ Set.range f
    · obtain ⟨⟨v, j⟩, rfl⟩ := h
      simp only [ballots, f.injective.extend_apply, sample, f, Group.row_embed, vote,
        (p.live _).mpr ⟨v, rfl⟩, ↓reduceIte]
      apply Fin.ext
      simp only [score, Scheme.Posting.colorScore]
      erw [D.records a ha b p g labels z hl c v j]
    · have hz : D.live r (Match.rowIndex D.scheme.m a i).1 ≠ true := by
        intro h'
        obtain ⟨v, hv⟩ := (p.live _).mp h'
        let j := (cellIndex a).symm (Match.rowIndex D.scheme.m a i).2
        refine h ⟨(v, j), (Match.rowIndex _ _).injective ?_⟩
        simp only [f, Group.row_embed, hv, j, Equiv.apply_symm_apply]
      simp only [ballots, Function.extend_apply' _ _ _ h, sample, vote]
      erw [if_neg hz]
  exact congrArg (fun x => colorIndex (D.scheme.h - a) (elect ⊤ x)) he

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! # Recovering both projected graph masks on the child address list -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (Δ C : ℕ)

local notation "m" => D.size a
local notation "d" => D.degree a Δ C
local notation "q" => Child.nextWidth (D.scheme.h - a) Δ D.scheme.d

private abbrev Lists := Format.pair (.pair (D.Status a) (D.Status a)) (.vec m (.vec d .bit))

private def collate (x : (D.Lists a Δ C).obj) : (D.ChildHeader a Δ C).obj :=
  fun i => ((x.1.1 i, x.1.2 i), fun j => (true, x.2 i j))

private theorem collate_net : Circuit F (D.Lists a Δ C) (D.ChildHeader a Δ C)
    (D.collate a Δ C) ((D.Lists a Δ C).width + 34 * (D.ChildHeader a Δ C).width) := by
  have h : Install.Depends ((D.ChildHeader a Δ C).code ∘ D.collate a Δ C ∘ (D.Lists a Δ C).code.symm) 1 := by
    rintro ⟨i, (⟨⟩ | ⟨⟩) | ⟨j, ⟨⟩ | ⟨⟩⟩⟩
    · exact ⟨{.inl (.inl (i, ()))}, by simp, fun x y h => h _ (Finset.mem_singleton_self _)⟩
    · exact ⟨{.inl (.inr (i, ()))}, by simp, fun x y h => h _ (Finset.mem_singleton_self _)⟩
    · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
    · exact ⟨{.inr (i, j, ())}, by simp, fun x y h => h _ (Finset.mem_singleton_self _)⟩
  exact h.bnet F

def headerCost :=
  5 * D.format.width + (5 * D.format.width + D.statusCost a + (D.format.width + 2 * (D.Status a).width)) +
    (5 * D.format.width + D.navCost a d + D.navCost a q + 2 ^ m * (100 + (m + 2 ^ d + 2 ^ q)) ^ 16) +
    ((D.Lists a Δ C).width + 34 * (D.ChildHeader a Δ C).width)

theorem header_net : Circuit F D.format (D.ChildHeader a Δ C)
    (D.childHeader a ha Δ C) (D.headerCost a Δ C) := by
  have hf : Circuit F D.format (D.Status a) (D.childFrozen a) (D.format.width + 2 * (D.Status a).width) :=
    Circuit.project (fun i => .inr ((Match.rowIndex _ _ i.1).1, .inl (.inr i.2))) (fun _ _ => rfl)

  obtain ⟨k, hk, h⟩ := Child.cheap_coreFlags F (t := m + 2 ^ d + 2 ^ q)
    ((Nat.le_add_right m (2 ^ d)).trans (Nat.le_add_right _ _))
    ((Nat.le_add_left (2 ^ d) m).trans (Nat.le_add_right _ _)) (Nat.le_add_left (2 ^ q) _)
  have flags := hk.mono (show k ≤ 2 ^ m * (100 + (m + 2 ^ d + 2 ^ q)) ^ 16 from le_trans (Nat.le_add_left _ _) h)
  have nav : Circuit F D.format (Neighborhood.Rows m d) (D.childNav a ha Δ C) (D.navCost a d) :=
    D.nav_net a ha false (D.bound Δ C)
  have core : Circuit F D.format (Neighborhood.Rows m q) (D.childCore a ha Δ) (D.navCost a q) :=
    D.nav_net a ha true Δ
  have lists := nav.pair core
  have all := (((D.status_net a).pair hf).pair (lists.comp flags)).comp (D.collate_net a Δ C)
  unfold headerCost
  exact all

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-!
# Cost of the common color decision

Only a local group is inspected by a lookup. The large array
of ballots is then reduced by a trivalent integer summation tree.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a b : ℕ)
  {u : ℕ} {L : Set (Table F)}
local notation "j" => (D.scheme.m + a)
local notation "n" => (D.scheme.h - a)
local notation "c" => (n + 1)
local notation "w" => (n + D.scheme.e + 1)

abbrev Poll := D.format.pair (D.Batch a b)
abbrev PollRow := Format.pair .bit (D.Source a b)
abbrev Polls := Format.vec j (D.PollRow a b)
abbrev Votes := Format.vec j (D.Vote a)

def voteTable := weightTable (A := D.PollRow a b) (D := D.Vote a) (D.vote a b) (fun _ => (1 : F))

def pollCost := 4 * ((D.Poll a b).width + 2 * (D.Polls a b).width) +
  2 ^ j * (1 + (D.PollRow a b).width + (D.Vote a).width) +
  4 * (3 * (D.Votes a).width + 2 ^ c * (2 ^ j * (100 + w) ^ 5 + (100 + (c + (w + j))) ^ 42))

theorem sampling :
    Circuit F (D.Poll a b) (D.Polls a b) (fun x => D.sample a b x.1 x.2)
      ((D.Poll a b).width + 2 * (D.Polls a b).width) := by
  let pins : (D.Polls a b).pins → (D.Poll a b).pins
    | (i, .inl t) => .inl (.inr ((Match.rowIndex D.scheme.m a i).1, .inl (.inl t)))
    | (i, .inr t) => .inr ((Match.rowIndex D.scheme.m a i).1, .inr ((Match.rowIndex D.scheme.m a i).2, t))
  exact Circuit.project pins (by rintro _ ⟨i, t|t⟩ <;> rfl)

private theorem tally :
    Circuit F (D.Votes a) (.addr c) (fun x => elect ⊤ fun y t => x t y)
      (3 * (D.Votes a).width + 2 ^ c * (2 ^ j * (100 + w) ^ 5 + (100 + (c + (w + j))) ^ 42)) := by
  let X := Format.vec c (.vec j (.addr w))
  have flip : Circuit F (D.Votes a) X (fun x i t => x t i) ((D.Votes a).width + 2 * X.width) :=
    Circuit.project (fun t => (t.2.1, t.1, t.2.2)) fun _ _ => rfl
  have eq : X.width = (D.Votes a).width := by
    simp only [X, Votes, Vote, Format.width_vec, mul_left_comm]
  rw [eq, show (D.Votes a).width + 2 * (D.Votes a).width = 3 * (D.Votes a).width by omega] at flip
  have hk := flip.comp (election F j c w ⊤)
  simp only [Function.comp_def] at hk
  exact hk

theorem map_winner (hu : 3 ≤ u) (hw : (D.PollRow a b).width + (D.Vote a).width ≤ u)
    (hl : D.voteTable a b ∈ L) :
    Map F u L (D.Poll a b) (.addr c) (fun x => D.winner a b x.1 x.2) (D.pollCost a b) := by
  have lk : Map F u L (D.PollRow a b) (D.Vote a) (D.vote a b)
      (1 + (D.PollRow a b).width + (D.Vote a).width) := Kernel.lookup hw hl
  have v := Map.vec _ (fun _ : B j => lk)
  exact ((Map.circuit hu (D.sampling a b)).comp v).comp (Map.circuit hu (D.tally a))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! # Retaining the parent counters in each grouped window -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring

variable {F : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (b : ℕ)

abbrev WithCount := Format.pair (D.Source a b) (.vec (D.scheme.h - a) (.addr D.count))

abbrev Counted := Fmt.groups D.scheme.m D.scheme.d a (D.WithCount a b)

def counted (x : (D.Poll a b).obj) : (D.Counted a b).obj :=
  fun i => ((x.2 i).1, fun j => ((x.2 i).2 j, fun k => D.counter x.1 i (D.position a ha j k)))

theorem counted_circuit : Circuit F (D.Poll a b) (D.Counted a b) (D.counted a ha b)
    ((D.Poll a b).width + 2 * (D.Counted a b).width) := by
  let pins : (D.Counted a b).pins → (D.Poll a b).pins
    | (i, .inl q) => .inr (i, .inl q)
    | (i, .inr (j, .inl q)) => .inr (i, .inr (j, q))
    | (i, .inr (j, .inr (k, q))) => .inl (.inr (i, .inr (.inr (D.position a ha j k, q))))
  exact Circuit.project pins (by rintro x ⟨i, q | ⟨j, q | ⟨k, q⟩⟩⟩ <;> rfl)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-!
# Preparing the color ballot

Group labels are already determined when the selector seats are
inspected. The first collection uses a dummy color column.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (b : ℕ)
local notation "S" => D.scheme
local notation "n" => (D.scheme.h - a)
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "q" => ((d + 1) * n)
abbrev Request := D.format.pair (D.Candidate a b)
abbrev Elected := Format.vec (m + a) (Group.Labels n)

def columns (y : (D.Elected a).obj) : (Window.Tags S a n).obj :=
  fun v i => y ((Match.rowIndex m a).symm (v, i))

def setup (x : (D.Request a b).obj × (D.Elected a).obj) : (Window.Fields S a n b).obj :=
  (x.1.1.1, D.columns a x.2, fun _ => false, x.1.2)

private theorem setup_net :
    Circuit F ((D.Request a b).pair (D.Elected a)) (Window.Fields S a n b) (D.setup a b)
      (((D.Request a b).pair (D.Elected a)).width + 34 * (Window.Fields S a n b).width) := by
  let A := (D.Request a b).pair (D.Elected a)
  let B := Window.Fields S a n b
  have h : Install.Depends (B.code ∘ D.setup a b ∘ A.code.symm) 1 := by
    have pin (v : B.pins) (t : A.pins) (ht : ∀ x, B.code (D.setup a b x) v = A.code x t) :
        ∃ s : Finset A.pins, s.card ≤ 1 ∧ ∀ x y, (∀ i ∈ s, x i = y i) →
          (B.code ∘ D.setup a b ∘ A.code.symm) x v = (B.code ∘ D.setup a b ∘ A.code.symm) y v := by
      refine ⟨{t}, by simp, fun x y he => ?_⟩
      simp only [Function.comp_apply, ht, Equiv.apply_symm_apply]
      exact he t (by simp)
    rintro (i | (⟨v, i, j⟩ | (j | k)))
    · exact pin _ (.inl (.inl (.inl i))) fun _ => rfl
    · exact pin _ (.inr ((Match.rowIndex m a).symm (v, i), j)) fun _ => rfl
    · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
    · exact pin _ (.inl (.inr k)) fun _ => rfl
  exact h.bnet F

variable (k : ℕ) (B' : ℝ) (Δ C : ℕ)

def tags (r : D.format.obj) := D.columns a (D.intervals a ha k B' Δ C r)

def collect (z : (D.Request a b).obj) :=
  D.scout a ha b z.1 (D.tags a ha k B' Δ C z.1) z.2

def collectCost (v N v' N' p : ℕ) :=
  200 * ((D.Request a b).width + (D.groupInput a).width + (D.Elected a).width +
    (Window.Fields S a n b).width) +
  Group.patchCost m d a n D.count v N + Group.cost (m + a) q n D.count +
    Window.collectCost S a n b v' N' p

variable {v N v' N' p u : ℕ} {L : Set (Table F)} {I : Type*}

theorem computes_collect (hu : 3 ≤ u) (hn : 0 < n)
    (hg : Access F u L (m + q) v N) (hv : (Group.Parcel d a n D.count).width ≤ v)
    (hc : Access F u L (m + d) v' N') (hv' : (Window.LabelSet a n).width ≤ v')
    (hb : Group.arity q n D.count ≤ u)
    (hL : (Group.keys F q n D.count Δ C (D.relative k B') : Set _) ⊆ L)
    (out : Map F u L (.addr D.scheme.ℓ) (Window.Outgoing S) (fun i => (D.scheme.decode i).outgoing) p)
    (X : I → (D.Request a b).obj)
    (hx : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (X i).1.1) :
    Computes F u L (D.Request a b) (D.Batch a b) X (D.collect a ha b k B' Δ C ∘ X)
      (fun _ => 1) (D.collectCost a b v N v' N' p) := by
  let A := D.Request a b
  have pr : Circuit F A D.format Prod.fst (A.width + 2 * D.format.width) :=
    Circuit.project Sum.inl fun _ _ => rfl
  let Y i := D.groups a ha (X i).1
  have g := Computes.of_map (L := L) (x := X) (y := Y)
    (Map.circuit hu (pr.comp (D.groups_circuit a ha))) (fun _ => rfl)
  have h := g.comp (Group.labels_net hu hn hg hv Y hx hb hL)
  have keep := Computes.of_map (L := L) (x := X) (y := X) (Map.circuit hu (Circuit.id F A)) (fun _ => rfl)
  let Z i := D.setup a b (X i, D.intervals a ha k B' Δ C (X i).1)
  have fields := (keep.pair hu h).comp
    (Computes.of_map (y := Z) (Map.circuit hu (D.setup_net a b)) (fun _ => rfl))
  have hit := fields.comp (Window.computes_gather S a n b hu hc hv' out (D.position a ha) Z hx)
  simp only [one_mul] at hit
  refine hit.mono ?_
  have hA : D.format.width ≤ A.width := by simp [A, Request]
  unfold collectCost
  rw [Format.width_pair (D.Request a b) (D.Elected a)]
  unfold A at *
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-!
# A common grouping and matching decision

Inactive hosts cast a zero ballot. The score uses only outgoing
stubs and interval labels; branch selectors cannot affect it.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (b k : ℕ)
  (cost : ℝ) (Δ C : ℕ)
local notation "n" => (D.scheme.h - a)

def chosen (r : D.format.obj) : B (n + 1) :=
  D.winner a b r (D.collect a ha b k cost Δ C (r, fun _ => 0))

omit [Field F] in
theorem choose_eq (v : (D.Request a b).obj) :
    D.chosen a ha b k cost Δ C v.1 = D.winner a b v.1 (D.collect a ha b k cost Δ C v) := by
  unfold chosen winner
  apply congrArg (elect ⊤)
  funext c i
  unfold vote sample
  split <;> rfl

def prepared (v : (D.Request a b).obj) : (D.Poll a b).obj :=
  (v.1, Window.gather D.scheme a n b (D.position a ha)
    (v.1.1, D.tags a ha k cost Δ C v.1, D.light a (D.chosen a ha b k cost Δ C v.1), v.2))

variable [Fintype T] {x y : Wire} {L : Fringe x y T} {u : ℕ} {r : D.format.obj}
  {G : HostNet F L D.scheme.h u} (p : D.Encodes r G) (σ : ℝ) (hu : 0 < u)

structure Selection where
  group : Grouping (inGroup a G.N) (inGroup a G.C) Δ C k cost (G.regroup a ha).load
  tags : ∀ v i j, D.tags a ha k cost Δ C r (p.post.host v) (cellIndex a i) (cellIndex n j) =
    intervalCode n (group.here (v, i) j).2
  matching : Scheme.Posting.Matchings a ha group
  color : matching.color = colorIndex n (D.chosen a ha b k cost Δ C r)
  control : p.post.Controls hu a ha group matching
  saving : (G.X : ℝ) / 4 - (L.Z + σ) ≤ u * (matching.count : ℝ)

theorem selection (hΔ : 0 < Δ) (hC : 0 < C) (hk : 1 ≤ k) (hn : k ≤ n) (hb : 0 < cost)
    (hG : G.Bounded Δ C cost) (hbins : 256 * (coreBins Δ + 1) ≤ 2 ^ k)
    (slack : (2 : ℝ) ^ k * cost * (Fintype.card G.V * 2 ^ a : ℕ) ≤ σ)
    (delayed : D.full = false → n ≤ 32 * Nat.clog 2 (2 * C)) :
    Nonempty (D.Selection a ha b k cost Δ C p σ hu) := by
  obtain ⟨g, hg⟩ := D.grouping a ha p k cost Δ C hΔ hC hk hn hb hG delayed
  have ht v i j : D.tags a ha k cost Δ C r (p.post.host v) (cellIndex a i) (cellIndex n j) =
      intervalCode n (g.here (v, i) j).2 := hg (v, i) j
  obtain ⟨t, hc, hctl, hshrink⟩ :=
    p.post.elected_matching hu a ha g (Group.embed p.post.host a) σ hb hG hbins slack
  exact ⟨⟨g, ht, t, hc.trans (D.winner_eq a ha b p g _ _ ht).symm, hctl, hshrink⟩⟩

namespace Selection
variable {a ha b k cost Δ C p σ hu}

theorem prepared_at (s : D.Selection a ha b k cost Δ C p σ hu)
    (z : (D.Candidate a b).obj) (v : G.V) (i : Cell a) :
    Window.matching D.scheme
      (((D.prepared a ha b k cost Δ C (r, z)).2 (p.post.host v)).2 (cellIndex a i)) =
        p.post.records a ha s.group s.matching.color (v, i) := by
  rw [s.color]
  exact D.records a ha b p s.group _ z s.tags _ v i

end Selection
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! # Reading the elected grouping and matching at every child host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Selection
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T}
  {D : Template F} {P : Gadget F} {z a b k Δ C : ℕ} {ha : a ≤ D.scheme.h}
  {r : D.format.obj} {G : HostNet F L D.scheme.h (P.b * z)} {p : D.Encodes r G}
  {B' σ : ℝ} {hu : 0 < P.b * z} (s : D.Selection a ha b k B' Δ C p σ hu)
  (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b)

local notation "n" => (D.scheme.h - a)

abbrev choices := s.group.Choice s.matching P

def selector : Transcript.Selector s.choices (D.Candidate a b).obj :=
  p.post.branches hu a ha s.group s.matching s.control P hb

variable (i : s.choices) (v : Site (G.V × Cell a) (D.scheme.h - a))

def state : State D.scheme P a D.scheme.h z Δ C k B' where
  T := T
  x := x
  y := y
  L := L
  G := G
  r := r.1
  p := p.post
  ha := ha
  hz := Nat.pos_of_mul_pos_left hu
  g := s.group
  m := s.matching
  ctl := s.control
  i := i
  selector j := Branches.read P ((s.selector hb).write i (p.post.placeGroup a j.1, j.2))
  selected t := p.post.read_branch hu a ha s.group s.matching s.control P hb i t
  v := v

def fields : (Window.Fields D.scheme a n b).obj :=
  (r.1, D.tags a ha k B' Δ C r, D.light a (D.chosen a ha b k B' Δ C r), (s.selector hb).write i)

theorem supplied : (s.state hb i v).Supplied (D.position a ha) (s.fields hb i) where
  old := rfl
  closed := p.closed
  index t j := by
    change D.position a ha (cellIndex a t) j = p.post.block _
    rw [position, Equiv.symm_apply_apply, p.block]
  label v c j := by
    obtain ⟨j, rfl⟩ := (cellIndex n).surjective j
    rw [Equiv.symm_apply_apply]
    exact s.tags v c j
  color j := by
    change decide (thick (colorIndex _ (D.chosen a ha b k B' Δ C r)) ((cellIndex _).symm j)) =
      decide (thick s.matching.color _)
    rw [s.color]
  choice _ _ := rfl

abbrev parents := D.counted a ha b (D.prepared a ha b k B' Δ C (r, (s.selector hb).write i))

def board {d : ℕ} (child : (Neighborhood.Rows (D.scheme.m + (n + 1)) d).obj)
    (live : B (D.scheme.m + (n + 1)) → Bool) (self : ∀ j, child j 0 = j) :
    (s.state hb i v).Board d (D.WithCount a b) Prod.fst where
  parent := s.parents hb i
  child := child
  live := live
  self := self
  view := by
    have H := (s.supplied hb i v).view
    exact ⟨H.nav, H.data, H.recv, H.extra⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Selection
end

/-!
# Selecting a common contraction and checking its branch encoding

At a vacant parent the seat mask is zero. The selector word itself
is retained even there, since nonzero padding must fail the guard.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a b : ℕ) (P : Gadget F)

local notation "n" => (D.scheme.h - a + D.scheme.e)
local notation "M" => D.scheme.m

abbrev Slots := Branches.Slot M a n

def seatIndex : B ((M + a) + n) ≃ D.Slots a :=
  (Match.rowIndex (M + a) n).trans ((Match.rowIndex M a).prodCongr (.refl _))

def mark (x : (D.PollRow a b).obj) : (Side.Input n b).obj :=
  fun i => (x.1 && (Match.rows (Window.matching D.scheme x.2)).control.1 i, x.2.2.1 i)

def marks (x : (D.Poll a b).obj) : (Branches.Marked (D.Slots a) b).obj :=
  fun t => D.mark a b (D.live x.1 t.1.1, (x.2 t.1.1).2 t.1.2) t.2

def layout (x : (D.Poll a b).obj) : Bool :=
  Side.pick (profileOf P ∘ Branches.read P) (D.marks a b x ∘ D.seatIndex a)

def valid (x : (D.Poll a b).obj) : F :=
  ∏ i, Branches.test F (Fintype.card (Branches.Tag P)) (D.marks a b x i).1 (D.marks a b x i).2

namespace Selection

variable {T : Type} [Fintype T] {x y : Wire} {L : Fringe x y T}
  {D a b P} {z k Δ C : ℕ} {ha : a ≤ D.scheme.h}
  {r : D.format.obj} {G : HostNet F L D.scheme.h (P.b * z)} {p : D.Encodes r G}
  {B' σ : ℝ} {hu : 0 < P.b * z} (s : D.Selection a ha b k B' Δ C p σ hu)
  (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b)


local notation "seats" => p.post.seats hu a ha s.group s.matching s.control

theorem mask (t : (D.Candidate a b).obj) (j : D.Slots a) :
    (D.marks a b (D.prepared a ha b k B' Δ C (r, t)) j).1 = true ↔
      j ∈ Set.range seats := by
  let y := D.prepared a ha b k B' Δ C (r, t)
  apply p.post.seats_iff hu a ha s.group s.matching s.control (fun i => (D.marks a b y i).1)
  · rintro ⟨v, i⟩ j
    have hl := (p.live _).mpr ⟨v, rfl⟩
    change (D.live r (p.post.host v) &&
      (Match.rows (Window.matching D.scheme ((y.2 (p.post.host v)).2 (cellIndex a i)))).control.1 j) = _
    rw [hl, Bool.true_and, show Window.matching _ _ = _ from prepared_at D s t v i]
  · rintro ⟨v, i⟩ hv j
    have hl : D.live r v = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      obtain ⟨w, hw⟩ := (p.live v).mp he
      exact hv ⟨(w, (cellIndex a).symm i), Prod.ext hw ((cellIndex _).apply_symm_apply _)⟩
    change (D.live r v && _) = false
    rw [hl, Bool.false_and]

theorem valid_eq (t : (D.Candidate a b).obj) :
    D.valid a b P (D.prepared a ha b k B' Δ C (r, t)) = ((s.selector hb).read t).elim 0 (fun _ => 1) :=
  p.post.guard_branch hu a ha s.group s.matching s.control P hb _ (s.mask t) t

theorem layout_eq (i : s.choices) :
    D.layout a b P (D.prepared a ha b k B' Δ C (r, (s.selector hb).write i)) =
      s.group.layout s.matching P i := by
  let t := (s.selector hb).write i
  let j := D.seatIndex a
  let w := (seats).trans j.symm.toEmbedding
  unfold layout Grouping.layout
  apply Side.pick_eq_side _ (s.group.profile s.matching i) _ w
  · intro z
    refine (s.mask t (j z)).trans ?_
    exact ⟨fun ⟨x, he⟩ => ⟨x, j.symm_apply_eq.mpr he⟩,
      fun ⟨x, he⟩ => ⟨x, j.symm_apply_eq.mp he⟩⟩
  · intro z
    change profileOf P (Branches.read P (t (j (j.symm ((seats) z))))) = _
    rw [Equiv.apply_symm_apply]
    exact congrArg (profileOf P) (p.post.read_branch hu a ha s.group s.matching s.control P hb i z)

end Selection
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! # Checking gadget seats and computing the layout on the same records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a b : ℕ)
local notation "n" => (D.scheme.h - a + D.scheme.e)
local notation "j" => (D.scheme.m + a)

abbrev Entries := Branches.Marked (D.Slots a) b
private abbrev Groups := Format.vec j (Side.Input n b)

def markTable := weightTable (A := D.PollRow a b) (D := Side.Input n b) (D.mark a b) (fun _ => (1 : F))

def markCost :=
  4 * ((D.Poll a b).width + 2 * (D.Polls a b).width) +
    2 ^ j * (1 + (D.PollRow a b).width + (Side.Input n b).width) +
    4 * ((D.Groups a b).width + 2 * (D.Entries a b).width)

variable {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (size : (D.PollRow a b).width + (Side.Input (D.scheme.h - a + D.scheme.e) b).width ≤ u) (allowed : D.markTable a b ∈ L)

include hu size allowed in
theorem map_marks :
    Map F u L (D.Poll a b) (D.Entries a b) (D.marks a b) (D.markCost a b) := by
  let f (x : (D.Groups a b).obj) (i : D.Slots a) := x ((Match.rowIndex _ _).symm i.1) i.2
  have post : Circuit F (D.Groups a b) (D.Entries a b) f
      ((D.Groups a b).width + 2 * (D.Entries a b).width) :=
    Circuit.project (fun t => ((Match.rowIndex _ _).symm t.1.1, t.1.2, t.2)) (fun _ _ => rfl)
  have lk : Map F u L (D.PollRow a b) (Side.Input n b) (D.mark a b)
      (1 + (D.PollRow a b).width + (Side.Input n b).width) := Kernel.lookup size allowed
  have H := ((Map.circuit hu (D.sampling a b)).comp (Map.vec _ (fun _ : B j => lk))).comp
    (Map.circuit hu post)
  convert H using 1
  · funext x i
    simp only [Function.comp_apply, marks, f, sample, Equiv.apply_symm_apply]
  · rfl

def layoutCost (t : ℕ) :=
  D.markCost a b + Fintype.card (D.Slots a) * Branches.charge b +
    4 * ((D.Entries a b).width + 2 * (Side.Input (j + n) b).width) + 4 * (2 ^ (j + n) * (100 + t) ^ 8)

include hu size allowed in
theorem layout_net (P : Gadget F) (t : ℕ) (hw : 2 ^ b ≤ t) (hp : 4 * P.b ≤ 2 ^ t) :
    Action F u L (D.Poll a b) .bit (D.layout a b P) (D.valid a b P) (D.layoutCost a b t) := by
  let profile (i : B b) := profileOf P (Branches.read P i)
  have bound (i : B b) : ∑ s, profile i s < 2 ^ t := by
    unfold profile
    cases Branches.read P i with
    | none => simp [profileOf]
    | some q => exact (P.cost _ q.2.property).trans_le hp
  have perm : Circuit F (D.Entries a b) (Side.Input (j + n) b) (fun x => x ∘ D.seatIndex a)
      ((D.Entries a b).width + 2 * (Side.Input (j + n) b).width) :=
    Circuit.project (fun i => ⟨D.seatIndex a i.1, i.2⟩) (fun _ _ => rfl)
  have mask := D.map_marks a b hu size allowed
  have valid := (Branches.check (J := D.Slots a) (b := b) hu (Fintype.card (Branches.Tag P))).pre mask
  exact (valid.post (Map.circuit hu perm)).post (Side.map_pick profile F hu L _ t hw bound)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-!
# Broadcasting the elected color
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a b : ℕ) {u : ℕ} {L : Set (Table F)}
local notation "n" => (D.scheme.h - a)

abbrev Colors := Format.vec n .bit
abbrev Colored := (D.Poll a b).pair (D.Colors a)

def relight (x : (D.Colored a b).obj) : (D.Poll a b).obj :=
  (x.1.1, fun i => ((x.1.2 i).1, fun j =>
    let r := (x.1.2 i).2 j
    (r.1, r.2.1, x.2, r.2.2.2)))

def lightTable := weightTable (A := .addr (n + 1)) (D := D.Colors a) (D.light a) (fun _ => (1 : F))

theorem relight_net :
    Circuit F (D.Colored a b) (D.Poll a b) (D.relight a b)
      ((D.Colored a b).width + 2 * (D.Poll a b).width) := by
  let read : (D.Poll a b).pins → (D.Colored a b).pins
    | .inr (_, .inr (_, .inr (.inr (.inl k)))) => .inr k
    | i => .inl i
  exact Circuit.project read (by rintro x (i | ⟨i, j|⟨j, k|(k|(k|k))⟩⟩) <;> rfl)

def lightCost := D.pollCost a b + 1 + (n + 1) + (D.Colors a).width +
  40 * (D.Colored a b).width

theorem computes_relight {I : Type*} (hu : 3 ≤ u)
    (hw : (D.PollRow a b).width + (D.Vote a).width ≤ u) (hl : D.voteTable a b ∈ L)
    (hd : n + 1 + (D.Colors a).width ≤ u) (hk : D.lightTable a ∈ L)
    (X : I → (D.Poll a b).obj) :
    Computes F u L (D.Poll a b) (D.Poll a b) X
      (fun i => D.relight a b (X i, D.light a (D.winner a b (X i).1 (X i).2)))
      (fun _ => 1) (D.lightCost a b) := by
  have he : Map F u L (.addr (n + 1)) (D.Colors a) (D.light a)
      (1 + (Format.addr (n + 1)).width + (D.Colors a).width) :=
    Kernel.lookup (by rwa [Format.width_addr]) hk
  have hm := (D.map_winner a b hu hw hl).comp he
  have ht := Computes.of_map (x := X) hm (fun _ => rfl)
  have hi := Computes.of_map (L := L) (x := X) (y := X)
    (Map.circuit hu (Circuit.id F (D.Poll a b))) (fun _ => rfl)
  have h := (hi.pair hu ht).comp (Computes.of_map (Map.circuit hu (D.relight_net a b)) (fun _ => rfl))
  simp only [one_mul, Function.comp_apply] at h
  refine h.mono ?_
  unfold lightCost
  rw [Format.width_addr]
  have hp : (D.Poll a b).width ≤ (D.Colored a b).width := by simp [Colored]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-!
# Grouping and coloring cost from a common input template
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (b k : ℕ)
  (cost : ℝ) (Δ C : ℕ)
local notation "S" => D.scheme
local notation "n" => (D.scheme.h - a)
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "q" => ((d + 1) * n)
local notation "X₀" => D.Request a b

def stubTable := weightTable (A := .addr D.scheme.ℓ) (D := Window.Outgoing S)
  (fun i => (D.scheme.decode i).outgoing) (fun _ => (1 : F))

def tableWidth := D.scheme.ℓ + (Window.Outgoing S).width

def keys : Finset (Table F) :=
  insert D.stubTable (insert (D.lightTable a) (insert (D.voteTable a b)
    (Group.keys F q n D.count Δ C (D.relative k cost))))

theorem card_keys : (D.keys a b k cost Δ C).card ≤ 5 := by
  unfold keys
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Finset.card_insert_le _ _).trans
  exact Nat.add_le_add_right (Group.card_keys F) _

def arity := D.tableWidth + Group.arity q n D.count + (n + 1 + (D.Colors a).width) +
  ((D.PollRow a b).width + (D.Vote a).width)

def prepareCost (v N v' N' : ℕ) :=
  40 * (X₀).width + D.collectCost a b v N v' N' (1 + D.tableWidth) + D.lightCost a b

variable {v N v' N' u : ℕ} {L : Set (Table F)} {I : Type*}

theorem prepare_net (hu : 3 ≤ u) (hn : 0 < n)
    (hg : Access F u L (m + q) v N) (hv : (Group.Parcel d a n D.count).width ≤ v)
    (hc : Access F u L (m + d) v' N') (hv' : (Window.LabelSet a n).width ≤ v')
    (hb : D.arity a b ≤ u) (hL : (D.keys a b k cost Δ C : Set _) ⊆ L)
    (X : I → (X₀).obj)
    (hx : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (X i).1.1) :
    Computes F u L X₀ (D.Poll a b) X (D.prepared a ha b k cost Δ C ∘ X)
      (fun _ => 1) (D.prepareCost a b v N v' N') := by
  unfold arity at hb
  simp only [keys, Finset.coe_insert, Set.insert_subset_iff] at hL
  have out : Map F u L (.addr D.scheme.ℓ) (Window.Outgoing S)
      (fun i => (D.scheme.decode i).outgoing) (1 + D.tableWidth) := by
    have he : (Format.addr D.scheme.ℓ).width + (Window.Outgoing S).width = D.tableWidth := by
      simp [tableWidth]
    rw [← he, ← add_assoc]
    exact Kernel.lookup (by rw [he]; omega) hL.1
  have h := D.computes_collect a ha b k cost Δ C hu hn hg hv hc hv' (by omega) hL.2.2.2 out X hx
  have pr : Circuit F X₀ D.format Prod.fst ((X₀).width + 2 * D.format.width) :=
    Circuit.project Sum.inl fun _ _ => rfl
  have keep := Computes.of_map (L := L) (x := X) (Map.circuit hu pr) (fun _ => rfl)
  let Y i := ((X i).1, D.collect a ha b k cost Δ C (X i))
  have step := D.computes_relight a b hu (by omega) hL.2.2.1 (by omega) hL.2.1 Y
  have val : (fun i => D.relight a b (Y i, D.light a (D.winner a b (Y i).1 (Y i).2))) =
      D.prepared a ha b k cost Δ C ∘ X := by
    funext i
    simp only [Function.comp_apply, prepared, D.choose_eq a ha b k cost Δ C (X i)]
    rfl
  rw [val] at step
  have all := (keep.pair hu h).comp step
  simp only [mul_one] at all
  refine all.mono ?_
  unfold prepareCost
  have he : D.format.width ≤ (X₀).width := by simp [Request]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Issue -/

/-! # Controlled construction of child windows from the elected poll -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (b Δ C : ℕ)

abbrev Raw := Window.Tile.raw D.scheme.m D.scheme.d a (D.scheme.h - a) (D.degree a Δ C) (D.WithCount a b)

def poll_raw (P : Gadget F) (x : (D.Poll a b).obj) : (D.Raw a b Δ C).obj :=
  (D.childLive a x.1, D.layout a b P x, D.childNav a ha Δ C x.1, D.counted a ha b x)

private abbrev Copies := Format.pair D.format (.pair (D.Poll a b) (D.Poll a b))
private abbrev Fields := Format.pair (.pair (D.Status a) (D.Graph a Δ C)) (.pair .bit (D.Counted a b))

def rawCost (t : ℕ) :=
  4 * ((D.Poll a b).width + 2 * (D.Copies a b).width) +
    (D.childCost a Δ C + (D.layoutCost a b t + 4 * ((D.Poll a b).width + 2 * (D.Counted a b).width))) +
    4 * ((D.Fields a b Δ C).width + 2 * (D.Raw a b Δ C).width)

/-- Every poll has a deterministic result. Invalid padded selectors have zero weight. -/
theorem raw_net {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (fit : (D.PollRow a b).width + (Side.Input (D.scheme.h - a + D.scheme.e) b).width ≤ u)
    (allow : D.markTable a b ∈ L) (P : Gadget F) (t : ℕ) (hw : 2 ^ b ≤ t) (hp : 4 * P.b ≤ 2 ^ t) :
    Action F u L (D.Poll a b) (D.Raw a b Δ C) (D.poll_raw a ha b Δ C P) (D.valid a b P)
      (D.rawCost a b Δ C t) := by
  have copy : Circuit F (D.Poll a b) (D.Copies a b) (fun x => (x.1, x, x))
      ((D.Poll a b).width + 2 * (D.Copies a b).width) :=
    Circuit.project (Sum.elim Sum.inl (Sum.elim id id)) (by rintro x (i | (i | i)) <;> rfl)
  let pin : (D.Raw a b Δ C).pins → (D.Fields a b Δ C).pins
    | .inl i => .inl (.inl i)
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr (.inl i)) => .inl (.inr i)
    | .inr (.inr (.inr i)) => .inr (.inr i)
  have reorder : Circuit F (D.Fields a b Δ C) (D.Raw a b Δ C) (fun x => (x.1.1, x.2.1, x.1.2, x.2.2))
      ((D.Fields a b Δ C).width + 2 * (D.Raw a b Δ C).width) :=
    Circuit.project pin (by rintro x (i | (i | (i | i))) <;> rfl)
  have H := (Action.of_map (D.child_map a ha Δ C hu)).par
    ((D.layout_net a b hu fit allow P t hw hp).par (Action.of_map (Map.circuit hu (D.counted_circuit a ha b))))
  have K := (H.pre (Map.circuit hu copy)).post (Map.circuit hu reorder)
  simp only [mul_one, one_mul] at K
  exact K

namespace Selection
variable {D a ha b Δ C} {T : Type} [Fintype T] {x y : Wire} {L : Fringe x y T}
  {P : Gadget F} {z k : ℕ} {r : D.format.obj} {G : HostNet F L D.scheme.h (P.b * z)}
  {p : D.Encodes r G} {B' σ : ℝ} {hu : 0 < P.b * z} (s : D.Selection a ha b k B' Δ C p σ hu)
  (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (i : s.choices) (v : Site (G.V × Cell a) (D.scheme.h - a))

def canonicalBoard : (s.state hb i v).Board (D.degree a Δ C) (D.WithCount a b) Prod.fst :=
  s.board hb i v (D.childNav a ha Δ C r) (D.childLive a r) (D.childSelf a ha Δ C r)

theorem canonical_live : (s.canonicalBoard hb i v).Live := D.child_live a p

theorem poll_raw_eq :
    D.poll_raw a ha b Δ C P (D.prepared a ha b k B' Δ C (r, (s.selector hb).write i)) =
      (s.canonicalBoard hb i v).raw := by
  rw [poll_raw, s.layout_eq hb i]
  rfl

end Selection
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! # Combining selector checks with the child host headers -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a : ℕ) (ha : a ≤ D.scheme.h) (b Δ C : ℕ)

abbrev Headed := (D.Raw a b Δ C).pair (D.ChildHeader a Δ C)

def headed (P : Gadget F) (x : (D.Poll a b).obj) : (D.Headed a b Δ C).obj :=
  (D.poll_raw a ha b Δ C P x, D.childHeader a ha Δ C x.1)

def headedCost (t : ℕ) :=
  4 * ((D.Poll a b).width + 2 * ((D.Poll a b).pair D.format).width) +
    (D.rawCost a b Δ C t + 4 * D.headerCost a Δ C)

theorem headed_net {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (fit : (D.PollRow a b).width + (Side.Input (D.scheme.h - a + D.scheme.e) b).width ≤ u)
    (allow : D.markTable a b ∈ L) (P : Gadget F) (t : ℕ) (hw : 2 ^ b ≤ t) (hp : 4 * P.b ≤ 2 ^ t) :
    Action F u L (D.Poll a b) (D.Headed a b Δ C) (D.headed a ha b Δ C P) (D.valid a b P)
      (D.headedCost a b Δ C t) := by
  have copy : Circuit F (D.Poll a b) ((D.Poll a b).pair D.format) (fun x => (x, x.1))
      ((D.Poll a b).width + 2 * ((D.Poll a b).pair D.format).width) :=
    Circuit.project (Sum.elim id Sum.inl) (by rintro x (i | i) <;> rfl)
  have H := ((D.raw_net a ha b Δ C hu fit allow P t hw hp).par
    (Action.of_map (Map.circuit hu (D.header_net a ha Δ C)))).pre (Map.circuit hu copy)
  simp only [mul_one] at H
  exact H

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! # Reading the new charges from the same window as the new table -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing
open scoped Classical

namespace State.Board
variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k b d : ℕ} {B' : ℝ} {u v : State S P a h z Δ D k B'} {A : Format}
  {read : A.obj → (Window.Source S (h - a) b).obj}

def routed (p : u.Board d A read) (f : A.obj → Cell (h - a) → ℝ) :=
  push (Function.uncurry (u.g.route u.m u.col)) (fun t =>
    f ((p.parent (u.p.placeGroup a t.1).1).2 (u.p.placeGroup a t.1).2) t.2) u.v

theorem routed_eq {p : u.Board d A read} {q : v.Board d A read} (he : p.look = q.look)
    (f : A.obj → Cell (h - a) → ℝ) : p.routed f = q.routed f :=
  push_eq he _ _ (fun _ _ hr t => congrArg (fun s => f s t) (source_eq he hr))

end State.Board

namespace Template
variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T}
  (D : Template F) (a b : ℕ)

def beforePark (x : (D.WithCount a b).obj) (t : Cell (D.scheme.h - a)) :=
  D.park (x.2 (cellIndex _ t))

def beforePast (x : (D.WithCount a b).obj) (t : Cell (D.scheme.h - a)) : ℝ :=
  (D.past (x.2 (cellIndex _ t)) + (D.scheme.decode (x.1.1 (cellIndex _ t))).volume true : ℕ)

namespace Selection

variable {D a b} {P : Gadget F} {z k Δ C : ℕ} {ha : a ≤ D.scheme.h}
  {r : D.format.obj} {G : HostNet F L D.scheme.h (P.b * z)} {p : D.Encodes r G}
  {B' σ : ℝ} {hu : 0 < P.b * z} (s : D.Selection a ha b k B' Δ C p σ hu)
  (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b)
  (i : s.choices) (v : Site (G.V × Cell a) (D.scheme.h - a)) (hc : Δ ≤ C)

local notation "E" => splitAddr G.V a ha
local notation "H" => G.regroup a ha
local notation "pr" => G.project a ha Δ C hc
local notation "Q" => HostNet.contracted pr s.group s.matching (Nat.pos_of_mul_pos_left hu) hc i
local notation "bd" => s.canonicalBoard hb i v

private theorem pos (w : G.V × Cell D.scheme.h) :
    D.position a ha (cellIndex _ (E w).1.2) (cellIndex _ (E w).2) = p.post.block w.2 := by
  change D.position a ha (cellIndex _ ((splitCell a ha) w.2).1)
    (cellIndex _ ((splitCell a ha) w.2).2) = _
  simp only [position, Equiv.symm_apply_apply, Prod.mk.eta, p.block]

theorem routed_park :
    (bd).routed (D.beforePark a b) = push (Q).park L.charge ((pr).place v) := by
  refine Eq.trans ?_ (HostNet.park_route pr s.group s.matching _ hc i v)
  apply congrArg (fun f => push (Function.uncurry (s.group.route s.matching
    (s.group.layout s.matching P i))) f v)
  funext w
  obtain ⟨w, rfl⟩ := (E).surjective w
  change D.park (D.counter r (p.post.host w.1)
    (D.position a ha (cellIndex _ (E w).1.2) (cellIndex _ (E w).2))) = push (H).park L.charge (E w)
  rw [pos (p := p), p.park, G.regroup_park]

theorem routed_past :
    (bd).routed (D.beforePast a b) = ((Q).past ((pr).place v) : ℝ) := by
  refine Eq.trans ?_ (HostNet.past_route pr s.group s.matching _ hc i v)
  apply congrArg (fun f => push (Function.uncurry (s.group.route s.matching
    (s.group.layout s.matching P i))) f v)
  funext w
  obtain ⟨w, rfl⟩ := (E).surjective w
  let j := D.position a ha (cellIndex _ (E w).1.2) (cellIndex _ (E w).2)
  change ((D.past (D.counter r (p.post.host w.1) j) +
    (D.scheme.decode ((r.1 (p.post.host w.1)).2 j)).volume true : ℕ) : ℝ) =
      (G.past ((E).symm (E w)) + Packing.degree (H).pair (E w) * (P.b * z) : ℕ)
  rw [show j = p.post.block w.2 from pos (p := p) w, p.past, Equiv.symm_apply_apply, G.regroup_degree]
  exact congrArg (fun k => ((G.past w + k : ℕ) : ℝ)) (p.post.internal_volume w)

end Selection
end Template
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# The first, validating half of a wire-saving controller

The scheme and optional side information are retained so that the
second half can move exterior records along the selected assignment.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (P : Gadget F) (a : ℕ) (ha : a ≤ D.scheme.h)
    (b k : ℕ) (cost : ℝ) (Δ C : ℕ) (A : Format)

local notation "n" => (D.scheme.h - a)
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "q" => ((d + 1) * n)
local notation "X" => Format.pair (D.format.pair A) (D.Candidate a b)
local notation "Y" => D.scheme.format.pair A
local notation "Z" => Format.pair (D.Headed a b Δ C) Y

def start (x : (X).obj) : (Z).obj :=
  (D.headed a ha b Δ C P (D.prepared a ha b k cost Δ C (x.1.1, x.2)), x.1.1.1, x.1.2)

def check (x : (X).obj) := D.valid a b P (D.prepared a ha b k cost Δ C (x.1.1, x.2))

variable {u N N' v v' : ℕ} {L : Set (Table F)} {I : Type*}

theorem start_net (hu : 3 ≤ u) (hn : 0 < n)
    (hg : Access F u L (m + q) v N) (hv : (Group.Parcel d a n D.count).width ≤ v)
    (hc : Access F u L (m + d) v' N') (hv' : (Window.LabelSet a n).width ≤ v')
    (hb : D.arity a b ≤ u) (hL : (D.keys a b k cost Δ C : Set _) ⊆ L)
    (fit : (D.PollRow a b).width + (Side.Input (n + D.scheme.e) b).width ≤ u)
    (allow : D.markTable a b ∈ L) (t : ℕ) (hw : 2 ^ b ≤ t) (hp : 4 * P.b ≤ 2 ^ t)
    (x : I → (X).obj)
    (recip : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (x i).1.1.1) :
    Computes F u L X Z x (D.start P a ha b k cost Δ C A ∘ x) (D.check P a ha b k cost Δ C A ∘ x)
      (100 * (X).width + D.prepareCost a b v N v' N' + D.headedCost a b Δ C t) := by
  let R := D.Request a b
  let load : (X).obj → R.obj := fun x => (x.1.1, x.2)
  let save : (X).obj → (Y).obj := fun x => (x.1.1.1, x.1.2)
  have hload : Circuit F X R load ((X).width + 2 * R.width) :=
    Circuit.project (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (by rintro x (i|i) <;> rfl)
  have hsave : Circuit F X Y save ((X).width + 2 * (Y).width) :=
    Circuit.project (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr))
      (by rintro x (i|i) <;> rfl)
  have h₁ := Computes.of_map (L := L) (x := x) (Map.circuit hu hload) (fun _ => rfl)
  have h₂ := D.prepare_net a ha b k cost Δ C hu hn hg hv hc hv' hb hL (load ∘ x) recip
  have h₃ := D.headed_net a ha b Δ C hu fit allow P t hw hp
  have h₄ := Computes.of_map (L := L) (x := x) (Map.circuit hu hsave) (fun _ => rfl)
  have h := ((h₁.comp h₂).comp (Computes.of_action h₃ (fun _ => rfl) (fun _ => rfl))).pair hu h₄
  simp only [one_mul, mul_one] at h
  refine h.mono ?_
  simp only [R, Request, format, Format.width_pair]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! # Widths of the lookup tables in the first half of the contraction -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring
open scoped Classical
variable {F : Type} [Field F] (D : Template F) (a b k : ℕ) (cost : ℝ) (Δ C : ℕ)

theorem keys_width (s : Table F) (hs : s ∈ D.keys a b k cost Δ C) :
    Processor.arity s ≤ D.arity a b := by
  simp only [keys, Finset.mem_insert] at hs
  unfold arity
  rcases hs with rfl | rfl | rfl | h
  · simp only [stubTable, Processor.arity, weightTable, lookup, wd_word, Format.width_addr, tableWidth]
    omega
  · simp only [lightTable, Processor.arity, weightTable, lookup, wd_word]
    rw [Format.width_addr]
    omega
  · simp only [voteTable, Processor.arity, weightTable, lookup, wd_word]
    omega
  · have := Group.arity_keys F h
    omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! # A family of elected wire-saving branches with one common decoder -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing History
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (P : Gadget F) (a : ℕ) (ha : a ≤ D.scheme.h)
  (b k : ℕ) (cost : ℝ) (Δ C z : ℕ) (σ : ℝ) (hu : 0 < P.b * z)

structure Branch where
  T : Type
  [finite : Fintype T]
  x : Wire
  y : Wire
  L : Fringe x y T
  G : HostNet F L D.scheme.h (P.b * z)
  r : D.format.obj
  p : D.Encodes r G
  s : D.Selection a ha b k cost Δ C p σ hu
  i : s.choices
  v : Site (G.V × Cell a) (D.scheme.h - a)

attribute [instance] Branch.finite

variable {P z} {hz : 0 < z}

abbrev after (M : Book D.scheme P z hz) (e cap : ℕ) (K : Meter) : Template F where
  scheme := M.scheme (D.size a) (D.degree a Δ C) a e cap
  count := K.count
  load := K.load
  park := K.park
  past := K.past
  order := Post.order (D.degree a Δ C) e M.d cap
  full := D.full

namespace Branch
variable {D a ha b k cost Δ C σ hu} (t : D.Branch P a ha b k cost Δ C z σ hu)
    (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (hc : Δ ≤ C)

abbrev state := t.s.state hb t.i t.v
abbrev board := t.s.canonicalBoard hb t.i t.v
abbrev layout := HostNet.contracted (t.G.project a ha Δ C hc) t.s.group t.s.matching
  (Nat.pos_of_mul_pos_left hu) hc t.i

variable {e : ℕ} (M : Book D.scheme P z hz) (room : (t.state hb).Room e) (cap : ℕ)

abbrev assign := (t.board hb).assign M room cap hc
abbrev Ready := (t.state hb).Ready M room cap (t.assign hb hc M room cap) (D.childNav a ha Δ C t.r)
abbrev records := (t.state hb).records M room cap (t.assign hb hc M room cap)
abbrev written := (t.state hb).output M room cap (t.assign hb hc M room cap) (D.childNav a ha Δ C t.r)

/-- Only occupied child addresses carry counters. -/
def counters (K : Meter) : B (D.size a) → B a → B K.count :=
  Function.extend (Child.host t.p.post.host (D.scheme.h - a))
    (fun v j => K.read (t.layout hc) (v, (cellIndex a).symm j)) (fun _ _ => 0)

theorem counters_at (K : Meter) (v : Site t.G.V (D.scheme.h - a)) (j : Cell a) :
    t.counters hc K (Child.host t.p.post.host (D.scheme.h - a) v) (cellIndex a j) =
      K.read (t.layout hc) (v, j) := by
  rw [counters, (Child.host _ _).injective.extend_apply, Equiv.symm_apply_apply]

theorem counters_vacant (K : Meter) (i : B (D.size a)) (j : B a) (hi : D.childLive a t.r i = false) :
    t.counters hc K i j = 0 := by
  rw [counters, Function.extend_apply' _ _ _ (fun h => Bool.noConfusion (hi.symm.trans ((D.child_live a t.p i).mpr h)))]

end Branch
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! # The charge counter of a child depends only on its local window -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Branch
open Coloring Packing History State.Board
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {P : Gadget F} {a : ℕ} {ha : a ≤ D.scheme.h}
    {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ} {hu : 0 < P.b * z} {hz : 0 < z} {e : ℕ}
    {s t : D.Branch P a ha b k cost Δ C z σ hu}
    {hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b} {hc : Δ ≤ C}
    {M : Book D.scheme P z hz} {rs : (s.state hb).Room e} {rt : (t.state hb).Room e} {cap : ℕ}
    (hs : s.Ready hb hc M rs cap) (ht : t.Ready hb hc M rt cap)
    {v : Site (s.G.V × Cell a) (D.scheme.h - a)} {w : Site (t.G.V × Cell a) (D.scheme.h - a)}

include hs ht in
theorem counters_eq (he : ((s.board hb).recenter v).look = ((t.board hb).recenter w).look) (K : Meter) :
    s.counters hc K (Child.host s.p.post.host (D.scheme.h - a) (v.1.1, v.2)) (cellIndex a v.1.2) =
    t.counters hc K (Child.host t.p.post.host (D.scheme.h - a) (w.1.1, w.2)) (cellIndex a w.1.2) := by
  let X := (s.G.project a ha Δ C hc).place v
  let Y := (t.G.project a ha Δ C hc).place w
  have h := (agrees he).1.localRecord (le_refl 8) M (rs.recenter v) (rt.recenter w)
    cap (s.assign hb hc M rs cap) (t.assign hb hc M rt cap) (index_eq he) hs.ranked ht.ranked
  have hr := ((s.state hb).record_at M rs cap (s.assign hb hc M rs cap) v).trans
    (h.trans ((t.state hb).record_at M rt cap (t.assign hb hc M rt cap) w).symm)
  let Z := M.scheme (D.size a) (D.degree a Δ C) a e cap
  have eq : hs.posting.atBlock X = ht.posting.atBlock Y :=
    congrArg (Z.decode ∘ (Post.record (D.degree a Δ C) e M.d (.addr cap)).serial) hr
  have internal := (hs.posting.internal_volume X).symm.trans
    ((congrArg (fun r => r.volume true) eq).trans (ht.posting.internal_volume Y))
  have external := (hs.posting.exterior_volume X).symm.trans
    ((congrArg (fun r => r.volume false) eq).trans (ht.posting.exterior_volume Y))
  have park := (s.s.routed_park hb s.i v hc).symm.trans
    ((routed_eq he (D.beforePark a b)).trans (t.s.routed_park hb t.i w hc))
  have past := (s.s.routed_past hb s.i v hc).symm.trans
    ((routed_eq he (D.beforePast a b)).trans (t.s.routed_past hb t.i w hc))
  rw [counters_at, counters_at]
  exact congr (congrArg₂ K.encode (congrArg₂ (· + ·) external internal) park) (Nat.cast_injective past)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Branch
end

/-! # The encoded output of a selected subround -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Branch
open Coloring Packing History
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {P : Gadget F} {a : ℕ} {ha : a ≤ D.scheme.h}
    {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ} {hu : 0 < P.b * z} {hz : 0 < z} {e : ℕ}
    (t : D.Branch P a ha b k cost Δ C z σ hu)
    (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (hc : Δ ≤ C)
    (M : Book D.scheme P z hz) (room : (t.state hb).Room e) (cap : ℕ) (K : Meter)

def output : (D.after a Δ C M e cap K).format.obj :=
  (t.written hb hc M room cap, fun i =>
    let q := D.childHeader a ha Δ C t.r i
    (q.1, q.2, t.counters hc K i))

def encodes (hd : 0 < Δ) (ready : t.Ready hb hc M room cap) (valid : K.Valid (t.layout hc)) :
    (D.after a Δ C M e cap K).Encodes (t.output hb hc M room cap K) (t.layout hc) where
  post := ready.posting
  block _ := rfl
  live := D.child_live a t.p
  frozen := D.child_frozen a t.p
  closed := D.child_closed a ha Δ C t.p hd hc
  reciprocal := D.child_reciprocal a ha Δ C t.p hd hc _ (fun i => (t.written hb hc M room cap i).2)
  edge := D.child_edge a ha Δ C t.p hd hc
  core := D.child_core a ha Δ C t.p hd hc
  load v j := (congrArg K.load (t.counters_at hc K v j)).trans (valid (v, j)).1
  park v j := (congrArg K.park (t.counters_at hc K v j)).trans (valid (v, j)).2.1
  past v j := (congrArg K.past (t.counters_at hc K v j)).trans (valid (v, j)).2.2

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Branch
end

/-! # Separating short child labels from the common graph and headers -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing History Window
open scoped Classical

variable {F : Type} [Field F] (D : Template F) (a b Δ C : ℕ)
  {P : Gadget F} {z : ℕ} {hz : 0 < z} (M : Book D.scheme P z hz) (e cap : ℕ) (K : Meter) (W : Format)

local notation "Z" => D.after a Δ C M e cap K
local notation "Out" => Tile.output D.scheme.m a (D.scheme.h - a)

abbrev Envelope := (D.Graph a Δ C).pair (D.ChildHeader a Δ C)
abbrev Label := Format.pair (.addr (Z).scheme.ℓ) (.pair (.addr K.count) W)
abbrev Labels := Out (D.Label a Δ C M e cap K W)
abbrev Issued := (Z).format.pair (Out W)

def envelope (x : (D.Headed a b Δ C).obj) : (D.Envelope a Δ C).obj := (x.1.2.2.1, x.2)

def joinLabels (x : ((D.Envelope a Δ C).pair (D.Labels a Δ C M e cap K W)).obj) :
    (D.Issued a Δ C M e cap K W).obj :=
  ((fun i => (x.1.1 i, fun j => (x.2 i j).1),
    fun i => ((x.1.2 i).1, (x.1.2 i).2, fun j => (x.2 i j).2.1)), fun i j => (x.2 i j).2.2)

local notation "A₀" => D.Headed a b Δ C
local notation "A₁" => D.Envelope a Δ C
local notation "A₂" => D.Raw a b Δ C
local notation "A₃" => D.Labels a Δ C M e cap K W
local notation "A₄" => D.Issued a Δ C M e cap K W

private theorem join_net : Circuit F ((A₁).pair A₃) A₄ (D.joinLabels a Δ C M e cap K W)
    (((A₁).pair A₃).width + 2 * (A₄).width) := by
  let pin : (A₄).pins → ((A₁).pair A₃).pins
    | .inl (.inl (i, .inl q)) => .inl (.inl (i, q))
    | .inl (.inl (i, .inr (j, q))) => .inr (i, j, .inl q)
    | .inl (.inr (i, .inl q)) => .inl (.inr (i, .inl q))
    | .inl (.inr (i, .inr (.inl q))) => .inl (.inr (i, .inr q))
    | .inl (.inr (i, .inr (.inr (j, q)))) => .inr (i, j, .inr (.inl q))
    | .inr (i, j, q) => .inr (i, j, .inr (.inr q))
  refine Circuit.project pin ?_
  rintro x ((⟨i, q | ⟨j, q⟩⟩ | ⟨i, q | (q | ⟨j, q⟩)⟩) | ⟨i, j, q⟩) <;> rfl

def joinCost (N : ℕ) :=
  20 * (A₀).width + (4 * ((A₀).width + 2 * (A₁).width) + (4 * ((A₀).width + 2 * (A₂).width) + N)) +
    4 * (((A₁).pair A₃).width + 2 * (A₄).width)

theorem join_computes {u N : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    {I : Type*} (x : I → (A₀).obj) (y : I → (A₃).obj)
    (net : Computes F u L A₂ A₃ (fun i => (x i).1) y (fun _ => 1) N) :
    Computes F u L A₀ A₄ x (fun i => D.joinLabels a Δ C M e cap K W (D.envelope a b Δ C (x i), y i))
      (fun _ => 1) (D.joinCost a b Δ C M e cap K W N) := by
  have keep : Circuit F A₀ A₁ (D.envelope a b Δ C) ((A₀).width + 2 * (A₁).width) :=
    Circuit.project (Sum.elim (fun q => .inl (.inr (.inr (.inl q)))) Sum.inr) (by rintro x (i|i) <;> rfl)
  have pr : Circuit F A₀ A₂ Prod.fst ((A₀).width + 2 * (A₂).width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  have h := Computes.of_map (L := L) (x := x) (Map.circuit hu keep) (fun _ => rfl)
  have k := Computes.of_map (L := L) (x := x) (Map.circuit hu pr) (fun _ => rfl)
  have all := (h.pair hu (k.comp net)).comp
    (Computes.of_map (Map.circuit hu (D.join_net a Δ C M e cap K W)) (fun _ => rfl))
  simp only [mul_one] at all
  exact all

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! # Fitting the contraction history and propagating the tag estimate -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Branch
open Coloring Packing History
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {P : Gadget F} {a : ℕ} {ha : a ≤ D.scheme.h}
    {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ} {hu : 0 < P.b * z} {hz : 0 < z} {e : ℕ}
    (t : D.Branch P a ha b k cost Δ C z σ hu)
    (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (hc : Δ ≤ C)
    (hd : 0 < Δ) (hs : 0 ≤ σ) (hp : 0 ≤ cost) (bounds : t.G.Bounded Δ C cost)

local notation "H" => t.layout hc
local notation "A" => t.state hb

include hd hs hp bounds in
theorem estimates :
    (H).Bounded ((4 * Δ) ^ 900) ((4 * C) ^ 900) (9 * ((4 * Δ) ^ 300 : ℕ) * ((2 : ℝ) ^ k * cost)) ∧
    ((H).X : ℝ) ≤ (1 - 1 / (8 * (P.b : ℝ))) * t.G.X + (t.L.Z + σ) ∧
    t.G.Preserves H ∧ (H).mass = t.G.mass + 2 * t.G.X ∧ t.G.Tracks H ((Δ + 1) * 2) :=
  (t.G.projected_bounds P (Nat.pos_of_mul_pos_left hu) a k Δ C hd hc ha cost σ hp hs bounds
    t.s.group t.s.matching t.s.saving t.i).2

include hp hd bounds in
theorem room (he : (10 : ℝ) * (4 * Δ) ^ 300 * 2 ^ k * cost ≤ 2 ^ e * z)
    (floor : ∀ j, P.b * z ≤ t.p.post.toPresentation.borderWidth j) : (A).Room e where
  budget := ⟨Nat.pos_of_mul_pos_left hu, hp, hd, (t.G.regroup_bounded a ha bounds).1, he⟩
  contacts := Scheme.Presentation.contacts («H» := t.G.regroup a ha) t.p.post.toPresentation floor
  floor j := (Nat.le_mul_of_pos_left _ P.pos).trans (floor j)

variable (M : Book D.scheme P z hz) (rm : (t.state hb).Room e) {unit c B cap : ℕ}

include hd in
theorem fitted (neutral : ∀ v, t.G.diagram.arity v = 0 → ∀ x, Transcript.sample (t.G.diagram.table v) x = 1)
    (sizes : ∀ j, M.len (M.put (t.p.post.toPresentation.borderWidth j)) = t.p.post.toPresentation.borderWidth j)
    (tag : (A).Charged M.ord unit c) (hv : 0 < unit)
    (mass : (H).mass ≤ t.L.cap) (bound : ∀ v i, (H).load v i ≤ (B : ℝ) * unit)
    (budget : M.overhead e + c * (2 ^ t.L.discount * B) ≤ cap) :
    t.Ready hb hc M rm cap := by
  constructor
  · exact fun _ => rfl
  · exact sizes
  · exact D.child_hop a ha Δ C t.p hd hc
  · exact neutral
  · intro v
    exact (Nat.add_le_add_left (((A).recenter v).inherited_bound hc tag hv B mass bound) _).trans budget

theorem charged_after (ready : t.Ready hb hc M rm cap) (K : Meter)
    (tag : (A).Charged M.ord unit c) (hv : 0 < unit) (hle : unit ≤ z)
    (w : (H).V × Cell a) (active : 0 < (H).tetherLoad w + Packing.degree (H).pair w * z) :
    (D.after a Δ C M e cap K).tagLength (t.output hb hc M rm cap K)
      (ready.posting.host w.1) (ready.posting.block w.2) * unit ≤
      (c + (Post.headerFmt (D.degree a Δ C) e M.d).width + M.overhead e) * (H).footprint w := by
  have floor := (H).active_floor (ready.posting.toPresentation.contacts (State.Ready.floor ready (State.Room.floor rm))) w active
  let v := (t.G.project a ha Δ C hc).place.symm w
  let W := (Post.headerFmt (D.degree a Δ C) e M.d).width + M.overhead e
  have ho := ready.stored v
  have hi := ((A).recenter v).inherited_charge hc tag hv
  have hf : W * unit ≤ W * (H).footprint w := Nat.mul_le_mul_left W (hle.trans floor)
  change ((A).recenter v).inherited M.ord * unit ≤ c * (H).footprint w at hi
  calc
    _ ≤ (W + ((A).recenter v).inherited M.ord) * unit := Nat.mul_le_mul_right _ ho
    _ ≤ W * (H).footprint w + c * (H).footprint w := by rw [Nat.add_mul]; exact Nat.add_le_add hf hi
    _ = _ := by rw [← Nat.add_mul, Nat.add_comm W, Nat.add_assoc]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Branch
end

/-!
# Producing contracted descriptions for a family of branches

One shared local table emits the new atom, counter, and any extra
fields determined by the same window. The host names bypass the table.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing History Window State.Board
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {P : Gadget F} {a : ℕ} {ha : a ≤ D.scheme.h}
    {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ} {hu : 0 < P.b * z} {hz : 0 < z}
    (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b)

def Branch.head (t : D.Branch P a ha b k cost Δ C z σ hu) : (D.Headed a b Δ C).obj :=
  ((t.board hb).raw, D.childHeader a ha Δ C t.r)

theorem Branch.headed_eq (t : D.Branch P a ha b k cost Δ C z σ hu) :
    D.headed a ha b Δ C P (D.prepared a ha b k cost Δ C (t.r, (t.s.selector hb).write t.i)) =
      t.head hb := Prod.ext (t.s.poll_raw_eq hb t.i t.v) rfl

variable (D a b Δ C) (M : Book D.scheme P z hz) (e cap : ℕ) (K : Meter) (W : Format)

local notation "Y" => D.Label a Δ C M e cap K W
local notation "A" => D.WithCount a b
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "n" => (D.scheme.h - a)
local notation "q" => D.degree a Δ C

def issueWidth := (Tile.word d a n q A).width + (Y).width

def issueCost (v N l : ℕ) := D.joinCost a b Δ C M e cap K W
  (Tile.bankCost m d a n q A v N l + Tile.cost m d a n q A Y)

variable {a b Δ C e} (hc : Δ ≤ C) {I : Type*}
    (t : I → D.Branch P a ha b k cost Δ C z σ hu)
    (room : ∀ i, ((t i).state hb).Room e)
    (ready : ∀ i, (t i).Ready hb hc M (room i) cap)
    (extra : I → (Tile.output D.scheme.m a (D.scheme.h - a) W).obj)

include ready in
theorem issue_net (blank : W.obj)
    (agree : ∀ i j x y, (((t i).board hb).recenter x).look = (((t j).board hb).recenter y).look →
      extra i (childAt x) (cellIndex a x.1.2) = extra j (childAt y) (cellIndex a y.1.2))
    (vacant : ∀ i x y, D.childLive a (t i).r x = false → extra i x y = blank) :
    ∃ table : Table F, wd table.1 + wd table.2.1 = D.issueWidth a b Δ C M e cap K W ∧
      ∀ {u v N l : ℕ} {L : Set (Table F)},
      3 ≤ u → table ∈ L → D.issueWidth a b Δ C M e cap K W ≤ u →
      Access F u L (m + d) v N → 2 ^ a * (Walks 8 d A).width ≤ v →
      D.size a ≤ l → 2 ^ (Tile.radius d + (n + 1)) ≤ l → 2 ^ q ≤ l →
      Computes F u L (D.Headed a b Δ C) (D.Issued a Δ C M e cap K W)
        (fun i => (t i).head hb) (fun i => ((t i).output hb hc M (room i) cap K, extra i))
        (fun _ => 1) (D.issueCost a b Δ C M e cap K W v N l) := by
  let X := Post.record q e M.d (.addr cap)
  let post (i : I) (x : B (D.size a)) (y : B a) (v : X.obj) : (Y).obj :=
    (X.serial v, (t i).counters hc K x y, extra i x y)
  let idle : (Y).obj := (X.serial Post.vacant, 0, blank)
  obtain ⟨gate, size, h⟩ := print_net M cap hc (fun i => (t i).state hb) (fun i => (t i).board hb)
    room Y idle post (fun i => (t i).s.canonical_live hb (t i).i (t i).v)
    (fun i j x y he v => Prod.ext rfl (Prod.ext (Branch.counters_eq (ready i) (ready j) he K)
      (agree i j x y he)))
    (fun i x y hv => Prod.ext rfl (Prod.ext ((t i).counters_vacant hc K x y hv) (vacant i x y hv)))
    (fun i => (t i).p.reciprocal)
  refine ⟨gate, size, ?_⟩
  intro u v N l L h3 hg fit acc bound hm hr hq
  have net := h h3 hg fit acc bound hm hr hq
  exact D.join_computes a b Δ C M e cap K W h3 (fun i => (t i).head hb) _ net

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-!
# A fixed number of contractions

When the number of steps and the ratio of the load to a unit are
bounded in advance, the local atom count gives a direct estimate
without any global reserve for the retired ports.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing History
open scoped Classical

namespace State
variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
  {u : State S P a h z Δ D k B'} {e : ℕ}

theorem Room.inherited (rm : u.Room e) (ord : B S.ℓ ≃ B S.ℓ) :
    u.inherited ord ≤ 2 ^ e * S.ℓ := by
  let J := History.Subround.Receipt P u.H u.g u.m u.i u.v
  have hi (i : J) : Kind.carried S P (S.e + 2) ord (u.kind i.val) ≤ S.ℓ := by
    rcases u.kind i.val with ⟨x, j⟩ | t
    · exact Dense.used_le.mpr (ord x).isLt
    · simp
  have hcard : Fintype.card J ≤ 2 ^ e := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective rm.atoms rm.atoms.injective
  calc
    _ ≤ ∑ _ : J, S.ℓ := Finset.sum_le_sum fun i _ => hi i
    _ = Fintype.card J * S.ℓ := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

end State

namespace Template.Branch
variable {F : Type} [Field F] {D : Template F} {P : Gadget F} {a : ℕ} {ha : a ≤ D.scheme.h}
    {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ} {hu : 0 < P.b * z} {hz : 0 < z} {e : ℕ}
    (t : D.Branch P a ha b k cost Δ C z σ hu)
    (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (hc : Δ ≤ C) (hd : 0 < Δ)
    (M : Book D.scheme P z hz) (rm : (t.state hb).Room e)

include hd in
theorem direct
    (neutral : ∀ v, t.G.diagram.arity v = 0 → ∀ x, Transcript.sample (t.G.diagram.table v) x = 1)
    (sizes : ∀ j, M.len (M.put (t.p.post.toPresentation.borderWidth j)) = t.p.post.toPresentation.borderWidth j) :
    t.Ready hb hc M rm (M.overhead e + 2 ^ e * D.scheme.ℓ) := by
  constructor
  · exact fun _ => rfl
  · exact sizes
  · exact D.child_hop a ha Δ C t.p hd hc
  · exact neutral
  · exact fun v => Nat.add_le_add_left ((rm.recenter v).inherited M.ord) _

end Template.Branch
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior.Strips -/

/-!
# Padding exterior stacks to whole rows

Reserve one partial row per occupied holder. Unused slots receive
dummy stacks so the reindexing is a bijection on a fixed tape.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
open Finset
open scoped Classical

variable {S I : Type} [Fintype S] [DecidableEq I]

/-- A genuine stack and its padding copy occupy distinct slots. -/
structure Grouping (holder : S → I) (C Q : Type) [Fintype Q] where
  order : S ⊕ S ≃ C × Q
  same : ∀ s t, (order (.inl s)).1 = (order (.inl t)).1 → holder s = holder t
  rows : ∀ i, ((univ.filter fun s => holder s = i).image fun s => (order (.inl s)).1).card ≤
    1 + Fintype.card {s // holder s = i} / Fintype.card Q

private theorem padded {B : Type} [Fintype B] (e : S ↪ B)
    (hc : Fintype.card B = 2 * Fintype.card S) :
    ∃ f : S ⊕ S ≃ B, ∀ s, f (.inl s) = e s := by
  let u := Equiv.ofInjective e e.injective
  let v := Equiv.Set.sumCompl (Set.range e)
  have hb := Fintype.card_congr v
  rw [Fintype.card_sum, ← Fintype.card_congr u, hc] at hb
  let w : S ≃ ↥(Set.range e)ᶜ := Fintype.equivOfCardEq (by omega)
  exact ⟨(u.sumCongr w).trans v, fun _ => rfl⟩

abbrev Fiber (holder : S → I) (i : I) := {t // holder t = i}

/-- Ceiling of the stack count divided by the capacity `q`, with
zero rows for an unoccupied holder. -/
def needed (holder : S → I) (q : ℕ) (i : I) :=
  if i ∈ univ.image holder then (Fintype.card (Fiber holder i) - 1) / q + 1 else 0

private theorem needed_le (holder : S → I) (q : ℕ) (i : I) :
    needed holder q i ≤ (if i ∈ univ.image holder then 1 else 0) +
      Fintype.card (Fiber holder i) / q := by
  unfold needed
  have ht := Nat.div_le_div_right (c := q) (Nat.sub_le (Fintype.card (Fiber holder i)) 1)
  split_ifs
  · omega
  · exact Nat.zero_le _

/-- Within each holder the rank fixes both the local row and offset. -/
def orderedSlot (holder : S → I) (q : ℕ) (hq : 0 < q) (i : I)
    (rank : Fiber holder i ≃ Fin (Fintype.card (Fiber holder i))) :
    Fiber holder i ↪ Fin (needed holder q i) × Fin q where
  toFun t := (⟨(rank t).val / q, by
    rw [needed, if_pos (mem_image.mpr ⟨t.val, mem_univ _, t.property⟩)]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_pred_of_lt (rank t).isLt))⟩,
    ⟨(rank t).val % q, Nat.mod_lt _ hq⟩)
  inj' := by
    intro t t' h
    apply rank.injective
    apply Fin.ext
    simpa only [Nat.div_add_mod] using congrArg (fun z => q * z.1.val + z.2.val) h

private theorem assigned [Fintype I] (holder : S → I) (C Q : Type) [Fintype C] [Fintype Q]
    (q : ℕ) (hQ : Fintype.card Q = q) (hq : 0 < q)
    (hp : (univ.image holder).card * q ≤ Fintype.card S)
    (hsize : Fintype.card C * q = 2 * Fintype.card S)
    (slot : ∀ i, Fiber holder i ↪ Fin (needed holder q i) × Q) :
    ∃ (e : Grouping holder C Q) (r : (Σ i, Fin (needed holder q i)) ↪ C),
      ∀ i (s : Fiber holder i), e.order (.inl s.val) = (r ⟨i, (slot i s).1⟩, (slot i s).2) := by
  let used := univ.image holder
  let n := needed holder q
  have hsum : (∑ i, Fintype.card (Fiber holder i)) = Fintype.card S := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv holder)
  have total : (∑ i, n i) * q ≤ Fintype.card C * q := calc
    _ ≤ (∑ i, ((if i ∈ used then 1 else 0) + Fintype.card (Fiber holder i) / q)) * q :=
      Nat.mul_le_mul_right _ (sum_le_sum fun i _ => needed_le holder q i)
    _ = used.card * q + ∑ i, Fintype.card (Fiber holder i) / q * q := by
      simp [sum_add_distrib, add_mul, sum_mul]
    _ ≤ used.card * q + Fintype.card S := by
      rw [← hsum]
      exact Nat.add_le_add_left (sum_le_sum fun i _ => Nat.div_mul_le_self _ _) _
    _ ≤ _ := by unfold used; omega
  obtain ⟨rows⟩ : Nonempty ((Σ i, Fin (n i)) ↪ C) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa using Nat.le_of_mul_le_mul_right total hq)
  let e : S ↪ C × Q := (Equiv.sigmaFiberEquiv holder).symm.toEmbedding.trans <|
    ((Function.Embedding.refl I).sigmaMap slot).trans <|
    (Equiv.sigmaProdDistrib _ _).symm.toEmbedding.trans (rows.prodMap (.refl Q))
  obtain ⟨f, hf⟩ := padded e (by simpa [hQ] using hsize)
  have position (i : I) (s : Fiber holder i) :
      f (.inl s.val) = (rows ⟨i, (slot i s).1⟩, (slot i s).2) := by
    rcases s with ⟨s, rfl⟩
    rw [hf]
    rfl
  refine ⟨⟨f, ?_, ?_⟩, rows, position⟩
  · intro s t h
    rw [position _ ⟨s, rfl⟩, position _ ⟨t, rfl⟩] at h
    exact congrArg Sigma.fst (rows.injective h)
  · intro i
    calc
      _ ≤ (univ.image fun j : Fin (n i) => rows ⟨i, j⟩).card := by
        apply card_le_card
        intro c hc
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hc
        rw [position _ ⟨s, (mem_filter.mp hs).2⟩]
        exact mem_image_of_mem _ (mem_univ _)
      _ ≤ n i := by simpa using (card_image_le (s := univ) (f := fun j : Fin (n i) => rows ⟨i, j⟩))
      _ ≤ _ := by
        rw [hQ]
        exact (needed_le holder q i).trans (Nat.add_le_add_right (by split_ifs <;> omega) _)

/-- If one row per occupied holder fits in the padding budget, doubling
the stack count suffices, preserving any prescribed order inside each holder. -/
theorem group_order [Fintype I] (holder : S → I) (C : Type) [Fintype C] (q : ℕ) (hq : 0 < q)
    (hp : (univ.image holder).card * q ≤ Fintype.card S)
    (hsize : Fintype.card C * q = 2 * Fintype.card S)
    (rank : ∀ i, Fiber holder i ≃ Fin (Fintype.card (Fiber holder i))) :
    ∃ (e : Grouping holder C (Fin q)) (r : (Σ i, Fin (needed holder q i)) ↪ C),
      ∀ i (s : Fiber holder i), e.order (.inl s.val) =
        (r ⟨i, (orderedSlot holder q hq i (rank i) s).1⟩, (orderedSlot holder q hq i (rank i) s).2) :=
  assigned holder C (Fin q) q (Fintype.card_fin _) hq hp hsize
    (fun i => orderedSlot holder q hq i (rank i))

theorem group [Fintype I] (holder : S → I) (C Q : Type) [Fintype C] [Fintype Q]
    (hq : 0 < Fintype.card Q) (hp : (univ.image holder).card * Fintype.card Q ≤ Fintype.card S)
    (hsize : Fintype.card C * Fintype.card Q = 2 * Fintype.card S) :
    Nonempty (Grouping holder C Q) := by
  obtain ⟨e, _⟩ := assigned holder C Q _ rfl hq hp hsize fun i =>
    (orderedSlot holder _ hq i (Fintype.equivFin _)).trans <|
      (Function.Embedding.refl _).prodMap (Fintype.equivFin Q).symm.toEmbedding
  exact ⟨e⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
end

/-! # Canonical port ordinals for exterior stacks -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
open Finset
open scoped Classical

variable {J S : Type} [Fintype J] [Fintype S] {H m d : ℕ}
  (loc : J → S → Fin H × Fin m) (χ : Fin H → J → Fin d)

private def position (x : J × S) := (loc x.1 x.2, χ (loc x.1 x.2).1 x.1)

def counts : PackRows.Inventory H m d :=
  fun i t c => Fintype.card {x // position loc χ x = ((i, t), c)}

def lengths (b : ℕ) : PackRows.Inventory H m d := fun i t c => counts loc χ i t c * b

theorem lengths_eq (b : ℕ) (i : Fin H) (t : Fin m) (c : Fin d) :
    lengths loc χ b i t c =
      (univ.filter fun x : J × S => loc x.1 x.2 = (i, t) ∧ χ (loc x.1 x.2).1 x.1 = c).card * b := by
  simp only [lengths, counts, Fintype.card_subtype, position, Prod.mk.injEq]

private def flattenFromPoints (l : PackRows.Inventory H m d) :
    (Σ z : (Fin H × Fin m) × Fin d, Fin (l z.1.1 z.1.2 z.2)) ≃ PackRows.Endpoints l where
  toFun p := ⟨p.1.1.1, p.1.1.2, p.1.2, p.2⟩
  invFun p := ⟨((p.1, p.2.1), p.2.2.1), p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def sortedIndex {A : Type} [Fintype A] (key : A → ℕ) (hk : Function.Injective key) :
    A ≃ Fin (Fintype.card A) :=
  let e : A ≃ Σ _ : A, Fin 1 :=
    ⟨fun x => ⟨x, 0⟩, Sigma.fst, fun _ => rfl, fun x => by
      rcases x with ⟨x, i⟩; rw [Fin.eq_zero i]⟩
  (e.trans (Routing.pack (fun _ => 1) key (fun _ _ _ _ he => hk he))).trans (finCongr (by simp))

private def index : J × S ≃ Fin (Fintype.card J * Fintype.card S) :=
  ((Fintype.equivFin J).prodCongr (Fintype.equivFin S)).trans finProdFinEquiv

private def orderedAt (z : (Fin H × Fin m) × Fin d) :
    Fiber (position loc χ) z ≃ Fin (Fintype.card (Fiber (position loc χ) z)) :=
  sortedIndex (fun t => (index t.val).val)
    (Fin.val_injective.comp (index.injective.comp Subtype.val_injective))

def stack : J × S ≃ PackRows.Endpoints (counts loc χ) :=
  (Equiv.sigmaFiberEquiv (position loc χ)).symm.trans <|
    (Equiv.sigmaCongrRight (orderedAt loc χ)).trans
      (flattenFromPoints (counts loc χ))

/-- The position of a stack on its channel depends only on the
stack indices present at the same occurrence. -/
theorem stack_slot
    (sep : ∀ i j a b, (loc i a).1 = (loc j b).1 → χ (loc i a).1 i = χ (loc j b).1 j → i = j)
    (i : J) (s : S) :
    (stack loc χ (i, s)).2.2.2.val =
      (univ.filter fun t => loc i t = loc i s ∧ Fintype.equivFin S t < Fintype.equivFin S s).card := by
  let pos := position loc χ
  let key : J × S → ℕ := fun t => (index t).val
  change (∑ _t ∈ (univ.filter fun t : Fiber pos (pos (i, s)) => key t.val < key (i, s)), 1) = _
  rw [sum_filter, ← sum_subtype (univ.filter fun z => pos z = pos (i, s))
    (fun _ => mem_filter_univ _) (fun z => if key z < key (i, s) then 1 else 0), sum_filter,
    Fintype.sum_prod_type, sum_eq_single i]
  · rw [card_eq_sum_ones, sum_filter]
    refine sum_congr rfl fun t _ => ?_
    have he : key (i, t) < key (i, s) ↔ Fintype.equivFin S t < Fintype.equivFin S s := by
      change _ + Fintype.card S * (Fintype.equivFin J i).val <
        _ + Fintype.card S * (Fintype.equivFin J i).val ↔ _
      exact Nat.add_lt_add_iff_right
    by_cases h : loc i t = loc i s <;> simp [pos, position, h, he]
  · intro j _ hj
    refine sum_eq_zero fun t _ => if_neg ?_
    intro he
    exact hj (sep j i t s (congrArg (fun z => z.1.1) he) (congrArg Prod.snd he))
  · simp

private def scale (l : PackRows.Inventory H m d) (b : ℕ) :
    PackRows.Endpoints l × Fin b ≃ PackRows.Endpoints (fun i t c => l i t c * b) where
  toFun p := ⟨p.1.1, p.1.2.1, p.1.2.2.1, finProdFinEquiv (p.1.2.2.2, p.2)⟩
  invFun p := (⟨p.1, p.2.1, p.2.2.1, (finProdFinEquiv.symm p.2.2.2).1⟩,
    (finProdFinEquiv.symm p.2.2.2).2)
  left_inv p := by simp
  right_inv p := by
    obtain ⟨i, t, c, j⟩ := p
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

/-- All finest bundles of a stack are consecutive at its port. -/
def point (b : ℕ) : (J × S) × Fin b ≃ PackRows.Endpoints (lengths loc χ b) :=
  ((stack loc χ).prodCongr (.refl _)).trans (scale _ b)

@[simp] theorem point_host {b : ℕ} (i : J) (s : S) (k : Fin b) :
    (point loc χ b ((i, s), k)).1 = (loc i s).1 := rfl

@[simp] theorem point_block {b : ℕ} (i : J) (s : S) (k : Fin b) :
    (point loc χ b ((i, s), k)).2.1 = (loc i s).2 := rfl

@[simp] theorem point_channel {b : ℕ} (i : J) (s : S) (k : Fin b) :
    (point loc χ b ((i, s), k)).2.2.1 = χ (loc i s).1 i := rfl

theorem point_slot {b : ℕ} (x : J × S) (k : Fin b) :
    (point loc χ b (x, k)).2.2.2.val = (stack loc χ x).2.2.2.val * b + k.val := by
  change k.val + b * (stack loc χ x).2.2.2.val = _
  ac_rfl

theorem point_rank {b : ℕ} (x : J × S) (k : Fin b) :
    PackRows.rank _ (point loc χ b (x, k)) = PackRows.rank _ (stack loc χ x) * b + k.val := by
  let z := stack loc χ x
  change PackRows.start (fun i => counts loc χ z.1 i z.2.2.1 * b) z.2.1 +
    (finProdFinEquiv (z.2.2.2, k)).val = PackRows.rank _ z * b + k.val
  simp only [PackRows.rank, PackRows.start, PackRows.port, Routing.offset, ← sum_mul,
    show (finProdFinEquiv (z.2.2.2, k)).val = k.val + b * z.2.2.2.val from rfl, Nat.add_mul]
  ac_rfl

private def listPorts (l : PackRows.Inventory H m d) :
    PackRows.Endpoints l ≃ (Σ z : Fin H × Fin d, PackRows.Blocks (PackRows.port (l z.1) z.2)) where
  toFun p := ⟨(p.1, p.2.2.1), p.2.1, p.2.2.2⟩
  invFun p := ⟨p.1.1, p.2.1, p.1.2, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- If names sharing a holder always use different channels, the
port ordinals enumerate exactly the stacks of one name at that holder. -/
theorem port_ordinals
    (sep : ∀ i j a b, (loc i a).1 = (loc j b).1 → χ (loc i a).1 i = χ (loc j b).1 j → i = j) (i : J) (v : Fin H) :
    let A := Fiber (fun s => (loc i s).1) v
    ∃ rank : A ≃ Fin (Fintype.card A), ∀ s : A,
      (rank s).val = PackRows.rank _ (stack loc χ (i, s.val)) := by
  intro A
  by_cases hn : Nonempty A
  swap
  · exact ⟨Fintype.equivFin _, fun s => (hn ⟨s⟩).elim⟩
  let n (z : Fin H × Fin d) := ∑ t, counts loc χ z.1 t z.2
  let e : J × S ≃ Σ z, Fin (n z) := ((stack loc χ).trans (listPorts _)).trans
    (Equiv.sigmaCongrRight fun _ => PackRows.order _)
  have key (s : A) : (e (i, s.val)).1 = (v, χ v i) :=
    Prod.ext s.property (congrArg (fun a => χ a i) s.property)
  let pos (s : A) : Fin (n (v, χ v i)) := (e (i, s.val)).2.cast (congrArg n (key s))
  have hi : Function.Injective pos := by
    intro s t h
    have he := (key s).trans (key t).symm
    have eq : e (i, s.val) = e (i, t.val) :=
      Sigma.ext he ((Fin.heq_ext_iff (congrArg n he)).mpr (congrArg Fin.val h))
    exact Subtype.ext (congrArg Prod.snd (e.injective eq))
  have hr : Function.Surjective pos := by
    intro k
    obtain ⟨⟨j, t⟩, he⟩ := e.surjective ⟨(v, χ v i), k⟩
    have hv : (loc j t).1 = v := congrArg (fun a => a.1.1) he
    have hc : χ (loc j t).1 j = χ v i := congrArg (fun a => a.1.2) he
    have := sep j i t hn.some.val (hv.trans hn.some.property.symm)
      (hc.trans (congrArg (fun a => χ a i) hn.some.property.symm))
    subst j
    exact ⟨⟨t, hv⟩, Fin.ext (congrArg (fun z => z.2.val) he)⟩
  let f := Equiv.ofBijective pos ⟨hi, hr⟩
  have hc : n (v, χ v i) = Fintype.card A := by simpa using Fintype.card_congr f.symm
  exact ⟨f.trans (finCongr hc), fun _ => rfl⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
end

/-! # Aligning exterior stacks with the port rows of a contraction -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
open Finset PackRows
open scoped Classical

variable {J S C : Type} [Fintype J] [Fintype S] [Fintype C] {H m d b q u v K : ℕ}

private theorem split (n q b : ℕ) (hq : 0 < q) (k : Fin b) :
    (n * b + k.val) / (q * b) = n / q ∧ (n * b + k.val) % (q * b) = n % q * b + k.val := by
  have hb : 0 < b := by have := k.isLt; omega
  have lo : n % q * b + k.val < q * b := calc
    _ < n % q * b + b := Nat.add_lt_add_left k.isLt _
    _ = (n % q + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mod_lt n hq)
  have he : n * b + k.val = (q * b) * (n / q) + (n % q * b + k.val) := by
    rw [← Nat.add_assoc, Nat.mul_right_comm q b, ← Nat.add_mul, Nat.div_add_mod]
  rw [he, Nat.mul_add_div (Nat.mul_pos hq hb), Nat.div_eq_of_lt lo, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt lo]
  exact ⟨rfl, rfl⟩

private theorem aligned (holder : S → Fin H) (ordinal : S → ℕ)
    (rank : ∀ i, Fiber holder i ≃ Fin (Fintype.card (Fiber holder i)))
    (hr : ∀ i s, (rank i s).val = ordinal s.val)
    (hq : 0 < q) (hp : (univ.image holder).card * q ≤ Fintype.card S)
    (hsize : Fintype.card C * q = 2 * Fintype.card S) :
    ∃ e : S ⊕ S ≃ C × Fin q,
      (∀ s, (e (.inl s)).2.val = ordinal s % q) ∧
      (∀ s t, (e (.inl s)).1 = (e (.inl t)).1 ↔
        holder s = holder t ∧ ordinal s / q = ordinal t / q) := by
  obtain ⟨e, r, he⟩ := group_order holder C q hq hp hsize rank
  have pos (s : S) := he (holder s) ⟨s, rfl⟩
  refine ⟨e.order, fun s => ?_, fun s t => ?_⟩
  · rw [pos s]
    change (rank _ _).val % q = _
    rw [hr]
  · constructor
    · intro h
      refine ⟨e.same _ _ h, ?_⟩
      rw [pos s, pos t] at h
      have h' := congrArg (fun z => z.2.val) (r.injective h)
      change (rank _ _).val / q = (rank _ _).val / q at h'
      simpa only [hr] using h'
    · rintro ⟨hh, ho⟩
      rw [he (holder t) ⟨s, hh⟩, pos t]
      apply congrArg (fun j => r ⟨holder t, j⟩)
      apply Fin.ext
      change (rank _ _).val / q = (rank _ _).val / q
      simpa only [hr] using ho

variable (loc : J → S → Fin H × Fin m) (χ : Fin H → J → Fin d) {d' : ℕ}

/-- For the prescribed port order, all active exterior rows pair
one-to-one with their inside rows. The within-row offset is unchanged. -/
theorem pack_ports (sep : ∀ i j a b, (loc i a).1 = (loc j b).1 → χ (loc i a).1 i = χ (loc j b).1 j → i = j)
    (hq : 0 < q) (cap : ∀ i, (univ.image fun s => (loc i s).1).card * q ≤ Fintype.card S)
    (hsize : Fintype.card C * q = 2 * Fintype.card S) (width : q * b = 2 * u)
    (l : Inventory H m d') (L : PackRows.Layout (append l (lengths loc χ b)) u v K) :
    let slot := fun i s k => L.portSlots (extendR l _ (point loc χ b ((i, s), k)))
    ∃ e : J → S ⊕ S ≃ C × Fin q,
      (∀ i s k, (slot i s k).2.val = (e i (.inl s)).2.val * b + k.val) ∧
      (∀ i j s t k a, (slot i s k).1 = (slot j t a).1 ↔
        i = j ∧ (e i (.inl s)).1 = (e j (.inl t)).1) := by
  intro slot
  let ord i s := rank _ (stack loc χ (i, s))
  choose f hf using port_ordinals loc χ sep
  choose e epos erow using fun i => aligned (fun s => (loc i s).1) (ord i)
    (f i) (hf i) hq (cap i) hsize
  refine ⟨e, ?_, ?_⟩
  · intro i s k
    rw [epos]
    unfold slot
    rw [L.ordinal, rank_extendR, point_rank, ← width]
    exact (split (ord i s) q b hq k).2
  · intro i j s t k a
    unfold slot
    rw [L.row_eq, and_assoc, rank_extendR, rank_extendR, point_rank, point_rank, ← width,
      (split _ q b hq k).1, (split _ q b hq a).1]
    change ((loc i s).1 = (loc j t).1 ∧ Fin.natAdd d' (χ (loc i s).1 i) = Fin.natAdd d' (χ (loc j t).1 j) ∧
      ord i s / q = ord j t / q) ↔ _
    constructor
    · rintro ⟨hm, hh, ho⟩
      have := sep i j s t hm ((Fin.natAddEmb d').injective hh)
      subst j
      exact ⟨rfl, (erow i s t).mpr ⟨hm, ho⟩⟩
    · rintro ⟨rfl, hh⟩
      obtain ⟨hm, ho⟩ := (erow i s t).mp hh
      exact ⟨hm, by rw [hm], ho⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
end

section
/-!
# Arity of the short exterior sorts

Stack addresses grow at most quadratically in the beat count. The
payload covers the address, and the logarithm of the entire table
arity fits both caps for a short sorting vertex.
-/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
open Filter

theorem limits (v B : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ h p w : ℕ, h ≤ v * j ^ 2 → 2 ^ j ≤ p → p ≤ w → w ≤ 2 ^ (2 * B * j) →
      h + 4 ≤ p ∧ 2 * 2 ^ (h + 2) * (h + 1 + p + 2) ≤ min (2 ^ ((Nat.clog 2 w) ^ 3)) (2 ^ (w / 2)) := by
  let k := v + 4 + 2 * B
  filter_upwards [eventually_ge_atTop (2 * k), replication (by norm_num : (0 : ℝ) < 1) (2 * k)]
    with j hj hr h p w hh hp hw he
  have hj' : 1 ≤ j := by unfold k at hj; omega
  have hq : h + 4 + 2 * B * j ≤ k * j ^ 2 := by
    unfold k
    nlinarith only [hh, Nat.mul_le_mul_left (2 * B) (show j ≤ j ^ 2 by nlinarith),
      show 1 ≤ j ^ 2 by nlinarith]
  have hf : 2 * (k * j ^ 2) ≤ 2 ^ j := by
    have hm := hr (2 ^ j) le_rfl
    rw [Real.rpow_one] at hm
    have hn : (2 : ℕ) ^ (2 * k * j ^ 2) ≤ 2 ^ (2 ^ j) := by exact_mod_cast hm
    simpa [mul_assoc] using (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hn
  have hl : h + 4 ≤ p := by omega
  have hn : j ≤ Nat.clog 2 w :=
    (Nat.clog_pow 2 j (by decide)).symm.le.trans (Nat.clog_mono_right 2 (hp.trans hw))
  have htop : k * j ^ 2 ≤ (Nat.clog 2 w) ^ 3 := calc
    _ ≤ j * j ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = j ^ 3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hn _
  refine ⟨hl, le_trans ?_ (le_min (Nat.pow_le_pow_right (by decide) (hq.trans htop))
    (Nat.pow_le_pow_right (by decide) (show h + 4 + 2 * B * j ≤ w / 2 by omega)))⟩
  calc
    _ ≤ 2 * 2 ^ (h + 2) * (2 * 2 ^ (2 * B * j)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by simp only [pow_add]; ring

/-- Apply both caps to the height and bundle width chosen by the batch recipe. -/
theorem recipe_limits {F : Type} [Field F] (P : Recipe F) (R Q B : ℕ) (hB : 6 + Q ≤ B) :
    ∀ᶠ j : ℕ in atTop, ∀ z w : ℕ, 2 ^ (B * j) ≤ w → w ≤ 2 ^ (2 * B * j) →
      16 * (2 ^ (Q * j) * P.b ^ j) * z ≤ w → w ≤ 32 * (2 ^ (Q * j) * P.b ^ j) * z →
      let h := P.blocks R j
      let p := P.b ^ j * z
      h + 4 ≤ p ∧ 2 * 2 ^ (h + 2) * (h + 1 + p + 2) ≤ min (2 ^ ((Nat.clog 2 w) ^ 3)) (2 ^ (w / 2)) := by
  filter_upwards [eventually_ge_atTop 1, limits (R + P.n * (P.H + 5)) B]
    with j hj ht z w hl hu hlo hup
  apply ht _ _ w _ _ _ hu
  · unfold Recipe.blocks Recipe.group
    nlinarith only [Nat.mul_le_mul_left R (show j ≤ j ^ 2 by nlinarith)]
  · have hd : 32 * 2 ^ (Q * j) * 2 ^ j ≤ 32 * 2 ^ (Q * j) * (P.b ^ j * z) := calc
      _ = 2 ^ (5 + Q * j + j) := by simp [pow_add]
      _ ≤ 2 ^ (B * j) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      _ ≤ w := hl
      _ ≤ _ := by simpa [mul_assoc] using hup
    exact Nat.le_of_mul_le_mul_left hd (by positivity)
  · exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 16 * 2 ^ (Q * j))).trans
      (by simpa [mul_assoc] using hlo)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
end

/-! # Exterior row capacity and channels on the reduced host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Finset Packing PackRows
open scoped Classical

namespace Exterior

theorem arity {J S : Type} [Fintype J] [Fintype S] {H m d : ℕ}
    (loc : J → S → Fin H × Fin m) (χ : Fin H → J → Fin d) (b : ℕ) (i : Fin H) (t : Fin m) :
    PackRows.arity (lengths loc χ b i) t =
      (univ.filter fun x : J × S => loc x.1 x.2 = (i, t)).card * b := by
  simp only [PackRows.arity, lengths_eq, ← sum_mul]
  congr 1
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : loc x.1 x.2 = (i, t) <;> simp [h]

end Exterior
namespace Stack.Holders

variable {F : Type} {x y : Wire} {h u a z K H m : ℕ} {G : Diagram F x y}
  {Q : HostNet F (fringe (copies x (2 ^ h * u)) (copies y (2 ^ h * u))) a z}
  (p : Holders G Q K) (f : Q.V ↪ Fin H) (g : Cell a ↪ Fin m)

def loc (i : Outer x y) (t : Cell h) := (f (p.core i t), g (p.block t))

/-- Assign local channels to exactly the exterior names reaching a site. -/
theorem channels (d : ℕ) (hd : 0 < d)
    (names : ∀ v, (univ.filter fun i : Outer x y => ∃ t, p.core i t = v).card ≤ d) :
    ∃ χ : Fin H → Outer x y → Fin d, ∀ i j s t,
      (p.loc f g i s).1 = (p.loc f g j t).1 →
      χ (p.loc f g i s).1 i = χ (p.loc f g j t).1 j → i = j := by
  let A (v : Fin H) := univ.filter fun i => ∃ t, (p.loc f g i t).1 = v
  have lim (v : Fin H) : (A v).card ≤ d := by
    by_cases hv : ∃ z, f z = v
    · obtain ⟨z, rfl⟩ := hv
      simpa [A, loc, f.injective.eq_iff] using names z
    · have no i t : (p.loc f g i t).1 ≠ v := fun he => hv ⟨_, he⟩
      simp [A, no]
  let code (v : Fin H) : ↥(A v) ↪ Fin d :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using lim v))
  let χ (v : Fin H) (i : Outer x y) := if hi : i ∈ A v then code v ⟨i, hi⟩ else ⟨0, hd⟩
  refine ⟨χ, fun i j s t eq he => ?_⟩
  have hi : i ∈ A (p.loc f g j t).1 := mem_filter.mpr ⟨mem_univ _, s, eq⟩
  have hj : j ∈ A (p.loc f g j t).1 := mem_filter.mpr ⟨mem_univ _, t, rfl⟩
  rw [eq] at he
  simp only [χ, dif_pos hi, dif_pos hj] at he
  exact congrArg Subtype.val ((code _).injective he)

/-- Relative to one original name, the tail blocks pay for the final
partial row at every holder. -/
theorem capacity (k q : ℕ) (ha : a ≤ h) (hK : k * q ≤ 2 ^ a)
    (reach : ∀ i, (univ.image (p.core i)).card ≤ k * 2 ^ (h - a)) (i : Outer x y) :
    (univ.image fun t => (p.loc f g i t).1).card * q ≤ Fintype.card (Cell h) := by
  have hc : (univ.image fun t => (p.loc f g i t).1).card ≤ (univ.image (p.core i)).card := by
    change (univ.image (f ∘ p.core i)).card ≤ _
    rw [← image_image]
    exact card_image_le
  calc
    _ ≤ (k * 2 ^ (h - a)) * q := Nat.mul_le_mul_right _ (hc.trans (reach i))
    _ = k * q * 2 ^ (h - a) := by ring
    _ ≤ 2 ^ a * 2 ^ (h - a) := Nat.mul_le_mul_right _ hK
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le ha, card_cell]

/-- The external port inventory counts all exposed bits, in units of
final bundle width. -/
theorem load_eq {d b : ℕ} (χ : Fin H → Outer x y → Fin d) (hu : u = b * z) (v : Q.V) (t : Cell a) :
    (PackRows.arity (Exterior.lengths (p.loc f g) χ b (f v)) (g t) : ℝ) * z =
      (Q.tetherLoad (v, t) : ℝ) := by
  rw [HostNet.tetherLoad, port_load]
  rw [Exterior.arity, Nat.cast_mul, mul_assoc, ← Nat.cast_mul, ← hu, push,
    ← (bit h u x y).sum_comp]
  rw [Fintype.sum_prod_type, sum_comm]
  simp_rw [Fintype.sum_prod_type, Function.comp_apply, p.tip, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← sum_boole, sum_mul, Fintype.sum_prod_type]
  simp only [loc, Prod.mk.injEq, f.injective.eq_iff, g.injective.eq_iff, mul_comm]

end Stack.Holders
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-! # Naming the finest exterior bundles by their source stack -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly Packing

variable {F : Type} [Field F] {x y : Wire} {h z c a K : ℕ}

namespace Stack

abbrev strips (h c z : ℕ) (x y : Wire) :
    ((Outer x y × Cell h) × Fin c) × Fin z ≃
    Outer (copies x (2 ^ h * (c * z))) (copies y (2 ^ h * (c * z))) :=
  (Equiv.prodAssoc _ _ _).trans <| ((Equiv.refl _).prodCongr finProdFinEquiv).trans <|
    (Equiv.prodAssoc _ _ _).trans <| (Equiv.prodComm _ _).trans (bit h (c * z) x y)

end Stack

namespace Exterior

variable {S : Scheme F} {r : S.format.obj} {D : Diagram F x y}

theorem boundary_owner (p : S.Presentation r D) (i : Stack.Outer x y) :
    (p.boundary i).val.1.1 = p.vertex (portEnd D i) := by
  have H (j : D.End) : (p.toSeating.ends j).1.1 = p.vertex (D.station j) := by
    obtain ⟨⟨k, t⟩, rfl⟩ := D.portEquiv.surjective j
    rw [p.toSeating.ends_at, D.station_port]
    rfl
  cases i with
  | inl i => exact H (.inl (.inl i))
  | inr i => exact H (.inr (.inl i))

variable {Q : HostNet F (Stack.fringe (copies x (2 ^ h * (c * z))) (copies y (2 ^ h * (c * z)))) a z}
  (p : S.Posting r Q) (L : Stack.Holders D Q K)

abbrev ports := (Stack.strips h c z x y).trans p.toPresentation.boundary

theorem ports_at (i : Stack.Outer x y) (b : Cell h) (j : Fin c) (t : Fin z) :
    (ports p (((i, b), j), t)).val.1.1 = (p.host (L.core i b), p.block (L.block b), 0) := by
  change (p.toPresentation.boundary (Stack.bit _ _ _ _ ((b, finProdFinEquiv (j, t)), i))).val.1.1 = _
  rw [boundary_owner, p.vertex_eq, L.tip]

theorem addresses {d : ℕ} (χ : Fin (2 ^ S.m) → Stack.Outer x y → Fin d)
    (hz : 0 < z) (he : Strips (ports p)) :
    let loc := L.loc p.host p.block
    ∃ e : outer S r z ≃ PackRows.Endpoints (lengths loc χ c),
      (∀ j, (e j).1 = j.val.1 ∧ (e j).2.1 = j.val.2.1) ∧
      ∀ i t, ports p (i, t) =
        toOuter (p.all_uniform (he.uniform hz)) (e.symm (point loc χ c i)) t := by
  intro loc
  obtain ⟨f, hf⟩ := Strips.segments (p.all_uniform (he.uniform hz)) he hz
  let e := f.symm.trans (point loc χ c)
  refine ⟨e, ?_, ?_⟩
  · intro j
    obtain ⟨⟨⟨i, b⟩, u⟩, rfl⟩ := f.surjective j
    rw [show e (f ((i, b), u)) = point loc χ c ((i, b), u) from
      congrArg (point loc χ c) (f.symm_apply_apply _)]
    have hv := ports_at p L i b u ⟨0, hz⟩
    rw [hf] at hv
    exact ⟨(congrArg Prod.fst hv).symm, (congrArg (fun a => a.2.1) hv).symm⟩
  · intro i t
    simp only [e, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    exact hf i t

end Exterior
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-! # Exterior descriptors for a canonical port layout -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
open Finset
open scoped Classical

/-- The name belongs to the row. Only the stack address is needed for
each active payload inside that row. -/
structure Descriptor (J S I Q : Type) [Fintype I] (n : ℕ) where
  place : J × S ↪ I × Q
  owner : I → Option J
  addr : I → Q → Option S
  owner_eq : ∀ i j, owner i = some j ↔ ∃ s, (place (j, s)).1 = i
  addr_eq : ∀ i q j s, owner i = some j ∧ addr i q = some s ↔ place (j, s) = (i, q)
  bound : ∀ j, count owner j ≤ n

variable {J S I Q : Type} [Fintype I] {n : ℕ}

namespace Descriptor
variable (D : Descriptor J S I Q n)

theorem cover (j : J) (s : S) : ∃! a : I × Q, D.owner a.1 = some j ∧ D.addr a.1 a.2 = some s :=
  ⟨D.place (j, s), (D.addr_eq _ _ _ _).mpr rfl, fun _ h => ((D.addr_eq _ _ _ _).mp h).symm⟩

variable {X N K P : Type} (B : Input X I J S Q N K P) (x : X → Bool)

theorem valid (name : ∀ i, (B.header i).read x = (D.owner i).map B.names)
    (addr : ∀ i j, D.owner i = some j → ∀ q, decode (fun k => B.payload x i (q, .inl k)) =
      (D.addr i q).map B.keys) : B.Valid n x D.owner D.addr := by
  refine ⟨name, ?_, D.cover, D.bound⟩
  intro i j hi q
  have := addr i j hi q
  have h := congrArg (Option.map (fun f : K → Bool => Sum.elim f (fun p => B.payload x i (q, .inr p)))) this
  unfold stackRead
  unfold decode at h
  cases hb : B.payload x i (q, .inl none) <;> simp only [hb, Bool.false_eq_true, ite_false, ite_true,
    Option.map_none, Option.map_some, Option.map_map] at h ⊢ <;> exact h

theorem supplied : B.Supplied x D.owner D.addr ↔ ∀ j s t,
    B.payload x (D.place (j, s)).1 ((D.place (j, s)).2, .inr t) = x (B.source j s t) := by
  constructor
  · intro h j s t
    obtain ⟨hv, hs⟩ := (D.addr_eq _ _ j s).mpr (Prod.mk.eta (p := D.place (j, s))).symm
    exact congrFun (h _ _ _ _ hv hs) t
  · intro h i j k s hv hs
    have he := (D.addr_eq i k j s).mp ⟨hv, hs⟩
    funext t
    simpa only [he, Function.comp_apply] using h j s t

end Descriptor

private theorem descriptor [Fintype S] (loc : J × S ↪ I × Q)
    (same : ∀ a b, (loc a).1 = (loc b).1 → a.1 = b.1)
    (cap : ∀ j, (univ.image fun s => (loc (j, s)).1).card ≤ n) :
    ∃ D : Descriptor J S I Q n, D.place = loc := by
  let owner i := if h : ∃ x, (loc x).1 = i then some h.choose.1 else none
  let addr i q := if h : ∃ x, loc x = (i, q) then some h.choose.2 else none
  have ho i j : owner i = some j ↔ ∃ s, (loc (j, s)).1 = i := by
    unfold owner
    split
    · rename_i h
      refine ⟨fun he => ?_, fun ⟨s, hs⟩ => congrArg some (same _ _ (h.choose_spec.trans hs.symm))⟩
      rw [← Option.some.inj he]
      exact ⟨h.choose.2, h.choose_spec⟩
    · rename_i h
      exact iff_of_false (by simp) (fun ⟨s, hs⟩ => h ⟨(j, s), hs⟩)
  refine ⟨⟨loc, owner, addr, ho, ?_, ?_⟩, rfl⟩
  · intro i q j s
    constructor
    · rintro ⟨ho', ha⟩
      unfold addr at ha
      split at ha
      · rename_i h
        obtain ⟨t, ht⟩ := (ho i j).mp ho'
        have hj := same h.choose (j, t) ((congrArg Prod.fst h.choose_spec).trans ht.symm)
        have eq : h.choose = (j, s) := Prod.ext hj (Option.some.inj ha)
        exact eq ▸ h.choose_spec
      · cases ha
    · intro he
      have h : ∃ x, loc x = (i, q) := ⟨_, he⟩
      exact ⟨(ho i j).mpr ⟨s, congrArg Prod.fst he⟩,
        by simp only [addr, dif_pos h, loc.injective (h.choose_spec.trans he.symm)]⟩
  · intro j
    rw [count, sum_boole, Nat.cast_id]
    refine le_trans (card_le_card ?_) (cap j)
    intro i hi
    obtain ⟨s, hs⟩ := (ho i j).mp (mem_filter.mp hi).2
    exact mem_image.mpr ⟨s, mem_univ _, hs⟩

variable [Fintype J] [Fintype S] {H m d b q u v K d' : ℕ}
  (loc : J → S → Fin H × Fin m) (χ : Fin H → J → Fin d)

/-- Construct a descriptor for the rows that actually carry exterior
stacks. The output agreement is stated at every finest bundle. -/
theorem make_descriptor (sep : ∀ i j a b, (loc i a).1 = (loc j b).1 →
      χ (loc i a).1 i = χ (loc j b).1 j → i = j)
    (hb : 0 < b) (hq : 0 < q)
    (cap : ∀ i, (univ.image fun s => (loc i s).1).card * q ≤ Fintype.card S)
    (size : n * q = 2 * Fintype.card S) (width : q * b = 2 * u)
    (l : PackRows.Inventory H m d') (L : PackRows.Layout (PackRows.append l (lengths loc χ b)) u v K) :
    let slot := fun i s k => L.portSlots (PackRows.extendR l _ (point loc χ b ((i, s), k)))
    ∃ D : Descriptor J S (PackRows.Address v K) (Fin q) n,
      ∀ i s k, (slot i s k).1 = (D.place (i, s)).1 ∧
        (slot i s k).2.val = (D.place (i, s)).2.val * b + k.val := by
  intro slot
  obtain ⟨e, he, hr⟩ := pack_ports (C := Fin n) loc χ sep hq cap (by simpa using size) width l L
  let k : Fin b := ⟨0, hb⟩
  let f (z : J × S) := ((slot z.1 z.2 k).1, (e z.1 (.inl z.2)).2)
  have same (x y : J × S) (h : (f x).1 = (f y).1) : x.1 = y.1 := ((hr _ _ _ _ _ _).mp h).1
  have inj : Function.Injective f := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    obtain ⟨h, h'⟩ := Prod.mk.inj h
    obtain ⟨rfl, r⟩ := (hr i j s t k k).mp h
    exact Prod.ext rfl (Sum.inl.inj ((e i).injective (Prod.ext r h')))
  let pos := Function.Embedding.mk f inj
  have capacity (i : J) : (univ.image fun s => (pos (i, s)).1).card ≤ n := by
    let A := univ.image fun s => (pos (i, s)).1
    have rep (a : A) : ∃ s, (slot i s k).1 = a.val := by
      obtain ⟨s, _, hs⟩ := mem_image.mp a.property
      exact ⟨s, hs⟩
    choose witness hw using rep
    let g (a : A) := (e i (.inl (witness a))).1
    have hg : Function.Injective g := by
      intro a b hab
      exact Subtype.ext ((hw a).symm.trans (((hr _ _ _ _ k k).mpr ⟨rfl, hab⟩).trans (hw b)))
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective g hg
  obtain ⟨D, hD⟩ := descriptor pos same (by convert! capacity using 1; congr! 3)
  refine ⟨D, fun i s z => ?_⟩
  rw [hD]
  exact ⟨(hr i i s s z k).mpr ⟨rfl, rfl⟩, he i s z⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
end


