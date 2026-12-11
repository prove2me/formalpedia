-- Prove2me | Definitions.hex_89.hex_a3.Def_SQChunk061b
-- name    : SQChunk061b
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T03:06:36.955898+00:00
-- url     : https://prove2.me/theorems/89a363c7-9924-5190-a86d-51be1f56ed3d
-- title:
--   SQChunk061b
-- statement:
--   SQChunk061b is the next chunk in the square_exponent development, following the published chunk SQChunk060b. It contains the same statements and proofs as the staged 061b development importing only the published 060b predecessor.

import Definitions.hex_1f.hex_b4.Def_SQChunk060b

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Assembly.PayloadProgram -/

/-! # Logical fragments at a slot and their packed coordinates -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Bank

open Coloring
open scoped Classical

variable {A D : Format} (P : Bank A D) {k d p w n : ℕ}

abbrev records (w p n : ℕ) := Fmt.pi (fun _ : P.Slot => Fragments.Input w p n)

def distribute (x : (P.records w p n).obj) : (P.intervals k d (fun _ => n)).obj :=
  fun i => Fragments.runs i.1.1.val (P.localWidth k d i) (x i.2.val)

namespace Links
variable {P} (L : P.Links k d) (hd : d ≤ 2 ^ p) (x : (P.records w p n).obj)

def portName (e : L.E × Bool) : B p := (L.place e).2.castLE hd

/-- All lengths and offsets are local to a host. The disjointness
and coverage conditions concern logical packet offsets. -/
structure Pieces : Prop where
  lengths : ∀ s, L.FitsLengths s hd (x s).1
  inside : ∀ s i, let a := (x s).2 i
    a.2.1.val + a.2.2.1.val ≤ ((x s).1 a.1).val
  apart : ∀ s i j t, ((x s).2 i).1 = ((x s).2 j).1 →
    Intervals.covers ((x s).2 i).2 t → Intervals.covers ((x s).2 j).2 t → j = i
  live : ∀ (e : L.E × Bool) (t : Fin (L.length e.1)), let s := (L.place e).1
    ∃ i, ((x s).2 i).1 = L.portName hd e ∧ Intervals.covers ((x s).2 i).2 t.val ∧
      ((x s).2 i).2.2.2.val + (t.val - ((x s).2 i).2.1.val) = (L.pointer e.1 e.2 t).val

def base (i : P.Level k d) (e : L.At i × Bool) := 2 ^ i.1.val * (L.location i e).2.val

abbrev pair {i : P.Level k d} (e : L.At i × Bool) : L.E × Bool := (e.1.val, e.2)

def assigned (i : P.Endpoint k d) (a : B n) (e : L.At i.1 × Bool) : Prop :=
  L.site i.1 e = i.2 ∧ ((x i.2.val).2 a).1 = L.portName hd (L.pair e)

variable {L hd x} (h : L.Pieces hd x)

theorem end_lt (L : P.Links k d) (i : P.Level k d) (e : L.At i × Bool) :
    L.base i e + L.length e.1.val < 2 ^ (P.depth (L.site i e).val + 1) := by
  have hb := L.lane_end i e
  have he : L.depth e.1.val = i.1.val := congrArg (fun i : P.Level k d => i.1.val) e.1.2.1
  have hf := L.fits e.1.val
  rw [he] at hf
  simp only [mul_add, mul_one] at hb
  exact lt_of_le_of_lt (Nat.add_le_add_left hf _) hb

include h in
theorem Pieces.bound {i : P.Endpoint k d} {a : B n} {e : L.At i.1 × Bool}
    (he : L.assigned hd x i a e) :
    ((x i.2.val).2 a).2.1.val + ((x i.2.val).2 a).2.2.1.val ≤ L.length e.1.val := by
  have hu : (L.place (L.pair e)).1 = i.2.val := congrArg Subtype.val he.1
  have hv := (h.lengths _).1 _ hu
  have hb := h.inside i.2.val a
  change _ ≤ ((x i.2.val).1 ((x i.2.val).2 a).1).val at hb
  rw [he.2] at hb
  exact hb.trans_eq hv

include h in
theorem Pieces.shifted {i : P.Endpoint k d} {a : B n} {e : L.At i.1 × Bool}
    (he : L.assigned hd x i a e) :
    let v := P.distribute x i a
    let u := ((x i.2.val).2 a).2
    v.1.val = u.1.val + L.base i.1 e ∧ v.2.1.val = u.2.1.val ∧
      v.2.2.val = u.2.2.val % 2 ^ P.localWidth k d i := by
  have hr := L.lanes_correct i.1 e (he.1.symm ▸ h.lengths i.2.val)
  rw [he.1] at hr
  have hend := L.end_lt i.1 e
  rw [he.1] at hend
  have hb := h.bound he
  change _ < 2 ^ P.localWidth k d i at hend
  have h₁ : ((x i.2.val).2 a).2.1.val + L.base i.1 e < 2 ^ P.localWidth k d i := by omega
  have h₂ : ((x i.2.val).2 a).2.2.1.val < 2 ^ P.localWidth k d i := by omega
  have hv := Fragments.adjust_val i.1.1.val (P.localWidth k d i) (Fragments.items (x i.2.val) a)
  have eq : (Fragments.items (x i.2.val) a).1 = PackRank.lanes (x i.2.val).1 (L.portName hd (L.pair e)) :=
    congrArg (PackRank.lanes (x i.2.val).1) he.2
  rw [eq] at hv
  simp only [portName, pair, hr.1, hr.2, ite_true] at hv
  exact ⟨hv.1.trans (Nat.mod_eq_of_lt h₁), hv.2.1.trans (Nat.mod_eq_of_lt h₂), hv.2.2⟩

include h in
theorem Pieces.active (i : P.Endpoint k d) (a : B n) (hu : 0 < (P.distribute x i a).2.1.val) :
    ∃ e, L.assigned hd x i a e := by
  let u := (x i.2.val).2 a
  have hv := (Fragments.adjust_val i.1.1.val (P.localWidth k d i) (Fragments.items (x i.2.val) a)).2.1
  change (P.distribute x i a).2.1.val =
    if Nat.clog 2 ((x i.2.val).1 u.1).val = i.1.1.val then u.2.2.1.val % _ else 0 at hv
  split at hv
  swap
  · omega
  rename_i hl
  have hp : 0 < ((x i.2.val).1 u.1).val := by
    have he : u.2.1.val + u.2.2.1.val ≤ ((x i.2.val).1 u.1).val := h.inside _ _
    have hm := Nat.mod_le u.2.2.1.val (2 ^ P.localWidth k d i)
    omega
  obtain ⟨⟨e, b⟩, hs, ha⟩ := (h.lengths _).2 u.1 hp
  have hi := (h.lengths _).1 (e, b) hs
  rw [ha] at hi
  have he : L.level e = i.1 := by
    apply Subtype.ext
    apply Fin.ext
    change Nat.clog 2 (L.length e) = _
    rwa [hi] at hl
  exact ⟨(⟨e, he, hi ▸ hp⟩, b), Subtype.ext hs, ha.symm⟩

end Links
end OAI.LinearAlgebra.MatrixExponent.Assembly.Bank
end

/-! # The local gather checks from logical packet fragments -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Bank.Links

open Coloring
open scoped Classical

variable {A D : Format} {P : Bank A D} {k d p w n : ℕ}
  {L : P.Links k d} {hd : d ≤ 2 ^ p} {x : (P.records w p n).obj} (h : L.Pieces hd x)

private def interval (L : P.Links k d) {i : P.Level k d} (e : L.At i × Bool) (t : ℕ) :=
  L.base i e ≤ t ∧ t < L.base i e + 2 ^ i.1.val

private theorem lane_eq {q : ℕ} {i : P.Level k d} {a b : L.At i × Bool}
    (hs : L.site i a = L.site i b) (ha : L.interval a q) (hb : L.interval b q) : a = b := by
  have hf : (L.location i a).1 = (L.location i b).1 := hs
  have ht : (L.location i a).2.val = (L.location i b).2.val := by
    unfold interval base at ha hb
    rcases lt_trichotomy (L.location i a).2.val (L.location i b).2.val with h | h | h
    · have := Nat.mul_le_mul_left (2 ^ i.1.val) (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      omega
    · exact h
    · have := Nat.mul_le_mul_left (2 ^ i.1.val) (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      omega
  exact (L.location i).injective (Sigma.ext hf ((Fin.heq_ext_iff (congrArg (P.lanes d _) hf)).mpr ht))

include h in
private theorem Pieces.logical (i : P.Endpoint k d) (a : B n) (t : ℕ)
    (hc : Intervals.covers (P.distribute x i a) t) :
    ∃ e : L.At i.1 × Bool, L.assigned hd x i a e ∧ L.interval e t ∧
      Intervals.covers ((x i.2.val).2 a).2 (t - L.base i.1 e) := by
  unfold Intervals.covers at hc
  obtain ⟨e, he⟩ := h.active i a (by omega)
  obtain ⟨h₁, h₂, _⟩ := h.shifted he
  rw [h₁, h₂] at hc
  have hlen : L.length e.1.val ≤ 2 ^ i.1.1.val := by
    have he : L.depth e.1.val = i.1.1.val := congrArg (fun j : P.Level k d => j.1.val) e.1.2.1
    rw [← he]
    exact L.fits _
  have hb := h.bound he
  refine ⟨e, he, ?_, ?_⟩
  · unfold interval; omega
  · unfold Intervals.covers; omega

include h in
theorem Pieces.runs : L.Runs (fun _ => n) (P.distribute x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i a
    cases (Nat.zero_le (P.distribute x i a).2.1.val).eq_or_lt with
    | inl hz => rw [← hz, add_zero]; exact (P.distribute x i a).1.isLt
    | inr hp =>
      obtain ⟨e, he⟩ := h.active _ _ hp
      obtain ⟨h₁, h₂, _⟩ := h.shifted he
      rw [h₁, h₂]
      have hlen := L.end_lt i.1 e
      rw [he.1] at hlen
      have hb := h.bound he
      change _ < 2 ^ (P.depth i.2.val + 1)
      omega
  · intro i a b t ha hb
    obtain ⟨e, h₁, h₂, h₃⟩ := h.logical _ _ _ ha
    obtain ⟨f, h₄, h₅, h₆⟩ := h.logical _ _ _ hb
    have := lane_eq (h₁.1.trans h₄.1.symm) h₂ h₅
    subst f
    exact h.apart _ _ _ _ (h₁.2.trans h₄.2.symm) h₃ h₆
  · intro i e b hb
    let t := L.vector i e
    have he : (L.place (L.pair e)).1 = t.2.val := rfl
    obtain ⟨a, h₁, h₂, h₃⟩ := h.live (L.pair e) ⟨b.val, hb⟩
    have ha : L.assigned hd x t a e := ⟨rfl, h₁⟩
    obtain ⟨hs, hl, hpos⟩ := h.shifted ha
    have ht : (L.offset i e b).val = b.val + L.base i e := L.offset_val _ _ _
    change Intervals.covers ((x t.2.val).2 a).2 b.val at h₂
    change ((x t.2.val).2 a).2.2.2.val + (b.val - ((x t.2.val).2 a).2.1.val) =
      (L.pointer e.1.val e.2 ⟨b.val, hb⟩).val at h₃
    change _ = _ + L.base i e at hs
    have hbnd : (L.pointer e.1.val e.2 ⟨b.val, hb⟩).val < 2 ^ P.localWidth k d t :=
      (L.pointer _ _ _).isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    rw [Nat.mod_eq_of_lt (show ((x t.2.val).2 a).2.2.2.val < 2 ^ P.localWidth k d t by omega)] at hpos
    refine ⟨a, ?_, ?_⟩
    · change Intervals.covers (P.distribute x t a) _
      unfold Intervals.covers at h₂ ⊢
      rw [hs, hl, ht]
      omega
    · change (P.distribute x t a).2.2.val + (_ - (P.distribute x t a).1.val) = _
      rw [hpos, ht, hs, Nat.add_sub_add_right]
      exact h₃
  · intro i e b hb v hcov
    obtain ⟨a, h₁, h₂, h₃⟩ := h.logical _ _ _ hcov
    have ht : (L.offset i e b).val = b.val + L.base i e := L.offset_val _ _ _
    have he : L.interval e (L.offset i e b).val := by
      unfold interval
      have := b.isLt
      omega
    have eq : a = e := lane_eq h₁.1 h₂ he
    subst a
    have hu := h.bound h₁
    unfold Intervals.covers at h₃
    change _ ∧ (L.offset i e b).val - L.base i e < _ at h₃
    change _ ≤ L.length e.1.val at hu
    omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Bank.Links
end

/-! # Forming short interval descriptions at every eligible level -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Bank

open Coloring
open scoped Classical
variable {A D : Format} (P : Bank A D) (k d w p n : ℕ)

abbrev copies := Fmt.pi (fun _ : P.Endpoint k d => Fragments.Input w p n)
def distributionCost :=
  4 * ((P.records w p n).width + 2 * (P.copies k d w p n).width) +
    Fintype.card (P.Endpoint k d) * (4 * (2 ^ max p n * (100 + (n + 4 * w + 2 * p + k + 2)) ^ 118))

theorem distribute_net {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}
    (hu : 3 ≤ u) (hk : ∀ i, P.depth i ≤ k) :
    Map F u L (P.records w p n) (P.intervals k d (fun _ => n))
      P.distribute (P.distributionCost k d w p n) := by
  let X := P.records w p n
  let Y := P.copies k d w p n
  let f := fun (x : X.obj) (i : P.Endpoint k d) => x i.2.val
  have hc : Circuit F X Y f (X.width + 2 * Y.width) :=
    Circuit.project (fun v => ⟨v.1.2.val, v.2⟩) fun _ _ => rfl
  let b := n + 4 * w + 2 * p + k + 2
  have hd (i : P.Endpoint k d) : Map F u L (Fragments.Input w p n) (.vec n (Intervals.span (P.localWidth k d i)))
      (Fragments.runs i.1.1.val (P.localWidth k d i)) (4 * (2 ^ max p n * (100 + b) ^ 118)) := by
    obtain ⟨s, hs, ht⟩ := Fragments.cheap F (p := p) (n := n) (w := w) (b := b) i.1.1.val
      (P.localWidth k d i) (by unfold b; have := i.1.1.isLt; omega)
      (by unfold b localWidth; have := hk i.2.val; omega)
    exact (Map.circuit hu hs).mono (by omega)
  have he := ((Map.circuit (L := L) hu hc).comp (Map.family hd))
  simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at he
  exact he

end OAI.LinearAlgebra.MatrixExponent.Assembly.Bank
end

/-! The commands generated by the logical host layout agree with the physical plan. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.PeerLayout
open Coloring
open scoped Classical

variable {m m' V V' k k' d p w : ℕ} {x : Payload m V k} {y : Payload m' V' k'}
  {L : Payload.Traffic x y d} {hd : d ≤ 2 ^ p} {v : (input m m' p w).obj}

local notation "bank" => P m V k m' V' k'
local notation "H" => host m V k m' V' k'
local notation "n" => max m m'
local notation "b" => bits k k'

theorem Fits.left (h : Fits L hd v) (a : B m) :
    L.links.FitsLengths (.inl (x.seat.write a)) hd (v.1.1.2 a) := by
  constructor
  · rintro ⟨e, _ | _⟩ he
    · have ha := x.seat.injective (Sum.inl.inj he)
      change (L.src e).1 = a at ha
      subst a
      exact h.send e
    · exact (Sum.inr_ne_inl he).elim
  · intro j hj
    obtain ⟨e, he, he'⟩ := h.all_send a j hj
    exact ⟨(e, false), congrArg (fun a => Sum.inl (x.seat.write a)) he, he'⟩

theorem Fits.right (h : Fits L hd v) (a : B m') :
    L.links.FitsLengths (.inr (y.seat.write a)) hd (v.1.2.2 a) := by
  constructor
  · rintro ⟨e, _ | _⟩ he
    · exact (Sum.inl_ne_inr he).elim
    · have ha := y.seat.injective (Sum.inr.inj he)
      change (L.dst e).1 = a at ha
      subst a
      exact h.receive e
  · intro j hj
    obtain ⟨e, he, he'⟩ := h.all_receive a j hj
    exact ⟨(e, true), congrArg (fun a => Sum.inr (y.seat.write a)) he, he'⟩

variable (i : (P m V k m' V' k').Level (max k k') d)

theorem Fits.source (h : Fits L hd v) (e : L.links.At i) :
    address n b false v.1.1 (post hd (L.src e.val)) =
      (bank).codePort i H hd (L.links.location i (e, false)) := by
  rw [L.links.codePort_of_fits i H hd (e, false) _ (h.left (L.src e.val).1)]
  simp only [address, post, Equiv.apply_symm_apply, assigned_slot _ _ _ _ _ h.from_size]
  rfl

theorem Fits.destination (h : Fits L hd v) (e : L.links.At i) :
    address n b true v.1.2 (post hd (L.dst e.val)) =
      (bank).codePort i H hd (L.links.location i (e, true)) := by
  rw [L.links.codePort_of_fits i H hd (e, true) _ (h.right (L.dst e.val).1)]
  simp only [address, post, Equiv.apply_symm_apply, assigned_slot _ _ _ _ _ h.to_size]
  rfl

theorem Fits.active (h : Fits L hd v) (a : B (m + p)) :
    PeerLayout.active i.1.val v.1.1 a = true ↔ ∃ e : L.links.At i, post hd (L.src e.val) = a := by
  simp only [PeerLayout.active, enabled, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, he⟩
    obtain ⟨e, he₁, he₂⟩ := h.all_send _ _ hp
    have eq : post hd (L.src e) = a := (Match.rowIndex m p).symm_apply_eq.mpr (Prod.ext he₁ he₂)
    rw [← he₁, ← he₂, h.send] at hp he
    exact ⟨⟨e, Subtype.ext (Fin.ext he), hp⟩, eq⟩
  · rintro ⟨e, rfl⟩
    simp only [post, Equiv.apply_symm_apply]
    rw [h.send e.val]
    exact ⟨e.2.2, congrArg (fun i : (bank).Level (max k k') d => i.1.val) e.2.1⟩

private theorem Fits.rows_at (h : Fits L hd v) (e : L.links.At i) (z : B 1) :
    rows n b i.1.val v ((Match.rowIndex (m + p) 1).symm (post hd (L.src e.val), z)) =
      L.links.descriptor i H hd (e, decide (z ≠ 0)) := by
  have ha := (h.active i _).mpr ⟨e, rfl⟩
  simp only [rows, Equiv.apply_symm_apply, ha, h.peer e.val e.2.2, h.source i e, h.destination i e]
  by_cases hz : z = 0 <;> simp [hz, Bank.Links.descriptor, Bank.Links.opposite]

theorem Fits.correct (h : Fits L hd v) : control hd v = L.links.plan.control.2.1 := by
  funext i
  apply L.links.decoded
  · intro j hj
    let u := Match.rowIndex (m + p) 1 j
    obtain ⟨e, he⟩ := (h.active i u.1).mp hj
    have eq : (Match.rowIndex (m + p) 1).symm (post hd (L.src e.val), u.2) = j :=
      (Match.rowIndex (m + p) 1).symm_apply_eq.mpr (Prod.ext he rfl)
    exact ⟨(e, decide (u.2 ≠ 0)), eq ▸ h.rows_at i e u.2⟩
  · rintro ⟨e, _|_⟩
    · exact ⟨_, h.rows_at i e 0⟩
    · exact ⟨_, h.rows_at i e 1⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.PeerLayout
end

/-!
# Packing transfer metadata from logical hosts

Each record travels with its host's extent. Empty physical slots
receive zero lengths and empty fragments. The original peer grid
is available unchanged after packing.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Payload
open Coloring Transcript

abbrev Script (m m' p w n : ℕ) :=
  Format.pair (PeerLayout.input m m' p w)
    (.pair (.vec m (.vec n (Fragments.Entry w p))) (.vec m' (.vec n (Fragments.Entry w p))))

namespace Script
variable {m V k m' V' k' d p w n : ℕ}

abbrev item (w p n : ℕ) := Format.pair (Fragments.Input w p n) (.addr w)
abbrev Out (m V k m' V' k' p w n : ℕ) :=
  Format.pair ((payloadBank m V k m' V' k').records w p n)
    (.pair (PeerLayout.input m m' p w) (Lengths m' V' k'))

def empty (w p n : ℕ) : (Fragments.Input w p n).obj :=
  (fun _ => 0, fun _ => (0, 0, 0, 0))

def pad (w p n : ℕ) : (item w p n).obj := (empty w p n, 0)

def left (v : (Script m m' p w n).obj) : (Redistribute.input m w (item w p n)).obj :=
  (v.1.1.1.1, fun i => ((v.1.1.1.2 i, v.2.1 i), v.1.1.1.1 i))

def right (v : (Script m m' p w n).obj) : (Redistribute.input m' w (item w p n)).obj :=
  (v.1.1.2.1, fun i => ((v.1.1.2.2 i, v.2.2 i), v.1.1.2.1 i))

def pack (v : (Script m m' p w n).obj) : (Out m V k m' V' k' p w n).obj :=
  let l := Redistribute.eval (V := V) (k := k) _ (pad w p n) (left v)
  let r := Redistribute.eval (V := V') (k := k') _ (pad w p n) (right v)
  (Sum.elim (fun i => (l i).1) (fun i => (r i).1), v.1, fun i => Intervals.shrink (k' + 1) (r i).2)

variable {x : Payload m V k} {y : Payload m' V' k'} {M : Traffic x y d}
    {hd : d ≤ 2 ^ p} {v : (Script m m' p w n).obj} (h : PeerLayout.Fits M hd v.1)

local notation "packed" => pack (V := V) (k := k) (V' := V') (k' := k') v

include h

theorem source (i : B m) : (packed).1 (.inl (x.seat.write i)) = (v.1.1.1.2 i, v.2.1 i) := by
  have he := congrFun (Redistribute.correct x _ (pad w p n) (left v) h.from_size) (x.seat.write i)
  rw [(x.seat.valid _ _).mpr rfl] at he
  exact congrArg Prod.fst he

theorem destination (i : B m') : (packed).1 (.inr (y.seat.write i)) = (v.1.1.2.2 i, v.2.2 i) := by
  have he := congrFun (Redistribute.correct y _ (pad w p n) (right v) h.to_size) (y.seat.write i)
  rw [(y.seat.valid _ _).mpr rfl] at he
  exact congrArg Prod.fst he

theorem empty_source (s : Slot (2 ^ m) V k) (hs : x.seat.read s = none) :
    (packed).1 (.inl s) = empty w p n := by
  have he := congrFun (Redistribute.correct x _ (pad w p n) (left v) h.from_size) s
  rw [hs] at he
  exact congrArg Prod.fst he

theorem empty_destination (s : Slot (2 ^ m') V' k') (hs : y.seat.read s = none) :
    (packed).1 (.inr s) = empty w p n := by
  have he := congrFun (Redistribute.correct y _ (pad w p n) (right v) h.to_size) s
  rw [hs] at he
  exact congrArg Prod.fst he

theorem lengths : (packed).2.2 = y.lengths := by
  funext s
  have he := congrFun (Redistribute.correct y _ (pad w p n) (right v) h.to_size) s
  apply Fin.ext
  change (Redistribute.eval _ (pad w p n) (right v) s).2.val % 2 ^ (k' + 1) = y.used s
  rw [he, used]
  cases hr : y.seat.read s with
  | none => simp [pad]
  | some i =>
    change (v.1.1.2.1 i).val % 2 ^ (k' + 1) = y.length i
    rw [h.to_size, Nat.mod_eq_of_lt ((y.longest i).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))]

theorem fits (s : (payloadBank m V k m' V' k').Slot) :
    M.links.FitsLengths s hd ((packed).1 s).1 := by
  have absent (s : (payloadBank m V k m' V' k').Slot)
      (ha : ∀ a, (M.links.place a).1 ≠ s) : M.links.FitsLengths s hd (empty w p n).1 :=
    ⟨fun a h => (ha a h).elim, fun _ h => (Nat.lt_irrefl _ h).elim⟩
  rcases s with s|s
  · cases he : x.seat.read s with
    | some i => rw [(x.seat.valid _ _).mp he, source h i]; exact h.left i
    | none =>
      rw [empty_source h s he]
      apply absent
      rintro ⟨e, _|_⟩ he'
      · have hh := (x.seat.valid s (M.src e).1).mpr (Sum.inl.inj he').symm
        rw [he] at hh
        contradiction
      · exact Sum.inr_ne_inl he'
  · cases he : y.seat.read s with
    | some i => rw [(y.seat.valid _ _).mp he, destination h i]; exact h.right i
    | none =>
      rw [empty_destination h s he]
      apply absent
      rintro ⟨e, _|_⟩ he'
      · exact Sum.inl_ne_inr he'
      · have hh := (y.seat.valid s (M.dst e).1).mpr (Sum.inr.inj he').symm
        rw [he] at hh
        contradiction

end Script
end OAI.LinearAlgebra.MatrixExponent.Assembly.Payload
end

/-! Form both directions of each active peer descriptor. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.PeerLayout
open Coloring
variable (F : Type) [Field F] {m m' a b p w n t : ℕ}

theorem input_bound (hm : m + p ≤ n) (hm' : m' + p ≤ n) (hw : w ≤ t) (hn : n ≤ t) :
    (input m m' p w).width ≤ 2 ^ n * (100 + t) ^ 3 := by
  let C := 2 ^ n * (100 + t) ^ 2
  have h (k : ℕ) (hk : k + p ≤ n) : (lengths k p w).width ≤ C :=
    (lengths_bound hw).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk))
  have h₁ : (Column (m + p) (m' + p)).width ≤ C :=
    (Peers.bound_vec _ (by simpa using hm'.trans hn) hm).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by decide)))
  have h₂ : C * 3 ≤ 2 ^ n * (100 + t) ^ 3 := calc
    _ ≤ C * (100 + t) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by unfold C; rw [mul_assoc, ← pow_succ]
  unfold input
  rw [Format.width_pair, Format.width_pair]
  exact (Nat.add_le_add (Nat.add_le_add (h m hm) (h m' hm')) h₁).trans (by omega)

private def turn {R : Format} (side : B 1) (x : (Peers.desc R).obj) : (Peers.desc R).obj :=
  (x.1, if side = 0 then x.2 else (x.2.2, x.2.1))

private theorem cheap_turn (R : Format) (side : B 1) (hr : (Peers.desc R).width ≤ t) :
    Cheap F 0 t (Peers.desc R) (Peers.desc R) (turn side) 6 := by
  have x := Cheap.id F (show (Peers.desc R).width ≤ 2 ^ 0 * (100 + t) ^ 1 by simp only [pow_zero, pow_one, one_mul]; omega)
  by_cases h : side = 0
  · rw [show turn (R := R) side = id by funext x; simp [turn, h]]
    exact x.mono (by decide)
  · rw [show turn (R := R) side = fun x => (x.1, (x.2.2, x.2.1)) by funext x; simp [turn, h]]
    exact x.fst.pair (x.snd.snd.pair x.snd.fst)

private def straight (a b l : ℕ) (x : (input m m' p w).obj) (i : B (m + p)) :
    (Peers.desc (keyFmt a b p)).obj :=
  (active l x.1.1 i, address a b false x.1.1 i, address a b true x.1.2 (x.2 i))

private theorem cheap_straight (hm : m + p ≤ n) (hm' : m' + p ≤ n)
    (h : n + w + a + b + 1 ≤ t) (ht : (Peers.desc (keyFmt a b p)).width ≤ t) (l : ℕ) :
    Cheap F n t (input m m' p w) (.vec (m + p) (Peers.desc (keyFmt a b p))) (straight a b l) 130 := by
  have hw : w ≤ t := by omega
  have hn : n ≤ t := by omega
  let K := keyFmt a b p
  have hK : K.width ≤ t := by change (Peers.desc K).width ≤ t at ht; simp only [Peers.desc, Format.width_pair] at ht; omega
  have x := Cheap.id F (input_bound hm hm' hw hn)
  have old := x.fst.fst
  have flag := old.comp (Peers.lift F (cheap_active F l hw (m := m) (p := p)) hm)
  have a₁ := cheap_address F false (show m + p + w + a + b + 1 ≤ t by omega)
  have a₂ := cheap_address F true (show m' + p + w + a + b + 1 ≤ t by omega)
  have src := old.comp (Peers.lift F a₁ hm)
  have dst := x.fst.snd.comp (Peers.lift F a₂ hm')
  have remote := (dst.pair x.snd).comp (Peers.read F K hK hm' hm hn)
  have hay : Format.bit.width + (Format.pair K K).width ≤ (100 + t) ^ 2 :=
    (by rw [← Format.width_pair]; exact ht.trans (by ring_nf; omega))
  have hk' : K.width + K.width ≤ (100 + t) ^ 2 := by rw [Format.width_pair] at hay; omega
  have pair := (src.pair remote).comp (Peers.zipper F _ hm K K hk')
  have res := (flag.pair pair).comp (Peers.zipper F _ hm .bit (.pair K K) hay)
  exact res.mono (by decide)

theorem cheap_rows (hm : m + p + 1 ≤ n) (hm' : m' + p ≤ n)
    (h : n + w + a + b + 1 ≤ t) (ht : (Peers.desc (keyFmt a b p)).width ≤ t) (l : ℕ) :
    Cheap F n t (input m m' p w) (.vec (m + p + 1) (Peers.desc (keyFmt a b p))) (rows a b l) 132 := by
  have hh : m + p ≤ n := by omega
  have prep := cheap_straight F hh hm' h ht l
  let z := Match.rowIndex (m + p) 1
  have spread := Peers.reindex F (Peers.desc (keyFmt a b p)) ht hh hm (fun i => (z i).1)
  have tw := Cheap.map _ (fun i : B (m + p + 1) => cheap_turn F (keyFmt a b p) (z i).2 ht)
  have finish := Peers.lift F tw hm
  have done := (prep.comp spread).comp finish
  exact done.mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.PeerLayout
end

/-!
# Global peer commands from host extents and contact lengths

The two host banks can have different sizes. The table height uses
only the logarithm of the number of dyadic levels.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.PeerLayout

open Coloring
open scoped Classical
variable {m V k m' V' k' d p w : ℕ}

def height (m k m' k' p : ℕ) := max m m' + bits k k' + p + 2
def size (m k m' k' p w : ℕ) :=
  let n := height m k m' k' p
  16 * (max k k' + 2) * (2 ^ n * (101 + 5 * n + w) ^ 134)

theorem count_bound (hd : d ≤ 2 ^ p) (i : (P m V k m' V' k').Level (max k k') d) :
    (P m V k m' V' k').count _ d i ≤ height m k m' k' p := by
  let K := keyFmt (max m m') (bits k k') p
  let e := ((P m V k m' V' k').codePort i (host _ _ _ _ _ _) hd).trans K.serial.toEmbedding
  have h := Fintype.card_le_of_injective e e.injective
  rw [Fintype.card_fin] at h
  have he : height m k m' k' p = K.width + 1 := by simp [K, height, keyFmt, Bank.pairCode, hostFmt]; omega
  unfold Bank.count
  apply Nat.clog_le_of_le_pow
  rw [he, pow_succ]
  have := Nat.two_pow_pos K.width
  omega

private theorem level_cost (F : Type) [Field F] (hd : d ≤ 2 ^ p)
    (i : (P m V k m' V' k').Level (max k k') d) :
    let n := height m k m' k' p
    Cheap F n (1 + 5 * n + w) (input m m' p w) (Perm ((P m V k m' V' k').count _ d i))
      (fun x => control (V := V) (k := k) (V' := V') (k' := k') hd x i) 134 := by
  intro n
  let t := 1 + 5 * n + w
  let K := keyFmt (max m m') (bits k k') p
  let q := (P m V k m' V' k').count _ d i
  have hK : K.width ≤ n := by simp [K, keyFmt, Bank.pairCode, hostFmt, n, height]; omega
  have hq : q ≤ n := count_bound hd i
  have h₁ : m + p + 1 ≤ n := by unfold n height; omega
  have h₂ : m' + p ≤ n := by unfold n height; omega
  have h₃ : n + w + max m m' + bits k k' + 1 ≤ t := by unfold t n height; omega
  have h₄ : (Peers.desc K).width ≤ t := by simp only [Peers.desc, Format.width_pair]; change 1 + (K.width + K.width) ≤ _; omega
  have gen := cheap_rows F h₁ h₂ h₃ h₄ i.1.val
  have hn : Peers.height (m + p + 1) q K ≤ n := max_le h₁ (max_le hq hK)
  have ht : Peers.width (m + p + 1) q K ≤ t := by unfold Peers.width; omega
  let tab := (P m V k m' V' k').portTable i (host _ _ _ _ _ _) hd
  have dec := (Peers.lift F (Peers.cheap_decode F (m + p + 1) K tab) hn).widen ht
  exact (gen.comp dec).mono (by decide)

private theorem broadcast {F I : Type} [Field F] [Fintype I] {u : ℕ} {L : Set (Table F)}
    (hu : 3 ≤ u) (A : Format) (X : I → Format) (f : A.obj → (Fmt.pi X).obj) (J C : ℕ)
    (hI : Fintype.card I ≤ J + 1) (hA : A.width ≤ C)
    (hslot : ∀ i : I, Map F u L A (X i) (fun x => f x i) (4 * C)) :
    Map F u L A (Fmt.pi X) f (16 * (J + 2) * C) := by
  let R := Fmt.pi (fun _ : I => A)
  have hc := Map.family hslot
  have copy : Circuit F A R (fun x _ => x) (A.width + 2 * R.width) :=
    Circuit.project (A := A) (D := R) (fun v => v.2) (fun _ _ => rfl)
  have h := ((Map.circuit (L := L) hu copy).comp hc)
  have hR : R.width ≤ (J + 1) * C := by
    simp only [R, Fmt.width_pi, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul hI hA
  refine h.mono ?_
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  linarith only [hR, hA, Nat.mul_le_mul_right C hI, Nat.zero_le (J * C), Nat.zero_le C]

theorem realize {F : Type} [Field F] {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) (hd : d ≤ 2 ^ p) :
    Map F u L (input m m' p w) (S m V k m' V' k' d).peers (control hd) (size m k m' k' p w) := by
  let n := height m k m' k' p
  let t := 1 + 5 * n + w
  let C := 2 ^ n * (100 + t) ^ 134
  let A := input m m' p w
  let Z := S m V k m' V' k' d
  let I := Z.Levels
  have hslot (i : I) : Map F u L A (Perm (Z.count i))
      (fun x => control (V := V) (k := k) (V' := V') (k' := k') hd x i) (4 * C) := by
    obtain ⟨r, hr, hb⟩ := level_cost F hd i (w := w)
    change _ + _ + r ≤ C at hb
    have H := Map.circuit (L := L) hu hr
    have ht : r ≤ C := (Nat.le_add_left _ _).trans hb
    exact H.mono (Nat.mul_le_mul_left 4 ht)
  have hI : Fintype.card I ≤ max k k' + 1 := by
    let f : Z.Levels → Fin (max k k' + 1) := fun i => i.1
    have hf : Function.Injective f := Subtype.val_injective
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hA : A.width ≤ C := by
    unfold A C
    refine (input_bound (n := n) (t := t) (by unfold n height; omega)
      (by unfold n height; omega) (by unfold t; omega) (by unfold t; omega)).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have he : size m k m' k' p w = 16 * (max k k' + 2) * C := by
    unfold size
    dsimp only
    rw [show 101 + 5 * height m k m' k' p + w = 100 + t by unfold t n; omega]
  rw [he]
  have done := broadcast (F := F) (L := L) hu A (fun i : I => Perm (Z.count i))
    (control (m := m) (m' := m') (V := V) (k := k) (V' := V') (k' := k') (w := w) hd) (max k k') C hI hA hslot
  dsimp only [I, Z, A] at done
  unfold Channels.peers
  exact done

/-- Polynomial overhead above the number of padded contacts. -/
theorem size_le {t : ℕ} (hm : max m m' ≤ t) (hk : max k k' ≤ t)
    (hp : p ≤ t) (hw : w ≤ t) :
    size m k m' k' p w ≤ 2 ^ (max m m' + p) * (100 + t) ^ 274 := by
  let n := height m k m' k' p
  let a := 100 + t
  have hb : 2 ^ bits k k' ≤ 2 * (max k k' + 1) := Transcript.pow_clog_le_twice (by omega)
  have hc := Nat.lt_two_pow_self (n := bits k k')
  have hn : n ≤ 4 * t + 4 := by unfold n height; omega
  have hu : 101 + 5 * n + w ≤ a ^ 2 := by unfold a; ring_nf; omega
  have hv : 16 * (max k k' + 2) ≤ a ^ 2 := by unfold a; ring_nf; omega
  have ha : 2 ^ (bits k k' + 2) ≤ a ^ 4 := by
    have hh : 2 ^ bits k k' * 4 ≤ a ^ 2 := by unfold a; ring_nf; omega
    rw [pow_add]
    exact hh.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have he : 2 ^ n = 2 ^ (max m m' + p) * 2 ^ (bits k k' + 2) := by
    rw [← pow_add]; congr 1; unfold n height; omega
  change 16 * (max k k' + 2) * (2 ^ n * (101 + 5 * n + w) ^ 134) ≤ _
  rw [he]
  calc
    _ ≤ a ^ 2 * ((2 ^ (max m m' + p) * a ^ 4) * (a ^ 2) ^ 134) :=
      Nat.mul_le_mul hv (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (Nat.pow_le_pow_left hu 134))
    _ = _ := by rw [← pow_mul, mul_assoc _ (a ^ 4), mul_left_comm, ← pow_add, ← pow_add]

end OAI.LinearAlgebra.MatrixExponent.Assembly.PeerLayout
end

/-!
# Compiling a payload transfer

The global list has one entry per contact. Locally the address
stream is supplied as disjoint intervals, without a global
address for each transmitted bit.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Payload.Script

open Coloring PeerLayout
open scoped Classical
variable {m V k m' V' k' d p w n : ℕ} (hd : d ≤ 2 ^ p)

private def prepare : (Out m V k m' V' k' p w n).obj →
    ((S m V k m' V' k' d).shortControl (fun _ => n)).obj :=
  Prod.map (P m V k m' V' k').distribute (Prod.map (PeerLayout.control hd) mask)

def command : (Out m V k m' V' k' p w n).obj → (S m V k m' V' k' d).control.obj :=
  (S m V k m' V' k' d).expandControl (fun _ => n) (fun _ => id)
    ((P m V k m' V' k').sentinel (max k k') d) ∘ prepare hd

private def setupCost (m V k m' V' k' d p w n : ℕ) :=
  (P m V k m' V' k').distributionCost (max k k') d w p n +
    (PeerLayout.size m k m' k' p w + 8000 * (k' + 2) * (Fmt.payload m' V' k').width)

def commandCost (m V k m' V' k' d p w n : ℕ) :=
  setupCost m V k m' V' k' d p w n + (S m V k m' V' k' d).expandCost (fun _ => n)

private theorem setup_net {F : Type} [Field F] {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) :
    Map F u L (Out m V k m' V' k' p w n) ((S m V k m' V' k' d).shortControl (fun _ => n))
      (prepare hd) (setupCost m V k m' V' k' d p w n) := by
  let b := P m V k m' V' k'
  have hk (i : b.Slot) : b.depth i ≤ max k k' := by
    rcases i with i | i
    · exact (Nat.lt_succ_iff.mp i.1.isLt).trans (le_max_left _ _)
    · exact (Nat.lt_succ_iff.mp i.1.isLt).trans (le_max_right _ _)
  have ha := b.distribute_net (max k k') d w p n (F := F) (L := L) hu hk
  have hp := PeerLayout.realize (F := F) (L := L) (m := m) (m' := m') (V := V) (V' := V')
    (k := k) (k' := k') (w := w) hu hd
  have hm := mask_net (F := F) (L := L) (m := m') (V := V') (k := k') hu
  have h := ha.par (hp.par hm)
  intro a b i j
  exact h a b i j

theorem command_net {F : Type} [Field F] {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) :
    Map F u L (Out m V k m' V' k' p w n) (S m V k m' V' k' d).control
      (command hd) (commandCost m V k m' V' k' d p w n) := by
  have h := setup_net (m := m) (m' := m') (V := V) (V' := V') (k := k) (k' := k')
    (w := w) (n := n) hd (F := F) (L := L) hu
  have he := (S m V k m' V' k' d).expand_control (fun _ => n) (F := F) (L := L) hu
    (fun _ => id) ((P m V k m' V' k').sentinel (max k k') d)
  exact h.comp he

variable {x : Payload m V k} {y : Payload m' V' k'} (M : Traffic x y d)

theorem represents {q : (Script m m' p w n).obj} (hq : PeerLayout.Fits M hd q.1)
    (h : M.links.Pieces hd (pack q).1) : M.links.Represents (command hd (pack q)) := by
  have hm : mask (pack (V := V) (k := k) (V' := V') (k' := k') q).2.2 = M.links.pad := by
    rw [Script.lengths hq]
    exact funext y.mask_eq
  have he : prepare hd (pack q) = ((P m V k m' V' k').distribute (pack q).1, M.links.plan.control.2) :=
    Prod.ext rfl (Prod.ext hq.correct hm)
  rw [command, Function.comp_apply, he]
  exact Bank.Links.Runs.represents (fun _ => n) M.links _ h.runs

end OAI.LinearAlgebra.MatrixExponent.Assembly.Payload.Script
end

/-! Two independent host redistributions and fixed reindexings of the metadata. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Payload.Script
open Coloring Transcript

abbrev first (m m' p w n : ℕ) :=
  Format.pair (.pair (Redistribute.input m w (item w p n)) (Redistribute.input m' w (item w p n)))
    (PeerLayout.input m m' p w)

abbrev moved (m V k m' V' k' p w n : ℕ) :=
  Format.pair (.pair (Redistribute.output m V k (item w p n)) (Redistribute.output m' V' k' (item w p n)))
    (PeerLayout.input m m' p w)

abbrev staged (m V k m' V' k' p w n : ℕ) :=
  Format.pair ((payloadBank m V k m' V' k').records w p n)
    (.pair (PeerLayout.input m m' p w) (Fmt.pi (fun _ : Slot (2 ^ m') V' k' => .addr w)))

variable {F : Type} [Field F] {m V k m' V' k' p w n : ℕ}

private def firstPin : (first m m' p w n).pins → (Script m m' p w n).pins
  | .inr j => .inl j
  | .inl (.inl (.inl j)) => .inl (.inl (.inl (.inl j)))
  | .inl (.inl (.inr (i, .inl (.inl j)))) => .inl (.inl (.inl (.inr (i, j))))
  | .inl (.inl (.inr (i, .inl (.inr j)))) => .inr (.inl (i, j))
  | .inl (.inl (.inr (i, .inr j))) => .inl (.inl (.inl (.inl (i, j))))
  | .inl (.inr (.inl j)) => .inl (.inl (.inr (.inl j)))
  | .inl (.inr (.inr (i, .inl (.inl j)))) => .inl (.inl (.inr (.inr (i, j))))
  | .inl (.inr (.inr (i, .inl (.inr j)))) => .inr (.inr (i, j))
  | .inl (.inr (.inr (i, .inr j))) => .inl (.inl (.inr (.inl (i, j))))

private theorem first_net :
    Circuit F (Script m m' p w n) (first m m' p w n) (fun x => ((left x, right x), x.1))
      ((Script m m' p w n).width + 2 * (first m m' p w n).width) := by
  apply Circuit.project firstPin
  rintro x (((j | ⟨i, (t|t)|t⟩) | (j | ⟨i, (t|t)|t⟩)) | j) <;> rfl

private def stage (x : (moved m V k m' V' k' p w n).obj) :
    (staged m V k m' V' k' p w n).obj :=
  (Sum.elim (fun i => (x.1.1 i).1) (fun i => (x.1.2 i).1), x.2, fun i => (x.1.2 i).2)

private def stagePin : (staged m V k m' V' k' p w n).pins → (moved m V k m' V' k' p w n).pins
  | .inl ⟨.inl s, j⟩ => .inl (.inl ⟨s, .inl j⟩)
  | .inl ⟨.inr s, j⟩ => .inl (.inr ⟨s, .inl j⟩)
  | .inr (.inl j) => .inr j
  | .inr (.inr ⟨s, j⟩) => .inl (.inr ⟨s, .inr j⟩)

private theorem stage_net :
    Circuit F (moved m V k m' V' k' p w n) (staged m V k m' V' k' p w n) stage
      ((moved m V k m' V' k' p w n).width + 2 * (staged m V k m' V' k' p w n).width) := by
  apply Circuit.project stagePin
  rintro x (⟨s|s, j⟩|j|⟨s, j⟩) <;> rfl

variable {u v c c' : ℕ} {L : Set (Table F)}

def rawCost (m V k m' V' k' p w n v c c' : ℕ) :=
  4 * ((Script m m' p w n).width + 2 * (first m m' p w n).width) +
  (Redistribute.cost m k w v c + Redistribute.cost m' k' w v c' + 4 * (PeerLayout.input m m' p w).width) +
  4 * ((moved m V k m' V' k' p w n).width + 2 * (staged m V k m' V' k' p w n).width) +
  (4 * ((payloadBank m V k m' V' k').records w p n).width +
    (4 * (PeerLayout.input m m' p w).width + Fintype.card (Slot (2 ^ m') V' k') * (4 * (100 + (w + k' + 1)) ^ 2)))

theorem build (hu : 3 ≤ u) (ht : Radix.Tag F m v c) (ht' : Radix.Tag F m' v c')
    (ha : (item w p n).width ≤ v) :
    Map F u L (Script m m' p w n) (Out m V k m' V' k' p w n) pack (rawCost m V k m' V' k' p w n v c c') := by
  let mid := PeerLayout.input m m' p w
  have peer := Map.circuit (L := L) hu (Circuit.id F mid)
  have entries := Map.circuit (L := L) hu (Circuit.id F ((payloadBank m V k m' V' k').records w p n))
  obtain ⟨r, hr, hb⟩ := Intervals.cheap_shrink F (show w ≤ w + k' + 1 by omega) (show k' + 1 ≤ w + k' + 1 by omega)
  have hs := (Map.circuit (L := L) hu hr).mono (n := 4 * (100 + (w + k' + 1)) ^ 2) (by omega)
  have hall := Map.family (fun _ : Slot (2 ^ m') V' k' => hs)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hall
  have r₁ := Redistribute.realize (L := L) (V := V) (k := k) (w := w) hu ht _ ha (pad w p n)
  have r₂ := Redistribute.realize (L := L) (V := V') (k := k') (w := w) hu ht' _ ha (pad w p n)
  have pre := Map.circuit (L := L) hu (first_net (F := F) (m := m) (m' := m') (p := p) (w := w) (n := n))
  have rows := pre.comp ((r₁.par r₂).par peer)
  have after := rows.comp (Map.circuit hu stage_net)
  have result := after.comp (entries.par (peer.par hall))
  exact result

end OAI.LinearAlgebra.MatrixExponent.Assembly.Payload.Script
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Sweep -/

/-!
# Charging decoded histories to current and retired ports

Retired internal ports follow the same assignment as tether
endpoints. New core contacts increase the available budget.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
open Finset
open scoped Classical

variable {F T : Type} {x y : Wire} {L : Fringe x y T} {h a u z Δ D k : ℕ}
  (G : HostNet F L h u)

def footprint (v : G.V × Cell h) := G.past v + G.tetherLoad v + degree G.pair v * u

theorem regroup_degree (ha : a ≤ h) (v : G.V × Cell h) :
    degree (G.regroup a ha).pair (splitAddr G.V a ha v) = degree G.pair v := by
  let e := splitAddr G.V a ha
  change degree (fun i => Prod.map e e (G.pair i)) (e v) = _
  rw [degree_map]
  simp

theorem regroup_footprint (ha : a ≤ h) (v : G.V × Cell h) :
    (G.regroup a ha).footprint (splitAddr G.V a ha v) = G.footprint v := by
  let e := splitAddr G.V a ha
  have ext : (exterior G.diagram (e ∘ G.units.place) (e v) : ℝ) = G.tetherLoad v := by
    rw [exterior_comp]
    simp [push, tetherLoad]
  unfold footprint
  rw [G.regroup_degree]
  change G.past (e.symm (e v)) + _ + _ = _
  rw [Equiv.symm_apply_apply, show (G.regroup a ha).tetherLoad _ = _ from Nat.cast_injective ext]

variable [Fintype T]

theorem footprint_le (hm : G.mass ≤ L.cap) (v : G.V × Cell h) :
    G.footprint v ≤ (2 : ℝ) ^ L.discount * G.load v.1 v.2 := by
  have hr := G.rate_le
  have hs := mul_nonneg L.pos.le (push_nonneg G.park L.charge L.nonneg v)
  have hi := mul_le_of_le_one_left
    (show 0 ≤ (G.tetherLoad v : ℝ) + degree G.pair v * (u : ℝ) by positivity) hr
  have hv : G.rate * (G.footprint v : ℝ) ≤ G.load v.1 v.2 := by
    simp only [load, footprint, Nat.cast_add, Nat.cast_mul]
    linarith only [hi, hs]
  rw [rate, if_pos hm, one_div_mul_eq_div] at hv
  exact ((div_le_iff₀ (by positivity)).mp hv).trans_eq (mul_comm _ _)

theorem regroup_park (ha : a ≤ h) (v : G.V × Cell h) :
    push (G.regroup a ha).park L.charge (splitAddr G.V a ha v) = push G.park L.charge v := by
  let e := splitAddr G.V a ha
  change push (e ∘ G.park) L.charge (e v) = _
  simp [push]
  congr! 2

variable [Field F] {B : ℝ} {P : Gadget F} {H : HostNet F L h (P.b * z)}
  (s : H.Projection Δ D a) (g : Grouping H.N H.C Δ D k B H.load)
  (m : Matching (g.ends H.src H.ix) (g.ends H.dst H.ix) H.ix)
  (hz : 0 < z) (hle : Δ ≤ D) (i : g.Choice m P) (v : Site H.V h)

local notation "Q" => contracted s g m hz hle i
local notation "f" => Function.uncurry (g.route m (g.layout m P i))

theorem push_route (l : H.V × Cell h → ℝ) :
    push f l v = push (assignment s g m i) l (s.place v) := by
  simp only [push, assignment, s.place.injective.eq_iff, Function.uncurry_def]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs with h
  · exact if_pos h
  · exact if_neg h

theorem park_route : push f (push H.park L.charge) v = push (Q).park L.charge (s.place v) := by
  rw [push_route s g m i, push_comp]
  rfl

theorem past_route :
    push f (fun t => (H.past t + degree H.pair t * (P.b * z) : ℕ)) v = (Q).past (s.place v) := by
  rw [push_route s g m i]
  change _ = (H.carried (assignment s g m i) (s.place v) : ℝ)
  simp only [carried, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, push]

theorem footprint_route : push f (fun t => (H.footprint t : ℝ)) v ≤ (Q).footprint (s.place v) := by
  have ext : push f (fun t => (H.tetherLoad t : ℝ)) v = (Q).tetherLoad (s.place v) := by
    rw [push_route s g m i]
    unfold tetherLoad
    erw [← exterior_comp, port_load]
  have add : push f (fun t => (H.footprint t : ℝ)) v =
      push f (fun t => (H.past t + degree H.pair t * (P.b * z) : ℕ)) v +
        push f (fun t => (H.tetherLoad t : ℝ)) v := by
    unfold push
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    split_ifs
    · simp only [footprint, Nat.cast_add]; exact add_right_comm _ _ _
    · exact (add_zero _).symm
  erw [add, ext, past_route s g m hz hle i]
  simp only [footprint, Nat.cast_add]
  exact le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) _)

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
end

/-! # Splitting the recorded charge into core arity and frozen weight -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Shows
open Coloring Packing Rounds
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {u : ℕ}
    {D : Template F} {r : D.format.obj} {Q : LocalTerm F x y D.scheme.h u} (s : D.Shows r Q)

def weight (a : Q.V × Cell D.scheme.h) :=
  D.load (D.counter r (s.host a.1) (cellIndex _ a.2))

theorem weight_eq (a : Q.V × Cell D.scheme.h) : s.weight a = push Q.frame.place Q.charge a := by
  rw [weight, s.amount]
  unfold push
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [s.vertex]
  simp only [s.host.injective.eq_iff, (cellIndex _).injective.eq_iff, ← Prod.ext_iff]
  congr

theorem weight_at (v : Q.diagram.V) : s.weight (Q.frame.place v) = Q.charge v := by
  rw [weight_eq]
  simp [push, Q.one.eq_iff]

theorem amount_at (v : Q.diagram.V) :
    D.load (D.counter r (s.pres.vertex v).1 (s.pres.vertex v).2.1) = Q.charge v := by
  rw [s.vertex]
  exact s.weight_at v

theorem occupied (hu : 0 < u) (i : B D.scheme.m) (j : B D.scheme.h) :
    0 < D.load (D.counter r i j) ↔ (i, j, 0) ∈ Set.range s.pres.vertex := by
  constructor
  · intro h
    by_contra! hc
    have hz : D.load (D.counter r i j) = 0 := by
      rw [s.amount]
      refine Finset.sum_eq_zero fun v _ => if_neg ?_
      rintro ⟨hi, hj⟩
      exact hc ⟨v, Prod.ext hi (Prod.ext hj (by rw [s.vertex]))⟩
    linarith
  · rintro ⟨v, hv⟩
    have := s.amount_at v
    rw [hv] at this
    rw [this]
    exact (Nat.cast_pos.mpr hu).trans_le (Q.floor v)

private theorem missing {J I : Type} [Fintype J] {f : J → I} {a : I} (l : J → ℝ)
    (h : ∀ j, f j ≠ a) : push f l a = 0 := by simp [push, h]

theorem frozen_weight (a : Q.V × Cell D.scheme.h) :
    push (fun t : Q.freeze.Fixed => Q.frame.place t.val) (fun t => Q.charge t.val) a =
      if D.frozen r (s.host a.1) then s.weight a else 0 := by
  by_cases h : ∃ v, Q.frame.place v = a
  · obtain ⟨v, rfl⟩ := h
    rw [s.weight_at]
    have hv := (s.frozen (Q.frame.place v).1).trans (Q.frame.keep v)
    by_cases f : Q.freeze.frozen v
    · rw [if_pos (hv.mpr f)]
      let w : Q.freeze.Fixed := ⟨v, f⟩
      change push _ _ (Q.frame.place w.val) = Q.charge w.val
      simp [push, Q.one.eq_iff, Subtype.val_inj]
    · rw [if_neg (mt hv.mp f)]
      exact missing _ fun j he => f (Q.one he ▸ j.property)
  · have ha v : Q.frame.place v ≠ a := fun he => h ⟨v, he⟩
    rw [s.weight_eq, missing Q.charge ha, ite_self]
    exact missing _ fun j => ha j.val

theorem mobile_weight (a : Q.V × Cell D.scheme.h) :
    push (fun t : Q.freeze.Core => Q.frame.place t.val) (fun t => (Q.diagram.arity t.val : ℝ)) a =
      if D.frozen r (s.host a.1) then 0 else max 0 (s.weight a - u) := by
  by_cases h : ∃ v, Q.frame.place v = a
  · obtain ⟨v, rfl⟩ := h
    rw [s.weight_at, s.charge, add_sub_cancel_right, max_eq_right (Nat.cast_nonneg _)]
    have hv := (s.frozen (Q.frame.place v).1).trans (Q.frame.keep v)
    by_cases f : Q.freeze.frozen v
    · rw [if_pos (hv.mpr f)]
      exact missing _ fun j he => j.property ((Q.one he).symm ▸ f)
    · rw [if_neg (mt hv.mp f)]
      let w : Q.freeze.Core := ⟨v, f⟩
      change push _ _ (Q.frame.place w.val) = (Q.diagram.arity w.val : ℝ)
      simp [push, Q.one.eq_iff, Subtype.val_inj]
  · have ha v : Q.frame.place v ≠ a := fun he => h ⟨v, he⟩
    rw [s.weight_eq, missing Q.charge ha, max_eq_left (sub_nonpos.mpr (Nat.cast_nonneg _)), ite_self]
    exact missing _ fun j => ha j.val

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Shows
end

/-! # The core encoded by a cut presentation -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Shows
open Coloring Packing Rounds
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {u : ℕ}
    {D : Template F} {r : D.format.obj} {Q : LocalTerm F x y D.scheme.h u}
    (s : D.Shows r Q) (hu : 0 < u) (L : Fringe Q.freeze.x Q.freeze.y Q.freeze.Fixed)
    (hL : L.tensor = Q.freeze.border.tensor) (hc : L.charge = fun i => Q.charge i.val)

local notation "G" => Q.frame.hostOf hu L hL s.packets
local notation "Y" => D.cut u L.scale
local notation "t" => D.remove u L.scale r

include hc in
private theorem park_at (v : Q.V) (i : Cell D.scheme.h) :
    (Y).park ((Y).counter t (s.host v) (cellIndex _ i)) = push (G).park L.charge (v, i) := by
  have hf := s.frozen_weight (v, i)
  rw [← hc] at hf
  refine Eq.trans ?_ hf.symm
  simp only [weight, Template.counter, Template.cut, Template.remove, Equiv.symm_apply_apply]

include hc in
private theorem load_at (v : Q.V) (i : Cell D.scheme.h) :
    (Y).load ((Y).counter t (s.host v) (cellIndex _ i)) = (G).load v i := by
  have h := HostNet.load_eq (G) (v, i)
  rw [show (G).past (v, i) = 0 from rfl, Nat.cast_zero, mul_zero, add_zero] at h
  have hf := s.frozen_weight (v, i)
  rw [← hc] at hf
  refine Eq.trans ?_ h.symm
  change _ = push (fun j : Q.freeze.Core => Q.frame.place j.val) (fun j => (Q.diagram.arity j.val : ℝ)) (v, i)
    + L.scale * push (fun j : Q.freeze.Fixed => Q.frame.place j.val) L.charge (v, i)
  rw [s.mobile_weight, hf]
  simp only [weight, Template.counter, Template.cut, Template.remove, Equiv.symm_apply_apply]
  split <;> simp only [zero_add, mul_zero, add_zero]

def encode : (Y).Encodes t (G) where
  post := s.posting hu L hL
  block _ := rfl
  live := s.live
  frozen := s.frozen
  closed := s.closed
  reciprocal := s.reciprocal
  edge := s.edge
  core := s.core
  load := s.load_at hu L hL hc
  park := s.park_at hu L hL hc
  past _ _ := rfl

theorem span (j : (s.encode hu L hL hc).post.toPresentation.BorderSpan) :
    (s.encode hu L hL hc).post.toPresentation.borderWidth j = u :=
  s.pres.freeze_borderWidth Q.freeze (D.mobile r) s.kept s.uniform j

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Shows
end

/-! # Exterior payload height of a presented board -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents
open Coloring
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {D : Template F}
  {r : D.format.obj} {P : Rounds.Board F a b D.scheme.h} (p : D.Presents r P)

include p in
/-- A host has at most one station in each block. Index an exterior bit
by its block and its ordinal among all ports of that station. -/
theorem fits {t : ℕ} (bound : ∀ v, P.diagram.arity v ≤ 2 ^ t) :
    D.scheme.Fits r.1 (2 ^ D.scheme.m + wd a + wd b) (D.scheme.h + t) := by
  refine p.pres.fits le_rfl fun i => ?_
  let e := Equiv.ofBijective p.pres.toSeating.atPin p.pres.toSeating.atPin_bijective
  let locate (q : D.scheme.fiber r.1 i) := e.symm q.val.val
  have loc (q : D.scheme.fiber r.1 i) : (p.pres.vertex (locate q).1).1 = i :=
    (congrArg (fun z => z.1.1.1) (e.apply_symm_apply q.val.val)).trans q.property
  let rank (v : P.diagram.V) : P.diagram.Port v ↪ B t :=
    Classical.choice (Function.Embedding.nonempty_of_card_le
      (by simpa [Diagram.Port, Diagram.arity] using bound v))
  let encode (q : Σ v, P.diagram.Port v) := ((p.pres.vertex q.1).2.1, rank q.1 q.2)
  have eq_of_code (q s : Σ v, P.diagram.Port v)
      (he : (p.pres.vertex q.1).1 = (p.pres.vertex s.1).1) (hh : encode q = encode s) : q = s := by
    obtain ⟨v, k⟩ := q
    obtain ⟨w, l⟩ := s
    have hv : v = w := p.pres.vertex.injective (Prod.ext he
      (Prod.ext (congrArg (fun z : B D.scheme.h × B t => z.1) hh) (by rw [p.vertex, p.vertex])))
    subst w
    exact congrArg (Sigma.mk v) ((rank v).injective (congrArg Prod.snd hh))
  have hinj : Function.Injective (encode ∘ locate) := fun q s h =>
    Subtype.ext (Subtype.ext (e.symm.injective (eq_of_code _ _ ((loc q).trans (loc s).symm) h)))
  simpa [Scheme.load, pow_add] using Fintype.card_le_of_injective _ hinj

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents
end

/-! # Encoding arity, parked charge, and accumulated history in one word -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring Packing
open scoped Classical

structure Meter where
  count : ℕ
  load : B count → ℝ
  park : B count → ℝ
  past : B count → ℕ
  encode : ℕ → ℝ → ℕ → B count

namespace Meter
variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u : ℕ}
  (M : Meter) (H : HostNet F L h u)

def read (w : H.V × Cell h) :=
  M.encode (H.tetherLoad w + Packing.degree H.pair w * u) (push H.park L.charge w) (H.past w)

def Valid : Prop :=
  ∀ w, M.load (M.read H w) = H.load w.1 w.2 ∧
    M.park (M.read H w) = push H.park L.charge w ∧ M.past (M.read H w) = H.past w

end Meter
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! # Bounded integer counters for arity, parked charge, and history -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Meter
open Coloring Packing
open scoped Classical

private abbrev words (n : ℕ) := B n × B n × B n

private def pack (n : ℕ) : words n ≃ B (3 * n) := Fintype.equivOfCardEq (by
  simp only [words, Fintype.card_prod, Fintype.card_fin, ← pow_add]
  congr 1; omega)

private def word (n x : ℕ) : B n := if h : x < 2 ^ n then ⟨x, h⟩ else 0

private theorem exact_word {n x : ℕ} (h : x < 2 ^ n) : (word n x).val = x := by simp [word, h]

def bounded (n : ℕ) (scale rate : ℝ) : Meter where
  count := 3 * n
  load i := let w := (pack n).symm i
            w.1.val + scale * w.2.1.val + rate * w.2.2.val
  park i := ((pack n).symm i).2.1.val
  past i := ((pack n).symm i).2.2.val
  encode a p c := pack n (word n a, word n ⌊p⌋₊, word n c)

variable {F T : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {h u : ℕ}
  (G : HostNet F L h u)

theorem bounded_valid (n : ℕ) (rate : ℝ) (hr : G.rate = rate)
    (hi : ∀ v, G.footprint v < 2 ^ n)
    (hp : ∀ v, ∃ j : ℕ, j < 2 ^ n ∧ push G.park L.charge v = j) :
    (bounded n L.scale rate).Valid G := by
  intro v
  obtain ⟨j, hj, hp⟩ := hp v
  have ha : G.tetherLoad v + Packing.degree G.pair v * u < 2 ^ n := by
    have := hi v; unfold HostNet.footprint at this; omega
  have hc : G.past v < 2 ^ n := by
    have := hi v; unfold HostNet.footprint at this; omega
  simp only [read, bounded, hp, Nat.floor_natCast, Equiv.symm_apply_apply, exact_word ha,
    exact_word hj, exact_word hc, HostNet.load, hr, Prod.mk.eta, Nat.cast_add, Nat.cast_mul, and_self]

theorem parked (n : ℕ) (hl : ∀ v i, G.load v i < L.scale * (2 : ℝ) ^ n)
    (charge : ∀ t, ∃ x : ℕ, L.charge t = x) (v : G.V × Cell h) :
    ∃ j : ℕ, j < 2 ^ n ∧ push G.park L.charge v = j := by
  choose f hf using charge
  let j := ∑ t, if G.park t = v then f t else 0
  have hj : push G.park L.charge v = (j : ℝ) := by
    simp only [push, j, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, hf]
  refine ⟨j, ?_, hj⟩
  have he : L.scale * j ≤ G.load v.1 v.2 := by
    unfold HostNet.load
    rw [hj]
    exact (le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_right (mul_nonneg G.rate_nonneg (Nat.cast_nonneg _)))
  have hh := lt_of_mul_lt_mul_left (he.trans_lt (hl _ _)) L.pos.le
  exact_mod_cast hh

theorem valid_of_charge (n : ℕ) (B : ℝ)
    (mass : G.mass ≤ L.cap) (load : ∀ v i, G.load v i ≤ B)
    (scale : B < L.scale * (2 : ℝ) ^ n) (size : (2 : ℝ) ^ L.discount * B < (2 : ℝ) ^ n)
    (charge : ∀ t, ∃ x : ℕ, L.charge t = x) :
    (bounded n L.scale (1 / (2 : ℝ) ^ L.discount)).Valid G := by
  refine bounded_valid G n _ (if_pos mass) ?_ ?_
  · intro v
    have hv := (G.footprint_le mass v).trans (mul_le_mul_of_nonneg_left (load v.1 v.2) (by positivity))
    exact_mod_cast hv.trans_lt size
  · exact parked G n (fun v i => (load v i).trans_lt scale) charge

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Meter
end

/-! # Keeping host metadata while withdrawing isolated scalars -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire}

namespace Assembly.Template
variable (T : Template F)

abbrev sweep : Template F := { T with scheme := T.scheme.sweep }

variable {T} {Z : Type} [Fintype Z] {L : Packing.Fringe x y Z} {u : ℕ}
  {r : T.format.obj} {G : Packing.HostNet F L T.scheme.h u}

def Encodes.sweep (e : T.Encodes r G) : T.sweep.Encodes r G.sweep :=
  { e with post := e.post.sweep }

end Assembly.Template

end OAI.LinearAlgebra.MatrixExponent
end

/-! # Combining short controller records and reading neighboring headers -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring

variable {F : Type} [Field F] {u m n k : ℕ} {L : Set (Table F)} {A D E : Format}

theorem Map.pair {f : A.obj → D.obj} {g : A.obj → E.obj} (hu : 3 ≤ u)
    (hf : Map F u L A D f m) (hg : Map F u L A E g n) :
    Map F u L A (.pair D E) (fun x => (f x, g x)) (20 * A.width + m + n) := by
  have h : Circuit F A (.pair A A) (fun x => (x, x)) (5 * A.width) := by
    refine (Circuit.project (D := .pair A A) (Sum.elim id id) ?_).mono ?_
    · rintro x (i|i) <;> rfl
    · simp only [Format.width_pair]; omega
  exact ((Map.circuit hu h).comp (hf.par hg)).mono (by omega)

theorem Map.project {f : A.obj → D.obj} (hu : 3 ≤ u) (e : D.pins → A.pins)
    (he : ∀ x i, D.code (f x) i = A.code x (e i)) :
    Map F u L A D f (4 * (A.width + 2 * D.width)) := Map.circuit hu (Circuit.project e he)

theorem Map.cheap {h b d : ℕ} {f : A.obj → D.obj} (hu : 3 ≤ u) (hf : Cheap F h b A D f d) :
    Map F u L A D f (4 * (2 ^ h * (100 + b) ^ d)) := by
  obtain ⟨_, ht, hc⟩ := hf
  exact Map.circuit hu (ht.mono (by omega))

namespace Template

variable (D : Template F) (k : ℕ)
abbrev Depths := Mixing.Num D.scheme.m k
abbrev Next := Mixing.Matrix D.scheme.m D.scheme.d k
abbrev NetworkDepths := D.format.pair (D.Depths k)
private abbrev Queries := (D.Depths k).pair (.vec D.scheme.d (Perm D.scheme.m))

def nearDepth (x : (D.NetworkDepths k).obj) : (D.Next k).obj :=
  fun i j => x.2 (D.nav x.1 i j)

def nearCost := 4 * ((D.NetworkDepths k).width + 2 * (D.Queries k).width) +
  4 * (2 ^ D.scheme.m * (100 + (D.scheme.m + k + 2 ^ D.scheme.d)) ^ 12)

theorem near_net (hu : 3 ≤ u) :
    Map F u L (D.NetworkDepths k) (D.Next k) (D.nearDepth k) (D.nearCost k) := by
  let X := D.NetworkDepths k
  let Y := D.Queries k
  let b := D.scheme.m + k + 2 ^ D.scheme.d
  have prep : Map F u L X Y (fun x => (x.2, fun i j => D.nav x.1 j i)) (4 * (X.width + 2 * Y.width)) := by
    apply Map.project hu (Sum.elim Sum.inr (fun t => .inl (.inl (t.2.1, .inl (t.1, t.2.2)))))
    rintro x (i|i) <;> rfl
  have he : 0 < 2 ^ D.scheme.d := by positivity
  have hn := Cheap.neighbors F (.addr k) D.scheme.m b D.scheme.d
    (by unfold b; omega) (by rw [Format.width_addr]; unfold b; omega) (by unfold b; omega)
  exact prep.comp (Map.cheap hu hn)

end Template
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Formats and costs for computing the mixer and depth records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
open Coloring
variable {F : Type} (T : Template F) (k d : ℕ)
local notation "m" => T.scheme.m
local notation "h" => T.scheme.h
local notation "b" => T.scheme.d

abbrev Sources := Format.vec m (.vec h T.MixSource)
abbrev Digits := Format.vec h (T.Summand d)
abbrev Split := Format.pair (Mixing.Num h d) (Mixing.Matrix h b T.CounterBits)
abbrev Stats := Format.vec m (T.Statistics k)
abbrev Window := Format.pair .bit ((Group.Flags b).pair (.pair (.addr k) (Mixing.Num b k)))
abbrev Windows := Format.vec m (Window T k)
abbrev Travel := (T.NetworkDepths k).pair (T.Depths k)
abbrev Heads := Format.vec T.widthCols (Mixing.Header k)
abbrev Sides := Format.pair (.vec m (Heads T k)) (Mixing.Matrix m h T.profileBits)
abbrev First := T.format.pair (Stats T k)
abbrev Both := (First T k).pair (T.Depths k)

def project (A B : Format) := 4 * (A.width + 2 * B.width)

def arity := 3 + T.MixSource.width + (T.Summand d).width + (d + h) + k +
  (Window T k).width + (Heads T k).width + T.profileBits + Mixing.arity T.widthCols h k T.profileBits d

def localCost := 2 ^ h * (1 + arity T k d) + project (Digits T d) (Split T d) +
  (4 * (2 ^ h * (100 + d) ^ 5) + (1 + arity T k d) + 4 * Mixing.collectCost h b T.CounterBits)

def tallyCost := project T.format (Sources T) + 2 ^ m * localCost T k d

def gatherCost := 24 * (Travel T k).width + project (Travel T k) (T.NetworkDepths k) +
  T.nearCost k + project ((Travel T k).pair (T.Next k)) (Windows T k)

def waveCost (n : ℕ) := project (T.NetworkDepths k) (T.Depths k) +
  n * (24 * (T.NetworkDepths k).width + gatherCost T k + 2 ^ m * (1 + arity T k d))

def profileCost := 20 * (T.NetworkDepths k).width +
  (project (T.NetworkDepths k) (Travel T k) + gatherCost T k + 2 ^ m * (1 + arity T k d)) +
  (project (T.NetworkDepths k) (Sources T) + 2 ^ m * (2 ^ h * (1 + arity T k d))) +
  project (Sides T k) (T.profileShape k)

def cost (n : ℕ) := 48 * T.format.width + tallyCost T k d +
  24 * (First T k).width + project (First T k) (T.NetworkDepths k) + waveCost T k d n +
  20 * (Both T k).width + project (Both T k) (T.NetworkDepths k) + profileCost T k d +
  Mixing.extractionCost m T.widthCols h k T.profileBits d + Mixing.cost (m + T.widthCols) h k d +
  project (Both T k) (Stats T k)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
end

/-! # The short tables used to select a mixer -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
open Coloring
variable {F : Type} (T : Template F) (k d : ℕ)
local notation "m" => T.scheme.m
local notation "h" => T.scheme.h
local notation "b" => T.scheme.d

structure Params where
  a : ℕ
  u : ℕ
  Δ : ℕ
  D : ℕ
  Z : ℕ
  g : ℕ
  W : ℝ

variable (C : Params)

def step (z : (Window T k).obj) : B k :=
  Fin.ofNat _ (Mixing.update C.Δ C.D z.2.1 z.2.2.1.val (fun j => (z.2.2.2 j).val))

def heads (z : (Window T k).obj) : (Heads T k).obj := T.heads z.1 z.2.2.1 z.2.2.2

def pack (z : T.MixSource.obj) : B T.profileBits := (Match.rowIndex _ _).symm z

variable [Field F]
open scoped Classical

abbrev election := Mixing.rowKeys C.g (T.getLoad C.u C.Z d) F h k

def keys :=
  insert (Mixing.graph F T.MixSource (T.Summand d) (T.summand C.Z d))
  (insert (Mixing.graph F (.addr (d + h)) (.addr k) (request C.a C.Z k C.W))
  (insert (Mixing.graph F (Window T k) (.addr k) (step T k C))
  (insert (Mixing.graph F (Window T k) (Heads T k) (heads T k))
  (insert (Mixing.graph F T.MixSource (.addr T.profileBits) (pack T))
    (election T k d C)))))

theorem few : (keys T k d C).card ≤ 12 := by
  unfold keys
  iterate 5
    apply (Finset.card_insert_le _ _).trans
    apply Nat.add_le_add_right
  exact Mixing.rowKeys_size ..

theorem narrow {v : Table F} (hv : v ∈ keys T k d C) :
    wd v.1 + wd v.2.1 ≤ arity T k d := by
  unfold arity
  simp only [keys, Finset.mem_insert] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | hv
  · simp only [Mixing.graph, lookup, wd_word]; omega
  · simp only [Mixing.graph, lookup, wd_word, Format.width_addr]; omega
  · simp only [Mixing.graph, lookup, wd_word, Format.width_addr]; omega
  · simp only [Mixing.graph, lookup, wd_word]; omega
  · simp only [Mixing.graph, lookup, wd_word, Format.width_addr]; omega
  · exact (Mixing.rowKeys_arity _ _ hv).trans (Nat.le_add_left ..)

variable {u : ℕ} {L : Set (Table F)} (ha : arity T k d ≤ u) (hl : (keys T k d C : Set _) ⊆ L)

omit [Field F] in
include ha in
theorem three : 3 ≤ u := by unfold arity at ha; omega

include ha hl in
theorem gate (A D : Format) (f : A.obj → D.obj) (hf : Mixing.graph F A D f ∈ keys T k d C) :
    Map F u L A D f (1 + arity T k d) := by
  have hb : A.width + D.width ≤ arity T k d := by
    simpa only [Mixing.graph, lookup, wd_word] using narrow T k d C hf
  exact (Mixing.gate (hb.trans ha) (hl hf)).mono (by omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
end

/-! # Summing the scaled load and contact counts at each host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
open Coloring
variable {F : Type} (T : Template F) (k d : ℕ)
local notation "m" => T.scheme.m
local notation "h" => T.scheme.h
local notation "b" => T.scheme.d
variable [Field F] (C : Params) {u : ℕ} {L : Set (Table F)}
  (ha : arity T k d ≤ u) (hl : (keys T k d C : Set _) ⊆ L)
open scoped Classical

def readSource : (Sources T).pins → T.format.pins
  | (i, j, .inl x) => .inl (i, .inr (j, x))
  | (i, j, .inr x) => .inr (i, .inr (.inr (j, x)))

omit [Field F] in
theorem source_read (r : T.format.obj) (i : (Sources T).pins) :
    (Sources T).code (T.source r) i = T.format.code r (readSource T i) := by
  rcases i with ⟨i, j, x|x⟩ <;> rfl

include ha hl in
private theorem summary_net :
    Map F u L (.vec h T.MixSource) (T.Statistics k) (T.summary C.a C.Z k d C.W)
      (localCost T k d) := by
  have hu := three T k d ha
  have h₁ := gate T k d C ha hl T.MixSource (T.Summand d) (T.summand C.Z d)
    (Finset.mem_insert_self ..)
  have h₂ := gate T k d C ha hl (.addr (d + h)) (.addr k) (request C.a C.Z k C.W)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have split : Map F u L (Digits T d) (Split T d) (fun q => (fun j => (q j).1, fun j => (q j).2))
      (project (Digits T d) (Split T d)) := by
    refine Map.project hu (Sum.elim (fun p => (p.1, .inl p.2)) (fun p => (p.1, .inr p.2))) ?_
    rintro q (i|i) <;> rfl
  have h₃ := (Map.cheap (L:=L) hu (cheap_total F h d)).comp h₂
  have h₄ := Map.circuit (L:=L) hu (Mixing.collect_net F h b T.CounterBits)
  exact ((Map.vec (t:=h) _ (fun _ => h₁)).comp split).comp (h₃.par h₄)

def tally (r : T.format.obj) : (Stats T k).obj := fun v =>
  (T.startDepth C.a C.Z k d C.W r v, T.unitCount r v)

include ha hl in
theorem tally_net : Map F u L T.format (Stats T k) (tally T k d C) (tallyCost T k d) := by
  have prep := Map.project (L:=L) (three T k d ha) (readSource T) (source_read T)
  exact prep.comp (Map.vec _ (fun _ => summary_net T k d C ha hl))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
end

/-! # Propagating the base depths through the host graph -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
open Coloring
variable {F : Type} (T : Template F) (k d : ℕ)
local notation "m" => T.scheme.m
local notation "h" => T.scheme.h
local notation "b" => T.scheme.d
variable [Field F] (C : Params) {u : ℕ} {L : Set (Table F)}
  (ha : arity T k d ≤ u) (hl : (keys T k d C : Set _) ⊆ L)
open scoped Classical

def gather (x : (Travel T k).obj) : (Windows T k).obj :=
  fun v => (T.live x.1.1 v, T.flags x.1.1 v, x.1.2 v, x.2 ∘ T.nav x.1.1 v)

theorem gather_net (hu : 3 ≤ u) : Map F u L (Travel T k) (Windows T k) (gather T k)
    (gatherCost T k) := by
  let A := Travel T k
  let B := T.NetworkDepths k
  let D := A.pair (T.Next k)
  have pick : Map F u L A B (fun x => (x.1.1, x.2)) (project A B) := by
    apply Map.project hu (Sum.elim (fun i => .inl (.inl i)) Sum.inr)
    rintro x (i|i) <;> rfl
  let f (x : D.obj) (v : Coloring.B m) := (T.live x.1.1.1 v, T.flags x.1.1.1 v, x.1.1.2 v, x.2 v)
  have last : Map F u L D (Windows T k) f (project D (Windows T k)) := by
    let j : (Windows T k).pins → D.pins
      | (v, .inl i) => .inl (.inl (.inl (.inr (v, .inl (.inl i)))))
      | (v, .inr (.inl i)) => .inl (.inl (.inl (.inr (v, .inr (.inl i)))))
      | (v, .inr (.inr (.inl i))) => .inl (.inl (.inr (v, i)))
      | (v, .inr (.inr (.inr i))) => .inr (v, i)
    apply Map.project hu j
    rintro x ⟨v, i|i|i|i⟩ <;> rfl
  have mid := (Map.circuit hu (Circuit.id F A)).pair hu (pick.comp (T.near_net k hu))
  exact (mid.comp last).mono (by unfold gatherCost; dsimp only [A, B, D]; omega)

def wave (n : ℕ) (x : (T.NetworkDepths k).obj) :=
  Mixing.wave C.Δ C.D (T.nav x.1) (T.flags x.1) x.2 n

include ha hl in
theorem wave_net (n : ℕ) : Map F u L (T.NetworkDepths k) (T.Depths k) (wave T k C n)
    (waveCost T k d n) := by
  have hu := three T k d ha
  induction n with
  | zero =>
    rw [waveCost, zero_mul, add_zero]
    exact Map.project hu Sum.inr (fun _ _ => rfl)
  | succ n ih =>
    have g := gate T k d C ha hl (Window T k) (.addr k) (step T k C) (by simp [keys])
    have upd := (gather_net T k hu).comp (Map.vec (t:=m) _ (fun _ => g))
    have data := (Map.circuit hu (Circuit.id F (T.NetworkDepths k))).pair hu ih
    exact (data.comp upd).mono (by unfold waveCost; rw [Nat.succ_mul n]; omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
end

/-! # Preparing the matrix of rows used by the mixer election -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
open Coloring
variable {F : Type} (T : Template F) (k d : ℕ)
local notation "m" => T.scheme.m
local notation "h" => T.scheme.h
local notation "b" => T.scheme.d
variable [Field F] (C : Params) {u : ℕ} {L : Set (Table F)}
  (ha : arity T k d ≤ u) (hl : (keys T k d C : Set _) ⊆ L)
open scoped Classical

include ha hl in
theorem profile_net : Map F u L (T.NetworkDepths k) (T.profileShape k) (fun x => T.profile x.1 x.2)
    (profileCost T k d) := by
  have hu := three T k d ha
  let A := T.NetworkDepths k
  have dup : Map F u L A (Travel T k) (fun x => (x, x.2)) (project A (Travel T k)) := by
    apply Map.project hu (Sum.elim id Sum.inr)
    rintro x (j|j) <;> rfl
  have head := gate T k d C ha hl (Window T k) (Heads T k) (heads T k) (by simp [keys])
  have first := (dup.comp (gather_net T k hu)).comp (Map.vec (t:=m) _ (fun _ => head))
  have data : Map F u L A (Sources T) (fun x => T.source x.1) (project A (Sources T)) :=
    Map.project hu (Sum.inl ∘ readSource T) (fun x i => source_read T x.1 i)
  have encode := gate T k d C ha hl T.MixSource (.addr T.profileBits) (pack T) (by simp [keys])
  have second := data.comp (Map.vec (t:=m) _ (fun _ => Map.vec (t:=h) _ (fun _ => encode)))
  have zip : Map F u L (Sides T k) (T.profileShape k) (fun x v => (x.1 v, x.2 v))
      (project (Sides T k) (T.profileShape k)) := by
    apply Map.project (A:=Sides T k) hu (fun p : (T.profileShape k).pins => p.2.elim (fun i => .inl (p.1, i)) (fun i => .inr (p.1, i)))
    rintro x ⟨v, i|i⟩ <;> rfl
  exact (Map.pair hu first second).comp zip

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
end

/-! # Joint circuit for the elected mixer, final depths and contact totals -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
open Coloring
variable {F : Type} (T : Template F) (k d : ℕ)
local notation "m" => T.scheme.m
local notation "h" => T.scheme.h
local notation "b" => T.scheme.d
variable [Field F] (C : Params) {u : ℕ} {L : Set (Table F)}
  (ha : arity T k d ≤ u) (hl : (keys T k d C : Set _) ⊆ L)
open scoped Classical

def prepare (t : ℕ) (hk : h < 2 ^ k) (r : T.format.obj) : (History.Reset.Tile.pair T k).obj :=
  (r, T.mixerChoice C.a t C.Δ C.D C.u C.g C.Z k d hk C.W r,
    fun v => (T.baseDepth C.a t C.Δ C.D C.Z k d C.W r v, T.unitCount r v))

include ha hl in
theorem prepare_net (t : ℕ) (hk : h < 2 ^ k) :
    Map F u L T.format (History.Reset.Tile.pair T k) (prepare T k d C t hk) (cost T k d (h - t - C.a)) := by
  have hu := three T k d ha
  let A := First T k
  let D := Both T k
  let Y := T.NetworkDepths k
  have start : Map F u L A Y (fun x => (x.1, fun v => (x.2 v).1)) (project A Y) := by
    apply Map.project hu (Sum.map id (fun p => (p.1, .inl p.2)))
    rintro q (i|⟨i, j⟩) <;> rfl
  have select : Map F u L D Y (fun x => (x.1.1, x.2)) (project D Y) := by
    apply Map.project hu (Sum.map Sum.inl id)
    rintro q (i|i) <;> rfl
  have stats : Map F u L D (Stats T k) (fun x v => (x.2 v, (x.1.2 v).2)) (project D (Stats T k)) := by
    apply Map.project (A:=D) hu (fun p : (Stats T k).pins => p.2.elim (fun i => .inr (p.1, i)) (fun i => .inl (.inr (p.1, .inr i))))
    rintro q ⟨i, j|j⟩ <;> rfl
  have input := Map.circuit (L:=L) hu (Circuit.id F T.format)
  have sums := Map.pair hu input (tally_net T k d C ha hl)
  have run := start.comp (wave_net T k d C ha hl (h - t - C.a))
  have mid := sums.comp (Map.pair hu (Map.circuit hu (Circuit.id F A)) run)
  have prof := select.comp (profile_net T k d C ha hl)
  have keys' : (election T k d C : Set (Table F)) ⊆ L := by
    intro i hi
    apply hl
    iterate 5 apply Finset.mem_insert_of_mem
    exact hi
  have win := Mixing.elect_records («m»:=m) C.g (T.getLoad C.u C.Z d) hk
    ((Nat.le_add_left ..).trans ha) keys'
  have elect := mid.comp (Map.pair hu (prof.comp win) stats)
  exact (Map.pair hu input elect).mono (by unfold cost; dsimp only [A, D, Y, First, Both]; omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Mix
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Assembly.FreezeInput.Retain -/

/-! # Certifying a directed presentation by checking individual bits -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Seating
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj} {a b : Wire}
  {G : Diagram F a b} (p : S.Seating r G)

def Bond (x y : G.End) : Prop :=
  S.Joins r (p.ends x) (p.ends y) ∧ S.Joins r (p.ends y) (p.ends x) ∧
    S.direction r (p.ends x).1 = x.isRight ∧ S.direction r (p.ends y).1 = y.isRight

theorem Bond.swap {p} {x y : G.End} (h : Bond (S := S) (r := r) p x y) : p.Bond y x :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

def Free (x : G.End) : Prop := S.peer r (p.ends x).1 = none ∧ S.direction r (p.ends x).1 = x.isRight

structure Connected : Prop where
  used : ∀ i, S.peer r i ≠ none → 0 < S.width r i
  bond : ∀ e, p.Bond (.inl (.inr e)) (.inr (.inr e))
  input : ∀ i, p.Free (.inl (.inl i))
  output : ∀ i, p.Free (.inr (.inl i))

namespace Connected
variable {p} (h : p.Connected)
include h

private theorem other {q : S.Pin r} {j : S.Span} (he : S.peer r q.1 = some j) :
    S.peer r j = some q.1 ∧ q.2.val < S.width r j ∧ S.direction r q.1 ≠ S.direction r j := by
  obtain ⟨x, rfl⟩ := p.ends.surjective q
  have aux {y : G.End} (b : p.Bond x y) (hn : x.isRight ≠ y.isRight) :
      S.peer r j = some (p.ends x).1 ∧ (p.ends x).2.val < S.width r j ∧
        S.direction r (p.ends x).1 ≠ S.direction r j := by
    rw [b.1.1, Option.some.injEq] at he
    subst j
    rw [b.1.2, b.2.2.1, b.2.2.2]
    exact ⟨b.2.1.1, (p.ends y).2.isLt, hn⟩
  rcases x with (i|e)|(i|e)
  · rw [(h.input i).1] at he
    cases he
  · exact aux (h.bond e) Bool.false_ne_true
  · rw [(h.output i).1] at he
    cases he
  · exact aux (h.bond e).swap Bool.false_ne_true.symm

private theorem size {i j : S.Span} (he : S.peer r i = some j) : S.width r i ≤ S.width r j := by
  by_contra! hn
  exact (lt_irrefl _) (h.other (q := ⟨i, ⟨_, hn⟩⟩) he).2.1

theorem proper : S.Proper r := by
  intro i j he
  have hi := h.used i (by rw [he]; simp)
  obtain ⟨hj, _, hd⟩ := h.other (q := ⟨i, ⟨0, hi⟩⟩) he
  exact ⟨hj, le_antisymm (h.size he) (h.size hj), hd⟩

def presentation : S.Presentation r G :=
  ⟨p, h.proper, fun i => (h.bond i).1, fun i => (h.input i).1, fun i => (h.output i).1⟩

theorem directed : h.presentation.Directed := by
  rintro ((i|e)|(i|e))
  · exact (h.input i).2
  · exact (h.bond e).2.2.1
  · exact (h.output i).2
  · exact (h.bond e).2.2.2

end Connected
end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Seating
end

section
/-! # Comparing the two address lists at one host -/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Alias
open Coloring

abbrev Input (m d d' p : ℕ) : Format :=
  .pair (.vec p (.vec d (.addr m))) (.vec d' (.vec p (.addr m)))

abbrev Output (d d' p : ℕ) : Format :=
  .vec p (.vec d (.vec d' (.vec p .bit)))

def mask {m d d' p : ℕ} (x : (Input m d d' p).obj) : (Output d d' p).obj :=
  fun i j y t => decide (x.1 i j = x.2 y t)

theorem mask_circuit (F : Type) [Field F] (m d d' p : ℕ) :
    Circuit F (Input m d d' p) (Output d d' p) mask ((100 + m + 2 ^ d + 2 ^ d' + 2 ^ p) ^ 100) := by
  let A := Input m d d' p
  let D := Format.vec p (.vec d (.vec d' (.vec p (.pair (.addr m) (.addr m)))))
  let f : A.obj → D.obj := fun x i j y t => (x.1 i j, x.2 y t)
  have wire : Circuit F A D f (A.width + 2 * D.width) := by
    apply Circuit.project (A := A) (D := D) (fun (i, j, y, t, b) =>
      Sum.elim (fun z => Sum.inl (i, j, z)) (fun z => Sum.inr (y, t, z)) b)
    rintro x ⟨i, j, y, t, z|z⟩ <;> rfl
  have eqs := Circuit.map (h := p) _ (fun _ =>
    Circuit.map (h := d) _ (fun _ =>
      Circuit.map (h := d') _ (fun _ =>
        Circuit.map (h := p) _ (fun _ => numeric_eq F m))))
  refine (wire.comp eqs).mono ?_
  simp only [A, D, Input, Format.width_vec, Format.width_pair, Format.width_addr]
  let s := 100 + m + 2 ^ d + 2 ^ d' + 2 ^ p
  have h₁ : 0 ≤ 2 ^ d := Nat.zero_le _
  have h₂ : 0 ≤ 2 ^ d' := Nat.zero_le _
  have h₃ : 0 ≤ 2 ^ p := Nat.zero_le _
  have hs : 100 ≤ s := by dsimp [s]; omega
  have hm : m ≤ s := by dsimp [s]; omega
  have hd : 2 ^ d ≤ s := by dsimp [s]; omega
  have hd' : 2 ^ d' ≤ s := by dsimp [s]; omega
  have hp : 2 ^ p ≤ s := by dsimp [s]; omega
  calc
    _ ≤ s * (s * s) + s * (s * s) + 2 * (s * (s * (s * (s * (s + s))))) + s * (s * (s * (s * (2 * s + s)))) := by
      gcongr; omega
    _ = 2 * s ^ 3 + 7 * s ^ 5 := by ring
    _ ≤ 9 * s ^ 5 := by
      have := Nat.pow_le_pow_right (show 0 < s by omega) (show 3 ≤ 5 by decide)
      omega
    _ ≤ s ^ 6 := by rw [show s ^ 6 = s * s ^ 5 by ring]; gcongr; omega
    _ ≤ s ^ 100 := Nat.pow_le_pow_right (by omega) (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Alias
end

/-! # Ordered reads from the short records of neighboring hosts -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring

private theorem read_budget (n u v l : ℕ) :
    (100 + (n + u + v + l + u * l)) ^ 50 ≤ (100 + n + u + v + l) ^ 100 := by
  rw [show 100 = 2 * 50 from rfl, pow_mul]
  gcongr
  ring_nf
  omega

/-- For each request column, gather the whole neighbor list at the requested block,
then select the requested neighbor. Padding repeats existing rows and is removed
by a fixed projection, so arbitrary repetitions and order are preserved. -/
theorem local_read (F : Type) [Field F] (n a d p l : ℕ) (ha : a ≤ n) :
    Circuit F (.pair (.vec d (.vec n (.addr l))) (.vec a (.vec p (.pair (.addr d) (.addr n)))))
      (.vec a (.vec p (.addr l))) (fun x i j => x.1 (x.2 i j).1 (x.2 i j).2)
      (2 ^ n * (100 + n + 2 ^ d + 2 ^ p + l) ^ 100) := by
  let A := Format.pair (.vec d (.vec n (.addr l))) (.vec a (.vec p (.pair (.addr d) (.addr n))))
  let U := Format.vec d (.addr l)
  let k := n + 2 ^ d + 2 ^ p + l + 2 ^ d * l
  have := Nat.lt_two_pow_self (n := d)
  have := Nat.lt_two_pow_self (n := p)
  have hn : n ≤ k := by unfold k; omega
  have hd : 2 ^ d ≤ k := by unfold k; omega
  have hp : 2 ^ p ≤ k := by unfold k; omega
  have hl : l ≤ k := by unfold k; omega
  have hdn : d + n ≤ k := by unfold k; omega
  have hu : U.width ≤ k := by rw [Format.width_vec, Format.width_addr]; unfold k; omega
  have hrows : 2 ^ a ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) ha
  let up := Fin.castLEEmb hrows
  let down := Function.invFun up
  have cancel (i : B a) : down (up i) = i := Function.leftInverse_invFun up.injective i
  have hA : A.width ≤ 2 ^ n * (100 + k) ^ 2 := by
    simp only [A, Format.width_pair, Format.width_vec, Format.width_addr]
    rw [mul_left_comm (2 ^ d)]
    calc
      _ ≤ 2 ^ n * k + 2 ^ n * (k * k) := by
        have h : 2 ^ d * l ≤ k := by unfold k; omega
        gcongr
      _ ≤ _ := by rw [← mul_add]; gcongr; ring_nf; omega
  have hv (V : Format) (hv : V.width ≤ k) : (Format.vec n V).width ≤ 2 ^ n * (100 + k) ^ 2 := by
    rw [Format.width_vec]
    exact Nat.mul_le_mul_left _ (by nlinarith only [hv])
  have table : Cheap F n k A (.vec n U) (fun x i t => x.1 t i) 3 :=
    Cheap.project F hA (hv U hu) (fun z => .inl (z.2.1, z.1, z.2.2)) (fun _ _ => rfl)
  have each (j : B p) : Cheap F n k A (.vec n (.addr l))
      (fun x i => x.1 (x.2 (down i) j).1 (x.2 (down i) j).2) 13 := by
    have block : Cheap F n k A (Perm n) (fun x i => (x.2 (down i) j).2) 3 :=
      Cheap.project F hA (hv (.addr n) (by simpa))
        (fun z => .inr (down z.1, j, .inr z.2)) (fun _ _ => rfl)
    have near : Cheap F n k A (.vec n (.addr d)) (fun x i => (x.2 (down i) j).1) 3 :=
      Cheap.project F hA (hv (.addr d) (by rw [Format.width_addr]; omega))
        (fun z => .inr (down z.1, j, .inl z.2)) (fun _ _ => rfl)
    have records := (table.pair block).comp (Cheap.lookup F n k U hn hu)
    exact (near.pair records).zip.comp
      (Cheap.map (fun _ => _) (fun _ => Match.read_one F (.addr l) (by omega) (by simpa) hd))
  let Z := Format.vec p (.vec n (.addr l))
  let W := Format.vec a (.vec p (.addr l))
  have hz : Z.width ≤ 2 ^ n * (100 + k) ^ 2 := by
    simp only [Z, Format.width_vec, Format.width_addr, pow_two]
    rw [mul_left_comm (2 ^ p)]
    gcongr <;> omega
  have hw : W.width ≤ 2 ^ n * (100 + k) ^ 2 := by
    simp only [W, Format.width_vec, Format.width_addr, pow_two]
    gcongr <;> omega
  have out : Cheap F n k Z W (fun x i j => x j (up i)) 3 :=
    Cheap.project F hz hw (fun z => (z.2.1, up z.1, z.2.2)) (fun _ _ => rfl)
  have ans := (Cheap.share _ each hp).comp out
  simp only [Function.comp_def, cancel] at ans
  obtain ⟨m, hm, hcost⟩ := ans.mono (d := 50) (by decide)
  refine hm.mono ((show m ≤ 2 ^ n * (100 + k) ^ 50 by omega).trans ?_)
  exact Nat.mul_le_mul_left _ (read_budget n (2 ^ d) (2 ^ p) l)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Reattaching the frozen tables in their original port order -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Packing
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {r : S.format.obj}
    {G : Diagram F x y} (p : S.Presentation r G) (Z : Freeze G)

local notation "J" => Z.border.attach Z.core

def original : (J).V ≃ G.V :=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl Z.frozen)

def joinedPin (i : (J).V) : (J).Port i ≃ S.LocalPin r (p.vertex (original Z i)) :=
  match i with
  | .inl v => p.pin v.val
  | .inr v => p.pin v.val

def joinedSeat : S.Seating r J where
  vertex := (original Z).toEmbedding.trans p.vertex
  pin := p.joinedPin Z
  cover i := by
    obtain ⟨v, hv⟩ := p.cover i
    obtain ⟨u, rfl⟩ := (original Z).surjective v
    exact ⟨u, hv⟩
  sample v t := by rcases v with v|v <;> exact p.sample v.val t
  vacant v hv t := p.vacant v (by
    rintro ⟨i, rfl⟩
    obtain ⟨u, rfl⟩ := (original Z).surjective i
    exact hv ⟨u, rfl⟩) t

private def joinedEnd : (J).End ≃ G.End :=
  ((Equiv.refl _).sumCongr Z.edges).sumCongr ((Equiv.refl _).sumCongr Z.edges)

theorem joined_at (i : (J).End) :
    (p.joinedSeat Z).ends i = p.toSeating.ends (joinedEnd Z i) := by
  rcases i with (_|_|_|_)|(_|_|_|_) <;> rfl

def joined : S.Presentation r J where
  toSeating := p.joinedSeat Z
  proper := p.proper
  input i := by rw [joined_at]; exact p.input i
  output i := by rw [joined_at]; exact p.output i
  internal i := by rw [joined_at, joined_at]; exact p.internal (Z.edges i)

theorem joined_directed (hd : p.Directed) : (p.joined Z).Directed := by
  intro i
  change S.direction r ((p.joinedSeat Z).ends i).1 = _
  rw [joined_at, hd]
  cases i <;> rfl

theorem joined_boundary (i : slots x ⊕ slots y) :
    (p.joined Z).boundary i = p.boundary i := by
  apply Subtype.ext
  cases i <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

section
/-!
# Reading neighboring rows and comparing old host addresses

The comparison bits are computed once per host and reused in every row.
The width of an address therefore contributes independently of the row count.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Inspect
open Coloring

abbrev Packet (m d p a : ℕ) (A : Format) : Format :=
  .pair (.vec p (.addr m)) (.pair (.vec p (.vec d (.addr m))) (.vec a A))

abbrev Input (m d m' d' p a : ℕ) (A : Format) :=
  Fmt.bank m' d' (Packet m d p a A)

abbrev Row (d d' p : ℕ) (A : Format) : Format :=
  .pair (Alias.Output d d' p) (.pair A (.vec d' A))

abbrev Output (d m' d' p a : ℕ) (A : Format) : Format :=
  .vec m' (.vec a (Row d d' p A))

def cost (m d m' d' p a : ℕ) (A : Format) (v N : ℕ) :=
  gatherCost m' d' v N +
  56 * (Input m d m' d' p a A).width +
  32 * (Format.vec m' (.vec d' (Packet m d p a A))).width +
  8 * (Format.vec m' (Alias.Input m d d' p)).width +
  4 * (Format.vec m' (Alias.Output d d' p)).width +
  8 * (Output d m' d' p a A).width +
  4 * (2 ^ m' * (100 + m + 2 ^ d + 2 ^ d' + 2 ^ p) ^ 100)

variable {F : Type} [Field F] {u v N m d m' d' p a : ℕ}
  {A : Format} {L : Set (Table F)} {I : Type*}

def view (x : (Input m d m' d' p a A).obj) : (Output d m' d' p a A).obj :=
  fun i j =>
    (Alias.mask ((x i).2.2.1, fun t => (x ((x i).1 t)).2.1),
     (x i).2.2.2 j, fun t => (x ((x i).1 t)).2.2.2 j)

theorem run (hu : 3 ≤ u) (ht : Access F u L (m' + d') v N)
    (hc : (Packet m d p a A).width ≤ v) (X : I → (Input m d m' d' p a A).obj)
    (hx : ∀ i, Fmt.Reciprocal (Packet m d p a A) (X i)) :
    Computes F u L (Input m d m' d' p a A) (Output d m' d' p a A)
      X (fun i => view (X i)) (fun _ => 1) (cost m d m' d' p a A v N) := by
  let T := Input m d m' d' p a A
  let R := Format.vec m' (.vec d' (Packet m d p a A))
  let U := Format.vec m' (Alias.Input m d d' p)
  let V := Format.vec m' (Alias.Output d d' p)
  let W := Format.pair T R
  let Y := Format.pair V W
  let Z := Output d m' d' p a A
  let select : W.obj → U.obj := fun x i => ((x.1 i).2.2.1, fun t => (x.2 i t).1)
  have pre : Circuit F W U select (W.width + 2 * U.width) := by
    apply Circuit.project (A := W) (D := U) (fun (i, b) =>
      Sum.elim (fun y => .inl (i, .inr (.inr (.inl y))))
        (fun t => .inr (i, t.1, .inl t.2)) b)
    rintro x ⟨i, b|b⟩ <;> rfl
  have cmp := pre.comp (Circuit.map (h := m') _ (fun _ => Alias.mask_circuit F m d d' p))
  let arrange : Y.obj → Z.obj := fun x i j =>
    (x.1 i, (x.2.1 i).2.2.2 j, fun t => (x.2.2 i t).2.2 j)
  have post : Circuit F Y Z arrange (Y.width + 2 * Z.width) := by
    apply Circuit.project (A := Y) (D := Z) (fun (i, j, b) =>
      Sum.elim (fun y => .inl (i, y)) (Sum.elim
        (fun y => .inr (.inl (i, .inr (.inr (.inr (j, y))))))
        (fun t => .inr (.inr (i, t.1, .inr (.inr (j, t.2)))))) b)
    rintro x ⟨i, j, b|b|b⟩ <;> rfl
  have read := (cmp.pair (Circuit.id F W)).comp post
  have keep := Computes.of_map (L := L) (x := X) (Map.circuit hu (Circuit.id F T)) (fun _ => rfl)
  have both := keep.pair hu (gather_neighbors (Packet m d p a A) hu ht hc X hx)
  have h := both.comp (Computes.of_map (Map.circuit hu read)
    (y := fun i => view (X i)) (fun _ => rfl))
  simp only [one_mul] at h
  refine h.mono ?_
  unfold cost
  simp only [W, Y, Format.width_pair, T, R, U, V, Z]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Inspect
end

/-!
# Keeping a full presentation beside a frozen core

The status mask sends mobile vertices to lane zero and frozen
vertices to lane one. The bit order within each span is unchanged.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F]

namespace Pattern
variable {d k e : ℕ} (P : Pattern F d k e) (mobile : Bool) (peerMobile : B d → Bool)

def lane (mobile : Bool) : B 1 := if mobile then 0 else 1

def reseat : Pattern F d 1 e where
  width j s := if j = lane mobile then P.width 0 s else 0
  direction _ s := P.direction 0 s
  peer j s := if j = lane mobile
    then (P.peer 0 s).map (fun a => (a.1, lane (peerMobile a.1), a.2.2)) else none
  value j z := if h : j = lane mobile
    then P.value 0 (fun s i => z s (i.cast (if_pos h).symm)) else 1

end Pattern

namespace Template
variable (D : Template F) (u : ℕ) (scale : ℝ)

abbrev borderCode := Format.pair (.addr D.scheme.cutCode.width) (.addr D.count)

abbrev border : Attachment (D.cut u scale) where
  k := 1
  e := D.scheme.e
  ℓ := D.borderCode.width
  decode i :=
    let k := D.scheme.cutCode.serial.symm (D.borderCode.serial.symm i).1
    (D.scheme.decode k.1).reseat k.2.1 k.2.2
  live i j :=
    let c := D.borderCode.serial.symm i
    decide (0 < D.load c.2 ∧ j = Pattern.lane (D.scheme.cutCode.serial.symm c.1).2.1)
  charge i _ := D.load (D.borderCode.serial.symm i).2
  coreSpan := Function.Embedding.refl _

def enclose (r : D.format.obj) : (D.border u scale).format.obj :=
  (D.remove u scale r, fun v i => D.borderCode.serial ((((D.remove u scale r).1 v).2 i), D.counter r v i))

theorem border_length : (D.border u scale).ℓ = D.scheme.ℓ + 1 + 2 ^ D.scheme.d + D.count := by
  change D.borderCode.width = _
  rw [borderCode, Format.width_pair, Format.width_addr, Format.width_addr]
  exact congrArg (·+D.count) D.scheme.cut_length

end Template
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Widths, peers and table values under the two-lane placement -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.FreezeInput
open Coloring
open scoped Classical
variable {F : Type} [Field F] (D : Template F) (u : ℕ) (scale : ℝ) (r : D.format.obj)
local notation "S" => D.scheme
local notation "A" => D.border u scale
local notation "U" => Attachment.scheme (D.border u scale)
local notation "out" => Attachment.rows (D.border u scale) (D.enclose u scale r)

def dest (v : (S).Vtx) : (U).Vtx := (v.1, v.2.1, Pattern.lane (D.mobile r v.1))
abbrev newSpan (t : (S).Span) : (U).Span := (dest D u scale r t.1, t.2)
def src (v : (U).Vtx) : (S).Vtx := (v.1, v.2.1, 0)

theorem pattern (v : (U).Vtx) :
    (U).pattern out v = ((S).pattern r.1 (src D u scale v)).reseat (D.mobile r v.1) (D.mobile r ∘ D.nav r v.1) := by
  simp only [Scheme.pattern, Attachment.rows, Attachment.scheme, border, enclose, remove, Scheme.remove,
    Equiv.symm_apply_apply, src, nav]

theorem width (v : (U).Vtx) (i : B D.scheme.e) :
    (U).width out (v, i) = if v.2.2 = Pattern.lane (D.mobile r v.1) then (S).width r.1 (src D u scale v, i) else 0 := by
  rw [Scheme.width, pattern]
  rfl

theorem peer (v : (U).Vtx) (i : B D.scheme.e) :
    (U).peer out (v, i) = if v.2.2 = Pattern.lane (D.mobile r v.1)
      then ((S).peer r.1 (src D u scale v, i)).map (newSpan D u scale r) else none := by
  rw [Scheme.peer, pattern]
  unfold Pattern.reseat
  dsimp only
  split
  · simp only [Scheme.peer, Option.map_map]
    rfl
  · rfl

theorem untouched (v : (U).Vtx) (h : v.2.2 ≠ Pattern.lane (D.mobile r v.1))
    (t : (U).LocalPin out v → Bool) : (U).table out v t = 1 := by
  have aux (q : Pattern F D.scheme.d 1 D.scheme.e)
      (he : q = ((S).pattern r.1 (src D u scale v)).reseat (D.mobile r v.1) (D.mobile r ∘ D.nav r v.1))
      (x : ∀ j, Fin (q.width v.2.2 j) → Bool) : q.value v.2.2 x = 1 := by
    subst q; exact dif_neg h
  exact aux _ (pattern D u scale r v) _

variable (h : D.scheme.k = 0)

include h in
omit [Field F] in
theorem slot (v : (S).Vtx) : v.2.2 = 0 := by
  apply Fin.ext
  have hv := v.2.2.isLt
  simp only [h, pow_zero, Fin.val_zero] at *
  omega

include h in
theorem src_dest (v : (S).Vtx) : src D u scale (dest D u scale r v) = v :=
  Prod.ext rfl (Prod.ext rfl (slot D h v).symm)

theorem dest_src (v : (U).Vtx) (hv : v.2.2 = Pattern.lane (D.mobile r v.1)) :
    dest D u scale r (src D u scale v) = v := Prod.ext rfl (Prod.ext rfl hv.symm)

include h in
theorem width_at (t : (S).Span) : (U).width out (newSpan D u scale r t) = (S).width r.1 t := by
  rw [newSpan, width, src_dest _ _ _ _ h]
  simp only [dest, ite_true]

include h in
theorem peer_at (t : (S).Span) :
    (U).peer out (newSpan D u scale r t) = ((S).peer r.1 t).map (newSpan D u scale r) := by
  rw [newSpan, peer, src_dest _ _ _ _ h]
  simp only [dest, ite_true]

include h in
theorem direction_at (t : (S).Span) :
    (U).direction out (newSpan D u scale r t) = (S).direction r.1 t := by
  rw [Scheme.direction, pattern]
  change ((S).pattern r.1 t.1).direction 0 t.2 = _
  rw [Scheme.direction, slot D h t.1]

def pin (v : (S).Vtx) : (S).LocalPin r.1 v ≃ (U).LocalPin out (dest D u scale r v) :=
  Equiv.sigmaCongrRight fun j => finCongr (width_at D u scale r h (v, j)).symm

private theorem preserved {d k e : ℕ} (P : Pattern F d k e) (q : Pattern F d 1 e)
    (j : B k) (hj : j = 0) (b : Bool) (f : B d → Bool) (he : q = P.reseat b f)
    (hw : ∀ i, P.width j i = q.width (Pattern.lane b) i)
    (z : ∀ i, Fin (q.width (Pattern.lane b) i) → Bool) :
    q.value (Pattern.lane b) z = P.value j (fun i t => z i (t.cast (hw i))) := by
  subst q; subst j
  exact dif_pos rfl

theorem table_at (v : (S).Vtx) (t : (U).LocalPin out (dest D u scale r v) → Bool) :
    (U).table out (dest D u scale r v) t = (S).table r.1 v (t ∘ pin D u scale r h v) :=
  preserved _ _ _ (slot D h v) _ _ (pattern D u scale r (dest D u scale r v))
    (fun i => (width_at D u scale r h (v, i)).symm) (fun j k => t ⟨j, k⟩)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.FreezeInput
end

/-!
# Computing both records at the input to a frozen round

Ask for the cut on the first copy and carry the status bits and
original labels on the second. Serializing a short label only
reindexes its positions.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring
open scoped Classical
variable {F : Type} [Field F] (D : Template F)

private theorem serial_bits (A : Format) :
    ∃ e : (Format.addr A.width).pins → A.pins,
      ∀ x i, (Format.addr A.width).code (A.serial x) i = A.code x (e i) := by
  refine ⟨@Fintype.equivOfCardEq _ _ (slotsFintype _) A.finite
    ((card_slots _).trans (wd_word _)), fun x i => ?_⟩
  rw [Format.serial, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

private abbrev RequestCut := D.scheme.cutInput.pair D.format
private abbrev CutReply := D.scheme.cut.format.pair D.format

private def requestCut (s : D.format.obj) : D.RequestCut.obj := ((s.1, D.mobile s), s)

private theorem ask_cut :
    Circuit F D.format D.RequestCut D.requestCut (D.format.width + 34 * D.RequestCut.width) := by
  have h : Install.Depends (D.RequestCut.code ∘ D.requestCut ∘ D.format.code.symm) 1 := by
    have pin (i : D.RequestCut.pins) (j : D.format.pins) (f : Bool → Bool)
        (he : ∀ t, D.RequestCut.code (D.requestCut t) i = f (D.format.code t j)) :
        ∃ s : Finset D.format.pins, s.card ≤ 1 ∧ ∀ x y, (∀ l ∈ s, x l = y l) →
          (D.RequestCut.code ∘ D.requestCut ∘ D.format.code.symm) x i =
          (D.RequestCut.code ∘ D.requestCut ∘ D.format.code.symm) y i := by
      refine ⟨{j}, by simp, fun x y h => ?_⟩
      simp only [Function.comp_apply, he, Equiv.apply_symm_apply, h j (by simp)]
    rintro ((i|⟨v, b⟩)|i)
    · exact pin _ (.inl i) id (fun _ => rfl)
    · exact pin _ (.inr (v, .inl (.inr b))) Bool.not (fun _ => rfl)
    · exact pin _ i id (fun _ => rfl)
  exact h.bnet F

variable (u : ℕ) (scale : ℝ)

private def emitCut (s : D.CutReply.obj) : (D.border u scale).format.obj :=
  ((s.1, fun v => ((s.2.2 v).1, D.flags s.2 v, fun j =>
    D.cutCounter.serial (D.frozen s.2 v, D.counter s.2 v j))),
    fun v j => D.borderCode.serial ((s.1 v).2 j, D.counter s.2 v j))

private theorem emit_cut :
    Circuit F D.CutReply (D.border u scale).format (D.emitCut u scale)
      (D.CutReply.width + 2 * (D.border u scale).format.width) := by
  obtain ⟨k, hk⟩ := serial_bits D.cutCounter
  obtain ⟨l, hl⟩ := serial_bits D.borderCode
  let counter (v : B D.scheme.m) (j : B D.scheme.h) : D.cutCounter.pins → D.CutReply.pins
    | .inl b => .inr (.inr (v, .inl (.inr b)))
    | .inr b => .inr (.inr (v, .inr (.inr (j, b))))
  let border (v : B D.scheme.m) (j : B D.scheme.h) : D.borderCode.pins → D.CutReply.pins
    | .inl b => .inl (v, .inr (j, b))
    | .inr b => .inr (.inr (v, .inr (.inr (j, b))))
  let pin : (D.border u scale).format.pins → D.CutReply.pins
    | .inl (.inl i) => .inl i
    | .inl (.inr (v, .inl i)) => .inr (.inr (v, .inl i))
    | .inl (.inr (v, .inr (.inl i))) => .inr (.inr (v, .inr (.inl i)))
    | .inl (.inr (v, .inr (.inr (j, i)))) => counter v j (k i)
    | .inr (v, j, i) => border v j (l i)
  refine Circuit.project pin ?_
  rintro s ((i | ⟨v, i|i|⟨j, i⟩⟩) | ⟨v, j, i⟩)
  · rfl
  · rfl
  · rfl
  · refine (hk (D.frozen s.2 v, D.counter s.2 v j) i).trans ?_
    change _ = D.CutReply.code s (counter v j (k i))
    cases k i <;> rfl
  · refine (hl ((s.1 v).2 j, D.counter s.2 v j) i).trans ?_
    change _ = D.CutReply.code s (border v j (l i))
    cases l i <;> rfl

def encloseCost := D.scheme.cutCost + 200 * (D.format.width + D.scheme.cutInput.width +
  D.scheme.cut.format.width + (D.border u scale).format.width)

theorem enclose_net {w : ℕ} {L : Set (Table F)} (hw : 3 ≤ w) :
    Map F w L D.format (D.border u scale).format (D.enclose u scale) (D.encloseCost u scale) := by
  have cut := (D.scheme.map_remove (L := L) hw).par (Map.circuit hw (Circuit.id F D.format))
  have network := ((Map.circuit hw D.ask_cut).comp cut).comp (Map.circuit hw (D.emit_cut u scale))
  refine network.mono ?_
  unfold encloseCost RequestCut CutReply
  rw [Format.width_pair D.scheme.cutInput D.format, Format.width_pair D.scheme.cut.format D.format]
  omega

local notation "m" => D.scheme.m
local notation "p" => (2 ^ D.scheme.d)
local notation "ℓ" => D.scheme.ℓ
local notation "h" => D.scheme.h

private theorem enclose_price :
    D.encloseCost u scale =
      2 ^ m * (848 * (p * m) + 800 * p + 1040 + 12 * (100 + (m + p)) ^ 12) +
      2 ^ (m + h) * (1048 * ℓ + 600 * D.count + 608 * p + 808) := by
  have hc : (D.cut u scale).count = 1 + D.count := by
    change D.cutCounter.width = _
    rw [cutCounter, Format.width_pair, Format.width_bit, Format.width_addr]
  have hi : D.scheme.cutInput.width = 2 ^ m * (p * m + 2 ^ h * ℓ) + 2 ^ m := by
    rw [Scheme.cutInput, Format.width_pair, Scheme.format, Fmt.width_rows, Format.width_addr,
      Format.width_vec, Format.width_bit, mul_one]
  have hr : D.scheme.cut.format.width = 2 ^ m * (p * m + 2 ^ h * (ℓ + 1 + p)) := by
    rw [Scheme.format, Fmt.width_rows, Format.width_addr, Scheme.cut_length]
  have ho : (D.border u scale).format.width =
      2 ^ m * (p * (m + 2) + 2 + 2 ^ h * ((ℓ + 1 + p) + (1 + D.count))) + 2 ^ m * (2 ^ h * (ℓ + 1 + p + D.count)) := by
    rw [Attachment.width, border_length, Template.width, hc]
    change 2 ^ m * (p * (m + 2) + 2 + 2 ^ h * (D.scheme.cut.ℓ + (1 + D.count))) + _ = _
    rw [Scheme.cut_length]
  rw [encloseCost, Scheme.cutCost, hi, hr, ho, D.width, pow_add]
  generalize (100 + (m + p)) ^ 12 = w
  ring

/-- The charge repeated in every cell is independent of the host address. -/
theorem enclose_bound {s : ℕ} (hs : 10000 + p + ℓ + D.count ≤ s) :
    D.encloseCost u scale ≤ 2 ^ m * (s + m) ^ 13 + 2 ^ (m + h) * s ^ 2 := by
  rw [enclose_price]
  generalize p = n at *
  have hs' : 10000 ≤ s := by omega
  let t := s + m
  have hn : n ≤ t := by unfold t; omega
  have hm : m ≤ t := Nat.le_add_left ..
  have ht : 10000 ≤ t := hs'.trans (Nat.le_add_right ..)
  have hpow : (100 + (m + n)) ^ 12 ≤ t ^ 12 := Nat.pow_le_pow_left (by unfold t; omega) _
  have hprod : n * m ≤ t ^ 12 := by
    refine (Nat.mul_le_mul hn hm).trans ?_
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have ht' : t ≤ t ^ 12 := Nat.le_self_pow (by decide) t
  have h₁ : 848 * (n * m) + 800 * n + 1040 + 12 * (100 + (m + n)) ^ 12 ≤ t ^ 13 := calc
    _ ≤ t ^ 12 * 3000 := by omega
    _ ≤ t ^ 12 * t := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (pow_succ ..).symm
  have h₂ : 1048 * ℓ + 600 * D.count + 608 * n + 808 ≤ s ^ 2 := calc
    _ ≤ s * 4000 := by omega
    _ ≤ s * s := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (pow_two _).symm
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! # Presenting the attached diagram on two station lanes -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.FreezeInput
open Coloring
open scoped Classical
variable {F : Type} [Field F] (D : Template F) (u : ℕ) (scale : ℝ) (r : D.format.obj)
local notation "S" => D.scheme
local notation "A" => D.border u scale
local notation "U" => Attachment.scheme (D.border u scale)
local notation "out" => Attachment.rows (D.border u scale) (D.enclose u scale r)
variable (h : D.scheme.k = 0) {x y : Wire} {G : Diagram F x y}
    (p : D.scheme.Presentation r.1 G)

local notation "toLane" => dest D u scale r
local notation "toSpan" => newSpan D u scale r

def position : (S).Vtx ↪ (U).Vtx :=
  ⟨toLane, (show Function.LeftInverse (src D u scale) toLane from src_dest D u scale r h).injective⟩

def seat : (U).Seating out G where
  vertex := p.vertex.trans (position D u scale r h)
  pin i := (p.pin i).trans (pin D u scale r h (p.vertex i))
  sample v t := (table_at D u scale r h _ t).trans (p.sample _ _)
  cover := by
    rintro ⟨⟨v, j⟩, k⟩
    have hw := k.pos
    rw [width] at hw
    split at hw
    · rename_i hv
      obtain ⟨a, ha⟩ := p.cover ⟨(src D u scale v, j), ⟨0, hw⟩⟩
      exact ⟨a, (congrArg toLane ha).trans (dest_src D u scale r v hv)⟩
    · exact (lt_irrefl _ hw).elim
  vacant v hv t := by
    by_cases e : v.2.2 = Pattern.lane (D.mobile r v.1)
    · obtain ⟨w, rfl⟩ : v ∈ Set.range toLane := ⟨_, dest_src _ _ _ _ v e⟩
      apply (table_at D u scale r h w t).trans
      exact p.vacant w (fun ⟨i, he⟩ => hv ⟨i, congrArg toLane he⟩) _
    · exact untouched D u scale r v e t

local notation "q" => seat D u scale r h p

def put (j : (S).Pin r.1) : (U).Pin out := ⟨toSpan j.1, j.2.cast (width_at D u scale r h j.1).symm⟩

theorem ends (i : G.End) : (q).ends i = put D u scale r h (p.toSeating.ends i) := by
  obtain ⟨⟨v, j⟩, rfl⟩ := G.portEquiv.surjective i
  rw [Scheme.Seating.ends_at, Scheme.Seating.ends_at]
  rfl

include h p in
theorem proper : (U).Proper out := by
  rintro ⟨v, i⟩ t ht
  rw [peer] at ht
  split at ht
  swap
  · contradiction
  rename_i he
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp ht
  have hv : (v, i) = toSpan (src D u scale v, i) := Prod.ext (dest_src D u scale r v he).symm rfl
  obtain ⟨hb, hw, hd⟩ := p.proper _ _ hk
  rw [hv, peer_at _ _ _ _ h, hb, Option.map_some, width_at _ _ _ _ h, width_at _ _ _ _ h,
    direction_at _ _ _ _ h, direction_at _ _ _ _ h]
  exact ⟨rfl, hw, hd⟩

def present : (U).Presentation out G where
  toSeating := q
  proper := proper D u scale r h p
  internal i := by
    rw [ends, ends]
    refine ⟨?_, (p.internal i).2⟩
    rw [put, peer_at _ _ _ _ h, (p.internal i).1]
    rfl
  input i := by rw [ends, put, peer_at _ _ _ _ h, p.input]; rfl
  output i := by rw [ends, put, peer_at _ _ _ _ h, p.output]; rfl

theorem directed (hd : p.Directed) : (present D u scale r h p).Directed := by
  intro i
  change (U).direction out ((q).ends i).1 = _
  rw [ends, put, direction_at _ _ _ _ h, hd]

theorem boundary (i : slots x ⊕ slots y) :
    ((present D u scale r h p).boundary i).val = put D u scale r h (p.boundary i).val := by
  cases i
  · exact ends D u scale r h p _
  · exact ends D u scale r h p _

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.FreezeInput
end

/-!
# The two presentations of a concentrated term

The mobile part retains the order of each unit packet. The full
presentation restores the frozen tables and their tethers.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Shows
open Coloring Packing Rounds
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {u : ℕ}
    {D : Template F} {r : D.format.obj} {Q : LocalTerm F x y D.scheme.h u}
    (s : D.Shows r Q) (h : D.scheme.k = 0) (hu : 0 < u) (L : Fringe Q.freeze.x Q.freeze.y Q.freeze.Fixed)
    (hL : L.tensor = Q.freeze.border.tensor) (hc : L.charge = fun i => Q.charge i.val)
local notation "G" => Q.frame.hostOf hu L hL s.packets
local notation "A" => D.border u L.scale
local notation "rows" => D.enclose u L.scale r
local notation "old" => Scheme.Presentation.original Q.freeze

abbrev attached := FreezeInput.present D u L.scale r h (s.pres.joined Q.freeze)

theorem vertex_at (v : Q.freeze.Core ⊕ Q.freeze.Fixed) :
    (s.attached h L).vertex v = FreezeInput.dest D u L.scale r (s.pres.vertex (old v)) := rfl

theorem mobile_lane (v : Q.freeze.Core) : Pattern.lane (D.mobile r (s.pres.vertex v.val).1) = 0 :=
  if_pos ((s.kept _).mpr v.property)

theorem frozen_lane (v : Q.freeze.Fixed) : Pattern.lane (D.mobile r (s.pres.vertex v.val).1) = 1 :=
  if_neg (fun h => (s.kept _).mp h v.property)

private theorem active (v : (A).scheme.Vtx) :
    (A).live ((rows).2 v.1 v.2.1) v.2.2 = true ↔
      0 < D.load (D.counter r v.1 v.2.1) ∧ v.2.2 = Pattern.lane (D.mobile r v.1) := by
  simp only [border, enclose, remove, Scheme.remove, Equiv.symm_apply_apply, decide_eq_true_eq]

include hu in
private theorem occupied_lane (v : (A).scheme.Vtx) :
    (A).live ((rows).2 v.1 v.2.1) v.2.2 = true ↔ v ∈ Set.range (s.attached h L).vertex := by
  rw [active, s.occupied hu]
  constructor
  · rintro ⟨⟨j, hj⟩, he⟩
    obtain ⟨i, rfl⟩ := (old).surjective j
    refine ⟨i, ?_⟩
    rw [s.vertex_at, hj]
    exact Prod.ext rfl (Prod.ext rfl he.symm)
  · rintro ⟨i, rfl⟩
    rw [s.vertex_at]
    refine ⟨⟨old i, ?_⟩, rfl⟩
    rw [s.vertex]
    rfl

def encloses : (A).Encloses rows G Q.freeze.border where
  full := rfl
  tether := hL
  core := s.encode hu L hL hc
  pres := s.attached h L
  directed := FreezeInput.directed D u L.scale r h (s.pres.joined Q.freeze)
    (s.pres.joined_directed Q.freeze s.directed)
  occupied := s.occupied_lane h hu L
  slot _ := 1
  positive _ := by exact (by decide : (1 : B 1) ≠ 0)
  internal v := by
    change FreezeInput.dest D u L.scale r (s.pres.vertex v.val) = _
    unfold FreezeInput.dest
    rw [s.mobile_lane v, s.vertex]
    rfl
  frozen v := by
    change FreezeInput.dest D u L.scale r (s.pres.vertex v.val) = _
    unfold FreezeInput.dest
    rw [s.frozen_lane v, s.vertex]
    rfl
  charge v := by
    have hm := s.weight_at v.val
    simp only [border, enclose, Equiv.symm_apply_apply]
    exact hm.trans (congrFun hc v).symm
  ordered v j := ⟨rfl, rfl⟩

theorem attached_boundary (i : slots x ⊕ slots y) :
    ((s.attached h L).boundary i).val =
      FreezeInput.put D u L.scale r h (s.pres.boundary i).val := by
  rw [attached, FreezeInput.boundary, s.pres.joined_boundary]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Shows
end

/-! # The retained exterior payload needs no further permutation -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Shows
open Coloring Packing Rounds

variable {F : Type} [Field F] {x y : Wire} {u : ℕ}
    {D : Template F} {r : D.format.obj} {Q : LocalTerm F x y D.scheme.h u}
    (s : D.Shows r Q) (h : D.scheme.k = 0) (L : Fringe Q.freeze.x Q.freeze.y Q.freeze.Fixed)

theorem outer_lane (i : slots x ⊕ slots y) : ((s.attached h L).boundary i).val.1.1.2.2 = (1 : B 1) := by
  have he : (s.pres.boundary i).val.1.1 = s.pres.vertex (portEnd Q.diagram i) := by
    cases i <;> exact s.pres.end_station _
  rw [s.attached_boundary]
  change Pattern.lane (D.mobile r (s.pres.boundary i).val.1.1.1) = _
  rw [he]
  exact s.frozen_lane ⟨_, Q.freeze.exterior i⟩

theorem retag : s.pres.Retag (s.attached h L) where
  m := rfl
  owner i := by unfold Scheme.owner; rw [attached_boundary]; rfl
  block i := by rw [attached_boundary]; rfl
  span i := by rw [attached_boundary]; rfl
  offset i := by rw [attached_boundary]; rfl
  left i j := (FreezeInput.slot D h _).trans (FreezeInput.slot D h _).symm
  right i j := (s.outer_lane h L i).trans (s.outer_lane h L j).symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Shows
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.ShortNet -/

/-! # Uniqueness of the moved span corresponding to a given old span -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing BatchDescent
open scoped Classical

variable {F T : Type} [Field F] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}

namespace Scheme.Posting
variable {S : Scheme F} {w : S.format.obj} (p : S.Posting w G)

theorem end_zero (j : G.diagram.End) : (p.toSeating.ends j).1.1.2.2 = 0 := by
  obtain ⟨⟨v, i⟩, rfl⟩ := G.diagram.portEquiv.surjective j
  rw [p.toSeating.ends_at]
  exact congrArg (fun x => x.2.2) (p.vertex_eq v)

theorem boundary_zero (j : slots x ⊕ slots y) : (p.toPresentation.boundary j).val.1.1.2.2 = 0 := by
  cases j <;> exact p.end_zero _

end Scheme.Posting

namespace Attachment.Relocation.Moves
variable [Fintype T] {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}
  (h : R.Moves q p slot) {M : Trail.Move D.scheme Y.scheme m}
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation)

local notation "U" => A.transport Y k
local notation "Sp" => Scheme.Span (scheme U)
local notation "src" => q.core.post.toPresentation.boundary
local notation "dst" => p.post.toPresentation.boundary

include h move in
private theorem previous_cases {j : Sp} {w : A.scheme.Span} (he : R.previous r M j = some w) :
    (∃ i, j = (U).fromCore (dst i).val.1 ∧ w = A.fromCore (src i).val.1) ∨
    (∃ t l, j = (frozen p slot t, A.outer Y l) ∧ w = (q.pres.vertex (.inr t), l)) := by
  rcases j with ⟨⟨v, c, d⟩, z⟩
  by_cases hd : d = 0
  · subst d
    simp only [previous, ↓reduceIte] at he
    by_cases hz : z ∈ Set.range (A.inner Y)
    · obtain ⟨l, rfl⟩ := hz
      rw [(A.inner Y).injective.extend_apply] at he
      let x : Y.scheme.Span := ((v, c, 0), l)
      have hx : (M.read x).isSome := by
        by_contra! hn
        have he' : (M.previous x).map A.fromCore = some w := he
        cases hm : M.read x <;> simp [Trail.Move.previous, hm] at he' hn
      obtain ⟨i, hi⟩ := move.active _ hx
      change (M.previous x).map A.fromCore = some w at he
      rw [← hi, (move.mapped i).1] at he
      exact .inl ⟨i, congrArg (U).fromCore hi.symm, (Option.some.inj he).symm⟩
    · rw [Function.extend_apply' _ _ _ hz] at he
      cases he
  · simp only [previous, if_neg hd] at he
    by_cases hz : z ∈ Set.range (A.outer Y)
    · obtain ⟨l, rfl⟩ := hz
      rw [(A.outer Y).injective.extend_apply] at he
      obtain ⟨i, hi, hw⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨t, rfl⟩ := R.active q _ _ hi
      exact .inr ⟨t, l, Prod.ext ((R.kept_iff q p slot h _ t).mp hi) rfl, hw.symm⟩
    · rw [Function.extend_apply' _ _ _ hz] at he
      cases he

private theorem separate (t : T) (l : B A.e) (x : D.scheme.Span) :
    (q.pres.vertex (.inr t), l) ≠ A.fromCore x := by
  rw [q.frozen]
  exact fun he => q.positive t (congrArg (fun y => y.1.2.2) he)

include h move in
theorem previous_inner (i : slots x ⊕ slots y) (j : Sp) :
    R.previous r M j = some (A.fromCore (src i).val.1) ↔ j = (U).fromCore (dst i).val.1 := by
  constructor
  · intro he
    rcases h.previous_cases move he with ⟨u, rfl, hu⟩ | ⟨t, l, _, ht⟩
    · have hs : (src i).val.1 = (src u).val.1 := by
        have h₁ := congrArg (fun t => t.1.1) hu
        have h₂ := congrArg (fun t => t.1.2.1) hu
        have h₃ := (q.core.post.boundary_zero i).trans (q.core.post.boundary_zero u).symm
        exact Prod.ext (Prod.ext h₁ (Prod.ext h₂ h₃)) (A.coreSpan.injective (congrArg Prod.snd hu))
      exact congrArg (U).fromCore (move.same hs).symm
    · exact (separate t l _ ht.symm).elim
  · rintro rfl
    rw [R.previous_core _ _ _ (p.post.boundary_zero i), (move.mapped i).1]
    rfl

include h move in
theorem previous_outer (t : T) (l : B A.e) (j : Sp) :
    R.previous r M j = some (q.pres.vertex (.inr t), l) ↔ j = (frozen p slot t, A.outer Y l) := by
  constructor
  · intro he
    rcases h.previous_cases move he with ⟨i, _, hi⟩ | ⟨w, z, rfl, eqw⟩
    · exact (separate t l _ hi).elim
    · obtain ⟨hv, rfl⟩ := Prod.mk.inj eqw
      rw [Sum.inr.inj (q.pres.vertex.injective hv)]
  · rintro rfl
    rw [R.previous_frozen r M (frozen p slot t) l (h.positive t), h.kept_at]
    rfl

end Attachment.Relocation.Moves
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Reading the old peer through canonical neighboring stations -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring Packing BatchDescent
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}

namespace Relocation
variable {live : B Y.scheme.m → B Y.scheme.h → Bool} {M : Trail.Move D.scheme Y.scheme m}
local notation "U" => A.transport Y k
local notation "W" => scheme U
local notation "edges" => R.links r s M
local notation "out" => rows U (R.write r s live edges)

theorem peer_pin (j : (W).Pin out) :
    (W).peer out j.1 = (edges j.1).2.map (resolve s j.1.1) := by
  rw [peer_at, if_pos (Nat.zero_lt_of_lt j.2.isLt)]

def Hops (s : Y.format.obj) (j l : (W).Span) : Prop := ∃ i, resolve s j.1 i = l

private theorem hops (full : Y.full = true) (c t : H.V × Cell Y.scheme.h) (ht : t.1 ∈ H.N c.1)
    (eq : c.2 = t.2) {j l : (W).Span}
    (hj : (j.1.1, j.1.2.1) = (p.post.host c.1, p.post.block c.2))
    (hl : (l.1.1, l.1.2.1) = (p.post.host t.1, p.post.block t.2)) : Hops s j l := by
  have hn : t.1 ∈ Y.adj H c.1 := by simpa only [Template.adj, full, ↓reduceIte] using ht
  obtain ⟨n, he, _⟩ := (p.edge _ _).mp hn
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hj
  obtain ⟨h₃, h₄⟩ := Prod.mk.inj hl
  refine ⟨(n, l.1.2.2, l.2), ?_⟩
  simp only [resolve, h₁, h₂, eq, he, ← h₃, ← h₄, Prod.mk.eta]

namespace Moves
variable (h : R.Moves q p slot) (ok : WriteActive p live)
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation)

local notation "seated" => h.seating ok edges
local notation "new" => Scheme.Seating.ends seated
local notation "old" => q.pres.toSeating.ends

include move in
theorem old_outer (i : Border.Ends a b x y) (j : (W).Span) :
    R.previous r M j = some (old (Z.outerEnd G.diagram i)).1 ↔ j = (new (Z.outerEnd H.diagram i)).1 := by
  rw [(h.outer_end ok edges i).1]
  have hw := q.outer_end i
  conv_lhs => rhs; arg 1; rw [← Prod.mk.eta (p := (old (Z.outerEnd G.diagram i)).1), hw]
  exact h.previous_outer move _ _ _

include move in
theorem old_inner (i : slots x ⊕ slots y) (j : (W).Span) :
    R.previous r M j = some (old (Z.coreEnd G.diagram (boundaryEnd G.diagram i))).1 ↔
      j = (new (Z.coreEnd H.diagram (boundaryEnd H.diagram i))).1 := by
  rw [(q.core_end _).1, (h.core_end ok edges _).1]
  have hh := h.previous_inner move i j
  cases i <;> exact hh

theorem tether_hops (full : Y.full = true) (i : slots x ⊕ slots y) :
    let c := (new (Z.coreEnd H.diagram (boundaryEnd H.diagram i))).1
    let t := (new (Z.outerEnd H.diagram (Border.other i))).1
    Hops s c t ∧ Hops s t c := by
  intro c t
  let v := H.units.place (portEnd H.diagram i)
  let w := H.park (L.tensor i)
  have hv : (c.1.1, c.1.2.1) = (p.post.host v.1, p.post.block v.2) := by
    have ht (j : H.diagram.End) : (p.post.toSeating.ends j).1.1 = p.post.vertex (H.diagram.station j) := by
      obtain ⟨⟨u, z⟩, rfl⟩ := H.diagram.portEquiv.surjective j
      rw [p.post.toSeating.ends_at, H.diagram.station_port]
      rfl
    unfold c
    rw [(h.core_end ok edges _).1]
    simp only [fromCore, ht, station_boundary, p.post.vertex_eq]
    rfl
  have hw : (t.1.1, t.1.2.1) = (p.post.host w.1, p.post.block w.2) := by
    unfold t
    rw [(h.outer_end ok edges _).1, Z.owner_other, ← q.tether]
    rfl
  obtain ⟨_, he, hn⟩ := H.tether i
  exact ⟨hops full v w hn he hv hw, hops full w v (H.ns _ _ hn) he.symm hw hv⟩

end Moves
end Relocation
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Internal connections are read directly from the new core -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation.Moves
open Coloring Packing BatchDescent
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}
  (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) {M : Trail.Move D.scheme Y.scheme m}
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation)

local notation "U" => A.transport Y k
local notation "W" => scheme U
local notation "edges" => R.links r s M
local notation "out" => rows U (R.write r s live edges)
local notation "seated" => h.seating ok edges
local notation "new" => Scheme.Seating.ends seated
local notation "orig" => p.post.toSeating.ends

include move in
private theorem forward {i j : H.diagram.End}
    (hp : Y.scheme.Joins s.1 (orig i) (orig j)) :
    (W).Joins out (new (Z.coreEnd H.diagram i)) (new (Z.coreEnd H.diagram j)) ∧
      (W).direction out (new (Z.coreEnd H.diagram i)).1 = Y.scheme.direction s.1 (orig i).1 := by
  have hn : M.previous (orig i).1 = none := by
    cases he : M.read (orig i).1 with
    | none => rw [Trail.Move.previous, he]; rfl
    | some x =>
      obtain ⟨t, ht⟩ := move.active _ (show (M.read (orig i).1).isSome = true by rw [he]; rfl)
      have hh := (p.post.toPresentation.boundary t).property
      rw [ht, hp.1] at hh
      cases hh
  obtain ⟨hd, he⟩ := R.native r s M _ (p.post.end_zero i) hn
  have hi := h.core_end ok edges i
  have hj := h.core_end ok edges j
  refine ⟨⟨?_, hi.2.trans (hp.2.trans hj.2.symm)⟩, ?_⟩
  · rw [peer_pin, hi.1, hj.1, he, hp.1]
    rfl
  · rw [R.direction_at, hi.1]
    exact hd

include move in
theorem core_bond (j : H.diagram.E) :
    (seated).Bond (.inl (.inr (.inl j))) (.inr (.inr (.inl j))) := by
  have hp := p.post.internal j
  have a := h.forward ok move hp
  have b := h.forward ok move (hp.symm p.post.proper)
  have hd (t : Bool) : Y.scheme.direction s.1 (orig (cond t (.inr (.inr j)) (.inl (.inr j)))).1 = t := by
    obtain ⟨⟨i, l⟩, rfl⟩ := H.units.bits.symm.surjective j
    change Y.scheme.direction s.1 (orig (Scheme.endBit H i t l)).1 = t
    rw [(p.post.ordered i t l).1, p.post.dir]
  exact ⟨a.1, b.1, a.2.trans (hd false), b.2.trans (hd true)⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation.Moves
end

/-!
# A compact code for transported attachment labels

The station mask determines where to read each old selector. Only
occupied frozen seats need space for selectors. The core selector,
station numbers, and link fields remain unchanged.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment

open Coloring Packing
open scoped Classical

variable {k N ℓ : ℕ}

private def seats (s : Finset (B k)) (h : s.card ≤ N) : s ↪ Fin N :=
  s.equivFin.toEmbedding.trans (Fin.castLEEmb h)

private def save (N : ℕ) (s : Finset (B k)) (f : B k → B ℓ) : Fin N → B ℓ :=
  if h : s.card ≤ N then Function.extend (seats s h) (fun i => f i.val) (fun _ => 0) else fun _ => 0

private def loadSeats (s : Finset (B k)) (f : Fin N → B ℓ) (i : B k) : B ℓ :=
  if h : s.card ≤ N ∧ i ∈ s then f (seats s h.1 ⟨i, h.2⟩) else 0

private theorem load_save (s : Finset (B k)) (f : B k → B ℓ) (h : s.card ≤ N)
    (hz : ∀ i ∉ s, f i = 0) (i : B k) : loadSeats s (save N s f) i = f i := by
  by_cases hi : i ∈ s
  · simp only [loadSeats, dif_pos (And.intro h hi), save, dif_pos h]
    exact (seats s h).injective.extend_apply _ _ _
  · simp [loadSeats, hi, hz i hi]

variable {F : Type} {D : Template F} (A : Attachment D) (Y : Template F) (k N : ℕ)

abbrev shortRecord :=
  Format.pair (.addr Y.scheme.ℓ) (.pair (Fmt.pi (fun _ : Fin N => Format.addr A.ℓ))
    (.vec k (.pair (.pair .bit (.addr A.k)) (.vec (A.spanBits Y) (A.contact Y k)))))

theorem short_width :
    (A.shortRecord Y k N).width = Y.scheme.ℓ + N * A.ℓ +
      2 ^ k * (1 + A.k + 2 ^ (A.spanBits Y) * (2 + Y.scheme.d + k + A.spanBits Y)) := by
  simp only [shortRecord, contact, endpoint, Format.width_pair, Format.width_addr,
    Format.width_vec, Fmt.width_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Format.width_bit]
  ring

private def storeRow (r : (A.record Y k).obj) : (A.shortRecord Y k N).obj :=
  (r.1, save N (occupiedSeats fun j => (r.2 j).1.1) (fun j => (r.2 j).1.2.1),
   fun j => (((r.2 j).1.1, (r.2 j).1.2.2), (r.2 j).2))

private def readRow (r : (A.shortRecord Y k N).obj) : (A.record Y k).obj :=
  (r.1, fun j => (((r.2.2 j).1.1, loadSeats (occupiedSeats fun j => (r.2.2 j).1.1) r.2.1 j,
    (r.2.2 j).1.2), (r.2.2 j).2))

def fitsRow (r : (A.record Y k).obj) : Prop :=
  let s := occupiedSeats fun j => (r.2 j).1.1
  s.card ≤ N ∧ ∀ j ∉ s, (r.2 j).1.2.1 = 0

private theorem read_store (r : (A.record Y k).obj) (h : A.fitsRow Y k N r) :
    A.readRow Y k N (A.storeRow Y k N r) = r := by
  refine Prod.ext rfl (funext fun j => Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl)
  exact load_save _ _ h.1 h.2 j

def writeShort :=
  (A.shortRecord Y k N).serial ∘ A.storeRow Y k N ∘ (A.record Y k).serial.symm

def readShort :=
  (A.record Y k).serial ∘ A.readRow Y k N ∘ (A.shortRecord Y k N).serial.symm

variable [Field F]

abbrev shrink : Attachment Y := (A.transport Y k).recode (A.shortRecord Y k N).width (A.readShort Y k N)

def shorten (r : (A.transport Y k).format.obj) : (A.shrink Y k N).format.obj :=
  (r.1, fun i j => A.writeShort Y k N (r.2 i j))

def Sparse (r : (A.transport Y k).format.obj) : Prop :=
  ∀ i j, A.fitsRow Y k N ((A.record Y k).serial.symm (r.2 i j))

variable {A Y k N} {r : (A.transport Y k).format.obj}

theorem Sparse.restore (h : A.Sparse Y k N r) :
    r.2 = fun i j => A.readShort Y k N ((A.shorten Y k N r).2 i j) := by
  funext i j
  simp only [shorten, readShort, writeShort, Function.comp_apply, Equiv.symm_apply_apply,
    read_store _ _ _ _ _ (h i j), Equiv.apply_symm_apply]

variable {T : Type} [Fintype T] {x y a b : Wire} {u : ℕ} {L : Fringe x y T}
  {G : HostNet F L Y.scheme.h u} {Z : Border F T a b x y}

def Encloses.shrink (q : (A.transport Y k).Encloses r G Z) (h : A.Sparse Y k N r) :
    (A.shrink Y k N).Encloses (A.shorten Y k N r) G Z := q.recode h.restore

@[simp] theorem Encloses.shrink_core (q : (A.transport Y k).Encloses r G Z) (h : A.Sparse Y k N r) :
    (q.shrink h).core = q.core := q.recode_core h.restore

@[simp] theorem Encloses.shrink_vertex (q : (A.transport Y k).Encloses r G Z) (h : A.Sparse Y k N r) :
    (q.shrink h).pres.vertex = q.pres.vertex := q.recode_vertex h.restore

@[simp] theorem Encloses.shrink_slot (q : (A.transport Y k).Encloses r G Z) (h : A.Sparse Y k N r) :
    (q.shrink h).slot = q.slot := q.recode_slot h.restore

theorem Relocation.sparse (R : A.Relocation Y k) {src : A.format.obj} {s : Y.format.obj}
    {live : B Y.scheme.m → B Y.scheme.h → Bool} {links : A.Links Y k}
    (q : (A.transport Y k).Encloses (R.write src s live links) G Z)
    {δ : ℝ} (hd : 0 < δ) (charge : ∀ t, δ ≤ L.scale * L.charge t)
    (bound : ∀ v i, G.load v i ≤ (N : ℝ) * δ) :
    A.Sparse Y k N (R.write src s live links) := by
  intro i j
  refine ⟨q.slot_count hd charge bound i j, ?_⟩
  simp only [write, Equiv.symm_apply_apply, localRecord]
  intro t ht
  change (R.origin src live (i, j, t)).2.1 = 0
  by_cases hzero : t = 0
  · simp [origin, hzero]
  have hoff : (R.origin src live (i, j, t)).1 ≠ true := by
    intro h
    exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero, h⟩)
  unfold origin at hoff ⊢
  cases he : R.kept src (i, j, t) <;> simp [hzero, he] at hoff ⊢

namespace Data
variable (s : (A.transport Y k).Data a b u) (h : A.Sparse Y k N s.raw)

def shrink : (A.shrink Y k N).Data a b u :=
  ⟨s.T, s.a, s.b, s.L, s.G, s.Z, A.shorten Y k N s.raw, s.q.shrink h⟩

theorem shrink_fits {t : ℕ} (fit : s.Fits t) : (s.shrink h).Fits t :=
  recode_fits h.restore fit

theorem shrink_data {t : ℕ} (fit : s.Fits t) (i : Val a) (j : Val b) :
    (s.shrink h).data (s.shrink_fits h fit) i j = s.data fit i j :=
  s.q.recode_store h.restore fit i j

end Data
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # One common label-compression table for a whole frame -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment

open Coloring

variable {F : Type} [Field F] {D : Template F}
  (A : Attachment D) (Y : Template F) (k N : ℕ)

def shrinkWidth := (A.transport Y k).ℓ + (A.shrink Y k N).ℓ

def shrinkGate :=
  weightTable (A := .addr (A.transport Y k).ℓ) (D := .addr (A.shrink Y k N).ℓ)
    (A.writeShort Y k N) (fun _ => (1 : F))

theorem shrink_arity : wd (A.shrinkGate Y k N).1 + wd (A.shrinkGate Y k N).2.1 = A.shrinkWidth Y k N := by
  simp only [shrinkGate, shrinkWidth, weightTable, lookup, wd_word, Format.width_addr]

def shortenCost :=
  4 * Y.format.width + 2 ^ Y.scheme.m * (2 ^ Y.scheme.h * (1 + A.shrinkWidth Y k N))

def shrinkCost (x y : Wire) (height : ℕ) :=
  A.shortenCost Y k N + 4 * (payload x y height Y.scheme.m).width

variable {A Y k N} {u v : ℕ} {L : Set (Table F)}
  (hu : 3 ≤ u) (hf : A.shrinkWidth Y k N ≤ u) (hl : A.shrinkGate Y k N ∈ L)

include hu hf hl

theorem shorten_net : Map F u L (A.transport Y k).format (A.shrink Y k N).format
    (A.shorten Y k N) (A.shortenCost Y k N) := by
  let X := Format.addr (A.transport Y k).ℓ
  let W := Format.addr (A.shrink Y k N).ℓ
  have he : X.width + W.width = A.shrinkWidth Y k N := by
    rw [Format.width_addr, Format.width_addr]
    rfl
  have row : Map F u L X W (A.writeShort Y k N) (1 + A.shrinkWidth Y k N) := by
    rw [← he, ← add_assoc]
    exact Kernel.lookup (he.le.trans hf) hl
  have codes := Map.vec (t := Y.scheme.m) _ (fun _ => Map.vec (t := Y.scheme.h) _ (fun _ => row))
  exact (Map.circuit hu (Circuit.id F Y.format)).par codes

/-- The payload stays in its original order and the diagram is unchanged. -/
theorem shrink_frames {x y : Wire} {height : ℕ}
    {P : (A.transport Y k).Data x y v → Prop} {Q : (A.shrink Y k N).Data x y v → Prop}
    (hs : ∀ s, P s → A.Sparse Y k N s.raw)
    (hq : ∀ s (h : P s), Q (s.shrink (hs s h))) :
    Transforms F u L ((A.transport Y k).frame x y v height P) ((A.shrink Y k N).frame x y v height Q)
      (A.shrinkCost Y k N x y height) := by
  let X := (A.transport Y k).frame x y v height P
  let W := (A.shrink Y k N).frame x y v height Q
  let send (s : X.state) : W.state :=
    ⟨s.val.shrink (hs s.val s.property.1), hq s.val s.property.1,
      s.val.shrink_fits (hs s.val s.property.1) s.property.2⟩
  have net := (shorten_net hu hf hl).par (Map.circuit hu (Circuit.id F (payload x y height Y.scheme.m)))
  refine Transforms.of_map _ send net (fun _ => rfl) (fun s i j => Prod.ext rfl ?_)
  exact (s.val.shrink_data (hs s.val s.property.1) s.property.2 i j).symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Locating the predecessor of a span using only short indices -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring Packing BatchDescent
open scoped Classical

variable {F : Type} {D Y : Template F} (A : Attachment D) {k p : ℕ}

structure Source (p : ℕ) where
  hop : B p
  block : B D.scheme.h
  seat : B A.k
  label : B A.ℓ

abbrev Key (p : ℕ) := A.Source p × B A.e

variable (self : B p) (x : (A.bundle Y k p).obj)

def frozen (j : B k) : Option (A.Source p) :=
  let w := x.1.2.2.2 j
  let z := x.2 (request Y k (.inr j))
  if w.1 = true ∧ A.live z w.2.2 = true ∧ w.2.2 ≠ 0 then some ⟨self, w.2.1, w.2.2, z⟩ else none

def coreKey (j : B Y.scheme.e) : Option (A.Key p) :=
  let w := x.1.2.2.1 j
  let z := x.2 (request Y k (.inl j))
  if w.1 then some (⟨w.2.1, w.2.2.1, 0, z⟩, A.coreSpan w.2.2.2.2) else none

def key (i : B k) (j : B (A.spanBits Y)) : Option (A.Key p) :=
  if i = 0 then Function.extend (A.inner Y) (A.coreKey x) (fun _ => none) j
  else Function.extend (A.outer Y) (fun t => (A.frozen self x i).map (fun s => (s, t))) (fun _ => none) j

def memberAt (i : B k) : A.member.obj :=
  if i = 0 then (x.1.2.1, 0, 0)
  else (A.frozen self x i).elim (false, 0, 0) (fun t => (true, t.label, t.seat))

namespace Query
variable {A} (q : Query A Y k p) (self : B p) (i : B Y.scheme.m) (j : B Y.scheme.h)

def relocate (o : A.Source p) : A.scheme.Vtx := (q.M.nav i o.hop, o.block, o.seat)

def name (w : A.Key p) : A.scheme.Span := (q.relocate i w.1, w.2)

def letter (j : A.scheme.Vtx) := q.old.2 j.1 j.2.1

local notation "X" => q.received self i j

theorem frozen_eq (hs : q.M.nav i self = q.R.parent i) (l : B k) :
    (A.frozen self X l).map (fun w => (q.relocate i w, w.label)) =
      (q.R.kept q.old (i, j, l)).map (fun v => (v, q.letter v)) := by
  have key : (X).1.2.2.2 l = A.tag (q.R.prev i j l) := rfl
  unfold frozen Relocation.kept Relocation.back
  rw [key]
  cases hw : q.R.prev i j l with
  | none => simp [tag]
  | some w =>
    rw [q.answer_slot self i j hs l w hw]
    simp only [tag, true_and, Option.map_some]
    by_cases h : A.live (q.old.2 (q.R.parent i) w.1) w.2 = true ∧ w.2 ≠ 0
    · simp [h.1, h.2, hs, relocate, letter]
      exact ⟨w.1, w.2, ⟨rfl, h⟩, rfl, rfl⟩
    · simp [h]
      exact fun u => not_ne_iff.mp (fun v => h ⟨u, v⟩)

theorem core_eq (l : B Y.scheme.e) :
    (A.coreKey X l).map (fun w => (q.name i w, w.1.label)) =
      ((q.M.previous ((i, j, 0), l)).map A.fromCore).map (fun w => (w, q.letter w.1)) := by
  have key : (X).1.2.2.1 l = Trail.point D.scheme (q.M.read ((i, j, 0), l)) := rfl
  unfold coreKey Trail.Move.previous
  rw [key]
  cases hw : q.M.read ((i, j, 0), l) with
  | none => rfl
  | some w => rw [q.answer_core self i j l w hw]; rfl

variable [Field F] (hs : q.M.nav i self = q.R.parent i)

include hs in
theorem key_eq (t : B k) (l : B (A.spanBits Y)) :
    (A.key self X t l).map (fun w => (q.name i w, w.1.label)) =
      (q.R.previous q.old q.M ((i, j, t), l)).map (fun w => (w, q.letter w.1)) := by
  unfold key Relocation.previous
  by_cases ht : t = 0
  · simp only [ht, ite_true]
    by_cases h : l ∈ Set.range (A.inner Y)
    · obtain ⟨v, rfl⟩ := h
      erw [(A.inner Y).injective.extend_apply, (A.inner Y).injective.extend_apply]
      exact q.core_eq self i j v
    · erw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]; rfl
  · simp only [ht, ite_false]
    by_cases h : l ∈ Set.range (A.outer Y)
    · obtain ⟨v, rfl⟩ := h
      erw [(A.outer Y).injective.extend_apply, (A.outer Y).injective.extend_apply]
      have hh := congrArg (Option.map (fun z : A.scheme.Vtx × B A.ℓ => ((z.1, v), z.2)))
        (q.frozen_eq self i j hs t)
      simp only [Option.map_map] at hh ⊢
      exact hh
    · erw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]; rfl

omit [Field F] in
include hs in
theorem member_eq (t : B k) : A.memberAt self X t = q.R.origin q.old q.active (i, j, t) := by
  unfold memberAt Relocation.origin
  by_cases ht : t = 0
  · rw [if_pos ht, if_pos ht]; rfl
  · rw [if_neg ht, if_neg ht]
    have hh := q.frozen_eq self i j hs t
    cases h : A.frozen self X t <;> cases h' : q.R.kept q.old (i, j, t)
    all_goals simp only [h, h', Option.map_none, Option.map_some, Option.some.injEq] at hh
    · rfl
    · cases hh
    · cases hh
    · exact congrArg (fun z : A.scheme.Vtx × B A.ℓ => (true, z.2, z.1.2.2)) hh

end Query
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Inspecting endpoint labels without long host names in any block -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring
variable {F : Type} {D Y : Template F} (A : Attachment D) (Y : Template F) (k p : ℕ)

abbrev Review := Inspect.Row D.scheme.d Y.scheme.d p (A.bundle Y k p)

variable {A Y k p}

def Query.review (q : A.Query Y k p) (self : B p) (i : B Y.scheme.m) (j : B Y.scheme.h) : (A.Review Y k p).obj :=
  (Alias.mask ((fun t => D.nav q.old.1 (q.M.nav i t)), (fun t => q.M.nav (Y.nav q.fresh i t))),
    q.received self i j, fun t => q.received self (Y.nav q.fresh i t) j)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-!
# Identifying the remote tether endpoint

A shared Boolean mask compares the old host names. Block, seat
and span comparisons take place entirely on the short records.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Packing Coloring BatchDescent
open scoped Classical

variable {F : Type} [Field F] {D Y : Template F} {A : Attachment D} {k p : ℕ}
    (self : B p) (x : (A.Review Y k p).obj)

abbrev OldEnd (A : Attachment D) := B D.scheme.d × B A.k × B A.e

def detect (w : A.Source p) (dst : A.OldEnd) (t : (A.endpoint Y k).obj) : Bool :=
  match A.key self (x.2.2 t.1) t.2.1 t.2.2 with
  | none => false
  | some u => x.1 w.hop dst.1 t.1 u.1.hop && decide ((u.1.block, u.1.seat, u.2) = (w.block, dst.2))

def contactAt (v : B k) (j : B (A.spanBits Y)) : Bool × Option (A.endpoint Y k).obj :=
  match A.key self x.2.1 v j with
  | none =>
    let r := Y.scheme.decode x.2.1.1.1
    Function.extend (A.inner Y) (fun t =>
      (r.direction 0 t, (r.peer 0 t).map (fun p => (p.1, 0, A.inner Y p.2.2)))) (fun _ => (false, none)) j
  | some w =>
    let r := A.decode w.1.label
    (r.direction w.1.seat w.2, (r.peer w.1.seat w.2).bind (fun dst => Relocation.seek (detect self x w.1 dst)))

def rebuild : (A.record Y k).obj :=
  (x.2.1.1.1, fun j => (A.memberAt self x.2.1 j, fun l => A.point Y k (contactAt self x j l)))

namespace Query
variable (q : Query A Y k p) (self : B p) (hs : ∀ i, q.M.nav i self = q.R.parent i)
    (i : B Y.scheme.m) (j : B Y.scheme.h)

local notation "X" => q.review self i j
local notation "W" => q.received self i j

include hs in
theorem previous_eq (v : B k) (l : B (A.spanBits Y)) :
    q.R.previous q.old q.M ((i, j, v), l) = (A.key self W v l).map (q.name i) := by
  have h := congrArg (Option.map Prod.fst) (q.key_eq self i j (hs i) v l)
  simpa only [Option.map_map, Function.comp_def, Option.map_id'] using h.symm

def remote (w : A.Source p) (dst : A.OldEnd) : A.scheme.Span :=
  ((D.nav q.old.1 (q.M.nav i w.hop) dst.1, w.block, dst.2.1), dst.2.2)

include hs in
theorem detect_eq (w : A.Source p) (dst : A.OldEnd) (v : B k) (t : (A.endpoint Y k).obj) :
    detect self X w dst t =
      decide (q.R.previous q.old q.M (Relocation.resolve q.fresh (i, j, v) t) = some (q.remote i w dst)) := by
  unfold Relocation.resolve
  rw [q.previous_eq self hs]
  unfold detect review
  dsimp only
  cases A.key self (q.received self (Y.nav q.fresh i t.1) j) t.2.1 t.2.2 with
  | none => simp
  | some u =>
    obtain ⟨h, s, l⟩ := dst
    apply Bool.eq_iff_iff.mpr
    simp only [Alias.mask, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq, Option.map_some,
      Option.some.injEq, name, relocate, remote]
    tauto

include hs in
theorem contact_eq (v : B k) (l : B (A.spanBits Y)) :
    contactAt self X v l = q.R.links q.old q.fresh q.M ((i, j, v), l) := by
  unfold contactAt Relocation.links
  have hk := q.key_eq self i j (hs i) v l
  have hr := q.previous_eq self hs i j v l
  rw [hr] at hk ⊢
  change (match A.key self W v l with | none => _ | some t => _) = _
  cases h : A.key self W v l with
  | none => rfl
  | some w =>
    simp only [h, Option.map_some, Option.some.injEq] at hk
    have hv : w.1.label = q.letter (q.name i w).1 := congrArg Prod.snd hk
    let r := A.decode w.1.label
    have hd : A.scheme.direction (A.rows q.old) (q.name i w) = r.direction w.1.seat w.2 :=
      congrArg (fun t => (A.decode t).direction w.1.seat w.2) hv.symm
    have hp : A.scheme.peer (A.rows q.old) (q.name i w) =
        (r.peer w.1.seat w.2).map (q.remote i w.1) :=
      congrArg (fun t => ((A.decode t).peer w.1.seat w.2).map (q.remote i w.1)) hv.symm
    simp only [Option.map_some, hd, hp]
    refine Prod.ext ?_ ?_
    · rfl
    change (r.peer w.1.seat w.2).bind _ = ((r.peer w.1.seat w.2).map _).bind _
    cases r.peer w.1.seat w.2 with
    | none => rfl
    | some dst => exact congrArg Relocation.seek (funext fun t => q.detect_eq self hs i j w.1 dst v t)

include hs in
theorem rebuild_eq :
    rebuild self X = q.R.localRecord q.old q.fresh q.active (q.R.links q.old q.fresh q.M) i j := by
  unfold rebuild Relocation.localRecord
  refine Prod.ext rfl (funext fun v => Prod.ext (q.member_eq self i j (hs i) v) ?_)
  exact funext fun l => congrArg (A.point Y k) (q.contact_eq self hs i j v l)

end Query
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Tether connections and untouched exterior pins after reattachment -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring Packing BatchDescent
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}

private theorem Encloses.bond (q : A.Encloses r G Z) (j : (Z.attach G.diagram).E) :
    q.pres.toSeating.Bond (.inl (.inr j)) (.inr (.inr j)) :=
  ⟨q.pres.internal j, (q.pres.internal j).symm q.pres.proper, q.directed _, q.directed _⟩

private theorem Encloses.tether_bond (q : A.Encloses r G Z) (i : slots x ⊕ slots y) :
    q.pres.toSeating.Bond (Z.coreEnd G.diagram (boundaryEnd G.diagram i)) (Z.outerEnd G.diagram (Border.other i)) := by
  cases i with
  | inl i => exact q.bond (.inr (.inl i))
  | inr i => exact (q.bond (.inr (.inr i))).swap

namespace Relocation.Moves
variable (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) {M : Trail.Move D.scheme Y.scheme m}
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation)

local notation "U" => A.transport Y k
local notation "W" => scheme U
local notation "edges" => R.links r s M
local notation "out" => rows U (R.write r s live edges)
local notation "seated" => h.seating ok edges
local notation "new" => Scheme.Seating.ends seated
local notation "old" => q.pres.toSeating.ends

private theorem transfer {j l : (Z.attach H.diagram).End} {w t : (Z.attach G.diagram).End}
    (bond : q.pres.toSeating.Bond w t)
    (hj : ∀ z, R.previous r M z = some (old w).1 ↔ z = (new j).1)
    (hl : ∀ z, R.previous r M z = some (old t).1 ↔ z = (new l).1)
    (ej : (new j).2.val = (old w).2.val) (el : (new l).2.val = (old t).2.val)
    (dj : w.isRight = j.isRight) (dl : t.isRight = l.isRight)
    (hop : Hops s (new j).1 (new l).1 ∧ Hops s (new l).1 (new j).1) : (seated).Bond j l := by
  have a := R.linked r s M ((hj _).mpr rfl) bond.1.1 hl hop.1
  have b := R.linked r s M ((hl _).mpr rfl) bond.2.1.1 hj hop.2
  have offset := ej.trans (bond.1.2.trans el.symm)
  exact ⟨⟨(peer_pin _).trans a.2, offset⟩, ⟨(peer_pin _).trans b.2, offset.symm⟩,
    (R.direction_at _ _ _ _ _).trans (a.1.trans (bond.2.2.1.trans dj)),
    (R.direction_at _ _ _ _ _).trans (b.1.trans (bond.2.2.2.trans dl))⟩

include move in
theorem tether_bond (full : Y.full = true) (i : slots x ⊕ slots y) :
    (seated).Bond (Z.coreEnd H.diagram (boundaryEnd H.diagram i)) (Z.outerEnd H.diagram (Border.other i)) := by
  apply h.transfer ok (q.tether_bond i) (h.old_inner ok move i) (h.old_outer ok move (Border.other i)) _
    (h.outer_end ok edges _).2 (by cases i <;> rfl) (by cases i <;> rfl) (h.tether_hops ok full i)
  rw [(h.core_end ok edges _).2, (q.core_end _).2]
  have eq := (move.mapped i).2.2
  cases i <;> exact eq

include move in
theorem outer_free (i : Border.Ends a b x y)
    (hi : A.scheme.peer (A.rows r) (old (Z.outerEnd G.diagram i)).1 = none) :
    (seated).Free (Z.outerEnd H.diagram i) := by
  have he := R.detached r s M ((h.old_outer ok move i _).mpr rfl) hi
  constructor
  · rw [peer_pin, he]
    rfl
  · rw [R.direction_at, he, q.directed]
    rcases i with (i|i)|(i|i) <;> rfl

end Relocation.Moves
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Reattaching the unchanged border after moving the core -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation.Moves
open Coloring Packing BatchDescent
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}
  (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) {M : Trail.Move D.scheme Y.scheme m}
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation) (full : Y.full = true)

local notation "links" => R.links r s M

include move full in
theorem connected : (h.seating ok links).Connected where
  used j he := by
    rw [R.peer_at] at he
    by_contra! hn
    exact he (if_neg (not_lt.mpr hn))
  bond
    | .inl e => h.core_bond ok move e
    | .inr (.inl i) => h.tether_bond ok move full (.inl i)
    | .inr (.inr i) => (h.tether_bond ok move full (.inr i)).swap
  input i := h.outer_free ok move (.inl (.inl i)) (q.pres.input i)
  output i := h.outer_free ok move (.inr (.inl i)) (q.pres.output i)

/-- The emitted attachment presents exactly the new core and the old
border, with the same exterior bit order and the same parked charges. -/
def enclose : (A.transport Y k).Encloses (R.write r s live links) H Z where
  full := full
  tether := q.tether
  core := p
  pres := (h.connected ok move full).presentation
  directed := (h.connected ok move full).directed
  occupied j := by rw [R.live_at]; exact h.in_range ok j
  slot := slot
  positive := h.positive
  internal _ := rfl
  frozen _ := rfl
  charge := h.charge links
  ordered := h.core_pin ok links

theorem exterior_pin (i : slots a ⊕ slots b) :
    let j := ((h.enclose ok move full).pres.boundary i).val
    let z := (q.pres.boundary i).val
    R.kept r j.1.1 = some z.1.1 ∧ j.1.2 = A.outer Y z.1.2 ∧ j.2.val = z.2.val := by
  have aux (i : Border.Ends a b x y) :
      let j := (h.seating ok links).ends (Z.outerEnd H.diagram i)
      let z := q.pres.toSeating.ends (Z.outerEnd G.diagram i)
      R.kept r j.1.1 = some z.1.1 ∧ j.1.2 = A.outer Y z.1.2 ∧ j.2.val = z.2.val := by
    have ht := h.outer_end ok links i
    refine ⟨?_, congrArg Prod.snd ht.1, ht.2⟩
    rw [ht.1, q.outer_end, h.kept_at]
  cases i with
  | inl i => exact aux (.inl (.inl i))
  | inr i => exact aux (.inr (.inl i))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation.Moves
end

/-!
# Preserving the height of the exterior bit bank

Each exterior bit belongs to a frozen member. All the bits stored
at a new host came from its one parent, so the old height suffices.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation
open Coloring Packing BatchDescent
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D} {k m : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}
  (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) {M : Trail.Move D.scheme Y.scheme m}
  (move : M.Agrees q.core.post.toPresentation p.post.toPresentation) (full : Y.full = true)

omit [Field F] in
theorem parent_of_kept (j : Place Y k) (w : A.scheme.Vtx) (hw : R.kept r j = some w) :
    R.parent j.1 = w.1 := by
  have hh := (Option.filter_eq_some_iff.mp hw).1
  obtain ⟨t, _, ht⟩ := Option.map_eq_some_iff.mp hh
  exact congrArg Prod.fst ht

namespace Moves
local notation "U" => A.transport Y k
local notation "r'" => R.write r s live (R.links r s M)

include h ok move full in
theorem volume_le (i : B Y.scheme.m) :
    (U).scheme.load ((U).rows r') i ≤ A.scheme.load (A.rows r) (R.parent i) := by
  let p' := (h.enclose ok move full).pres
  let e := p'.boundary.symm.trans q.pres.boundary
  have he (j : (U).scheme.exposed ((U).rows r')) :
      R.parent ((U).scheme.owner _ j) = A.scheme.owner _ (e j) := by
    obtain ⟨x, rfl⟩ := p'.boundary.surjective j
    rw [show e (p'.boundary x) = q.pres.boundary x from congrArg q.pres.boundary (p'.boundary.symm_apply_apply x)]
    exact parent_of_kept _ _ (h.exterior_pin ok move full x).1
  let f (j : (U).scheme.fiber ((U).rows r') i) : A.scheme.fiber (A.rows r) (R.parent i) :=
    ⟨e j.val, (he j.val).symm.trans (congrArg R.parent j.property)⟩
  exact Fintype.card_le_of_injective f (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))

include h ok move full in
theorem fits {V height : ℕ} (fit : A.scheme.Fits (A.rows r) V height) :
    (U).scheme.Fits ((U).rows r') (volume a b Y.scheme.m) height :=
  (h.enclose ok move full).pres.fits le_rfl (fun i => (h.volume_le ok move full i).trans (fit.2 _))

end Moves
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Assembly.History.Length -/

/-!
# The opposite end of an emitted wire

A visible supply was issued within two hops, and both endpoints are
within two hops of that issuer. Four more hops recover the compact
dictionary at the opposite end.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring Packing
open scoped Classical

namespace Window

private theorem node_append {V X : Type} {d h e ℓ : ℕ} (α : Env V X d h e ℓ) (p q : List (B d)) :
    α.node (q ++ p) = ({ α with root := α.node p } : Env V X d h e ℓ).node q := by
  simp only [Env.node, visit, List.foldr_append]

theorem Agree.reroot {V W X : Type} {d h e ℓ n m : ℕ} {α : Env V X d h e ℓ} {β : Env W X d h e ℓ}
    {v : V} {w : W} (h : Agree α β (m + n)) (hr : Related α β n v w) :
    Agree { α with root := v } { β with root := w } m := by
  obtain ⟨p, hp, rfl, rfl⟩ := hr
  have bound (q : List (B d)) (hq : q.length ≤ m) : (q ++ p).length ≤ m + n := by
    rw [List.length_append]; exact Nat.add_le_add hq hp
  constructor
  · intro q r hq hr
    simpa only [node_append] using h.same _ _ (bound q hq) (bound r hr)
  · intro q hq
    simpa only [node_append] using h.data _ (bound q hq)
  · intro q hq
    simpa only [node_append] using h.recv _ (bound q hq)
  · intro q hq
    simpa only [node_append] using h.extra _ (bound q hq)

end Window

namespace State
open Window Navigation.Emission

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B')

abbrev endAt (t : u.g.Supply u.m P u.i) (s : Bool) :=
  cond s (u.g.contact u.m u.col t).2 (u.g.contact u.m u.col t).1

abbrev nameAt (t : u.g.Supply u.m P u.i) (s : Bool) := u.q.supplyKey u.g u.m u.col P u.i t s

private theorem in_window (t : u.g.Supply u.m P u.i) (s : Bool) (he : u.endAt t s = u.v) :
    (u.c.event P u.i t).1.1 ∈ u.env.issuers := by
  have hw := u.q.window_supply u.g u.m u.col P u.i t s
  change _ ∈ u.q.neighborhood (u.endAt t s).1 at hw
  rw [he] at hw
  rcases t with ⟨t, j, i⟩ | ⟨t, i⟩ <;> exact hw

variable {u} {v : State S P a h z Δ D k B'} {n : ℕ}

private theorem Same.matched (e : u.Same v n) (hn : 4 ≤ n)
    (s : u.g.Supply u.m P u.i) (b : Bool) (hs : u.endAt s b = u.v) :
    ∃ t : v.g.Supply v.m P v.i, v.endAt t b = v.v ∧ ∀ c,
      u.nameAt s c = v.nameAt t c ∧ Names u.env v.env (u.c.site (u.endAt s c)) (v.c.site (v.endAt t c)) := by
  let A := e.agree.restrict hn
  let j := u.c.event P u.i s
  obtain ⟨w, _, hw⟩ := Related.issuers (β := v.env) (u.in_window s b hs)
  let j' := ((w, j.1.2), j.2)
  have enable := A.enabled hw (fun x i => profileOf P (x.2 i)) j.1.2 j.2
  have ok := (u.c.enabled_iff P u.i (profileOf P ∘ u.selector) u.code j).mpr ⟨s, rfl⟩
  obtain ⟨t, ht⟩ := (v.c.enabled_iff P v.i (profileOf P ∘ v.selector) v.code j').mp (enable.symm.trans ok)
  have keys (c) : u.nameAt s c = v.nameAt t c := by
    have H := A.supplies hw (by decide) u.col j.1.2 j.2
    change u.env.supplies u.col j = v.env.supplies u.col j' at H
    refine (u.p.supply_key u.hu a u.ha u.g u.m u.ctl u.i s c).trans ?_
    refine Eq.trans ?_ (v.p.supply_key v.hu a v.ha v.g v.m v.ctl v.i t c).symm
    change supply u.col (u.env.supplies u.col j) j.2 c =
      supply v.col (v.env.supplies v.col (v.c.event P v.i t)) (v.c.event P v.i t).2 c
    rw [ht, H, e.layout]
  have sites (c) : Names u.env v.env (u.c.site (u.endAt s c)) (v.c.site (v.endAt t c)) := by
    have hu := u.p.newAt_eq u.hu a u.ha u.g u.m u.ctl u.i s c
    have hv := v.p.newAt_eq v.hu a v.ha v.g v.m v.ctl v.i t c
    change newAt u.env.nav u.env.data u.col j c = u.c.site (u.endAt s c) at hu
    change newAt v.env.nav v.env.data v.col (v.c.event P v.i t) c = v.c.site (v.endAt t c) at hv
    rw [← hu, ← hv, ht, ← e.layout]
    exact A.newAt hw u.col j.1.2 j.2 c
  have root : Names u.env v.env (u.c.site u.v) (v.c.site v.v) :=
    ⟨related_root.widen (by decide), e.key⟩
  exact ⟨t, v.c.site.injective ((A.identical (sites b) root).mp (congrArg u.c.site hs)),
    fun c => ⟨keys c, sites c⟩⟩

/-- Keep the diagram and its choices fixed, changing only the queried site. -/
abbrev recenter (u : State S P a h z Δ D k B') (x : Site (u.G.V × Cell a) (h - a)) :=
  { u with v := x }

theorem Same.supply_remote (e : u.Same v n) (hn : 8 ≤ n)
    {s : u.g.Supply u.m P u.i} {t : v.g.Supply v.m P v.i} {b : Bool}
    (hs : u.endAt s b = u.v) (ht : v.endAt t b = v.v) (he : u.nameAt s b = v.nameAt t b) :
    u.nameAt s (!b) = v.nameAt t (!b) ∧
      Related u.env v.env 4 (u.endAt s (!b)).1 (v.endAt t (!b)).1 ∧
      (u.recenter (u.endAt s (!b))).Same (v.recenter (v.endAt t (!b))) 4 := by
  obtain ⟨q, hq, h⟩ := e.matched (by omega) s b hs
  have ha : v.H.anchor v.g v.m v.col (Navigation.supplyAtom (G := v.H) v.g v.m P v.i q b) =
      v.H.anchor v.g v.m v.col (Navigation.supplyAtom (G := v.H) v.g v.m P v.i t b) := by
    have eq := Navigation.supply_anchor (G := v.H) v.g v.m v.col P v.i
    exact (eq q b).trans ((hq.trans ht.symm).trans (eq t b).symm)
  have hqt := v.q.supply_unique v.g v.m v.col P v.i ha ((h b).1.symm.trans he)
  have : q = t := congrArg Prod.fst hqt
  subst q
  obtain ⟨hk, hr, hi⟩ := h (!b)
  exact ⟨hk, hr, (e.agree.restrict hn).reroot (m := 4) hr, e.layout, hi⟩

end State
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Local determination of emitted headers and peer seats -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State

open Coloring Packing History History.Subround
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B')

abbrev Faces := Face u.g u.m P u.i u.p.toPresentation
abbrev faceName := Navigation.faceKey P u.H u.g u.m u.i u.p.toPresentation u.q
abbrev faceWidth := visibleWidth u.g u.m P u.i u.p.toPresentation z
abbrev localFaces := Visible u.g u.m P u.H.units u.i u.p.toPresentation u.v

variable {m' d' a' e' ℓ n' l s : ℕ} {Y : Format} {M : Menu F l s ℓ}
    {unpack : Y.obj → (History.code n' e' l s ℓ).obj}

abbrev Assignment (hle : Δ ≤ D) (Z : Scheme F) :=
  Allocation P u.H u.g u.m u.i u.p.toPresentation (u.G.project a u.ha Δ D hle) Z

variable {hle : Δ ≤ D}

/-- A compact seat is the rank of the face key in the local list. -/
def Ranked {Z : Scheme F} (A : u.Assignment hle Z) : Prop :=
  ∀ w t, (A.seat w t).val = Navigation.index (u.recenter w).lists.2.2 (u.faceName t.val)

variable {u} {v : State S P a h z Δ D k B'} {n : ℕ}
  (e : u.Same v n) (hn : 8 ≤ n) (α : u.Assignment hle (Post.scheme m' d' a' e' Y M unpack))
  (β : v.Assignment hle (Post.scheme m' d' a' e' Y M unpack))
  (sizeA : u.Faces → B ℓ) (sizeB : v.Faces → B ℓ)
  (hsize : ∀ i j, u.faceWidth i = v.faceWidth j → sizeA i = sizeB j)
  (hindex : ∀ (x : Site (u.G.V × Cell a) (h - a)) (y : Site (v.G.V × Cell a) (h - a)),
    Window.Related u.env v.env 4 x.1 y.1 → intervalCode _ x.2 = intervalCode _ y.2 →
    α.index (u.v.1.1, u.v.2) (x.1.1, x.2) = β.index (v.v.1.1, v.v.2) (y.1.1, y.2))
  (ha : u.Ranked α) (hb : v.Ranked β)

include ha hb in
private theorem seats {x : Site (u.G.V × Cell a) (h - a)} {y : Site (v.G.V × Cell a) (h - a)}
    (hlist : (u.recenter x).lists = (v.recenter y).lists)
    (i : (u.recenter x).localFaces) (j : (v.recenter y).localFaces)
    (hij : u.faceName i.val = v.faceName j.val) : α.seat x i = β.seat y j := by
  apply Fin.ext
  have hl := congrArg (fun t : Window.Lists S.d S.e (h - a) P.b => t.2.2) hlist
  have hi := ha x i
  have hj := hb y j
  exact hi.trans ((congrArg₂ Navigation.index hl hij).trans hj.symm)

private theorem face_mem (u : State S P a h z Δ D k B') (t : Navigation.SpanKey S.d S.e (h - a) P.b) :
    t ∈ u.lists.2.2 ↔ ∃ i : u.localFaces, u.faceName i.val = t := by
  change t ∈ Finset.univ.map (Navigation.visibleNames P u.H u.g u.m u.i u.p.toPresentation u.v u.q) ↔ _
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  rfl

include e hn ha hb in
theorem match_seat (i : u.localFaces) :
    ∃ j : v.localFaces, u.faceName i.val = v.faceName j.val ∧ α.seat u.v i = β.seat v.v j := by
  have hl := e.lists (by omega)
  have hm := (face_mem u _).mpr ⟨i, rfl⟩
  rw [hl] at hm
  obtain ⟨j, hj⟩ := (face_mem v _).mp hm
  exact ⟨j, hj.symm, seats α β ha hb (x := u.v) (y := v.v) hl i j hj.symm⟩

include e hn hsize hindex ha hb

theorem Same.header {i : u.localFaces} {j : v.localFaces}
    (he : u.faceName i.val = v.faceName j.val) : α.header sizeA i.val = β.header sizeB j.val := by
  rcases i with ⟨i | ⟨i, b⟩, hi⟩ <;> rcases j with ⟨j | ⟨j, c⟩, hj⟩
  · obtain ⟨hw, hd⟩ := e.exterior (by omega) hi hj he
    exact Prod.ext (hsize (.inl i) (.inl j) hw) (Prod.ext hd rfl)
  · cases he
  · cases he
  · have key : u.nameAt i.val b = v.nameAt j.val c := Sum.inr.inj he
    have dir := congrArg Prod.fst key
    change b = c at dir
    subst c
    obtain ⟨hk, hr, h⟩ := e.supply_remote hn hi hj key
    have hs := h.lists le_rfl
    let x := u.endAt i.val (!b)
    let y := v.endAt j.val (!b)
    have seat : α.unitSeat i (!b) = β.unitSeat j (!b) := by
      have he : u.faceName (.inr (i, !b)) = v.faceName (.inr (j, !b)) := congrArg Sum.inr hk
      exact seats α β ha hb (x := x) (y := y) hs ⟨.inr (i, !b), rfl⟩ ⟨.inr (j, !b), rfl⟩ he
    have idx := hindex x y hr h.key
    change u.endAt i.val b = u.v at hi
    change v.endAt j.val b = v.v at hj
    have heq : α.index ((u.endAt i.val b).1.1, (u.endAt i.val b).2) (x.1.1, x.2) =
        β.index ((v.endAt j.val b).1.1, (v.endAt j.val b).2) (y.1.1, y.2) := by
      rw [hi, hj]
      exact idx
    exact Prod.ext (hsize (.inr (i, b)) (.inr (j, b)) rfl) (Prod.ext rfl (Prod.ext rfl (Prod.ext heq seat)))

/-- Equal keys occupy equal seats, with the same unused-seat default. -/
theorem Same.fields : α.fields sizeA u.v = β.fields sizeB v.v := by
  funext r
  unfold Allocation.fields
  by_cases hr : r ∈ Set.range (α.seat u.v)
  · obtain ⟨i, rfl⟩ := hr
    obtain ⟨j, hj, he⟩ := match_seat e hn α β ha hb i
    rw [(α.seat u.v).injective.extend_apply, he]
    refine (e.header hn α β sizeA sizeB hsize hindex ha hb hj).trans ?_
    exact ((β.seat v.v).injective.extend_apply (fun t => β.header sizeB t.val) (fun _ => Post.unused) j).symm
  · have hr' : r ∉ Set.range (β.seat v.v) := by
      rintro ⟨j, hj⟩
      obtain ⟨i, _, he⟩ := match_seat e.symm hn β α hb ha j
      exact hr ⟨i, he.symm.trans hj⟩
    rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr']

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

/-! # The actual atomic factors in a wire-saving step -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing History.Subround
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
    (u : State S P a h z Δ D k B')

def atomMap (j : u.H.Atom u.g u.m) (hj : u.H.anchor u.g u.m u.col j = u.v) :
    AtomMap u.g u.m P u.H.units u.hz u.i u.p.toPresentation u.v (History.kind S P z u.hz (u.kind j)) j :=
  match j, hj with
  | .inl w, hw => u.p.oldMap a u.ha u.g u.m u.i u.v w hw u.hz
  | .inr (.inl ⟨t, i⟩), ht => matchMap u.g u.m P u.H.units u.i u.p.toPresentation u.v t i ht u.hz
  | .inr (.inr w), hw => checkMap u.g u.m P u.H.units u.i u.p.toPresentation u.v w hw (u.checkOrder w) u.hz

def bundle : Bundle P u.H u.g u.m u.i u.p.toPresentation u.hz u.v (S.e + 2) where
  label t := u.kind t.val
  arg t := u.atomMap t.val ((anchor_eq _).trans (includeAtom u.hz t).property)

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

/-! # The packed code of a contracted occurrence -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing History.Subround
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k e l s d : ℕ} {B' : ℝ} (u : State S P a h z Δ D k B')

structure Room (e : ℕ) : Prop where
  budget : Navigation.Budget P u.H Δ k B' e
  contacts : ∀ t, P.b * z ≤ u.H.tetherLoad (u.H.far t)
  floor : ∀ t, z ≤ u.p.toPresentation.borderWidth t

def hiddenSize (old new : B d) (q : Hidden u.g u.m P u.i u.v) : B d :=
  if (u.q.hiddenKey u.g u.m P u.i q.val).isRight then new else old

theorem hiddenSize_spec (old new : B d) (len : B d → ℕ)
    (ho : len old = P.b * z) (hn : len new = z) (q : Hidden u.g u.m P u.i u.v) :
    len (u.hiddenSize old new q) = segmentWidth u.g u.m P u.i z q.val := by
  rcases q with ⟨q|q|q, _⟩
  · exact ho
  · exact ho
  · exact hn

namespace Room
variable {u} (R : u.Room e)

include R in
theorem recenter (x : Site (u.G.V × Cell a) (h - a)) : (u.recenter x).Room e :=
  ⟨R.budget, R.contacts, R.floor⟩

abbrev atoms := u.q.atoms u.g u.m u.i R.budget R.contacts u.v
abbrev hidden := u.q.hidden u.g u.m u.i R.budget u.v
abbrev visible := u.q.visible u.g u.m u.i u.p.toPresentation R.budget R.floor u.v
end Room

def packedCode (R : u.Room e) (names : History.Kind S P (S.e + 2) ↪ B l)
    (index : ∀ j : History.Kind S P (S.e + 2), (History.kind S P z u.hz j).Span ↪ B s)
    (old new : B d) : (History.code e e l s d).obj :=
  (u.bundle.packed names index R.visible (u.hiddenSize old new)).encode R.atoms R.hidden

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

/-!
# The common dictionary and record of a contracted occurrence

Indices and length codes are chosen once, independently of the
number of hosts, the occurrence, and the local packet choices.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing History History.Subround
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {z : ℕ} {hz : 0 < z}

namespace History

structure Book (S : Scheme F) (P : Gadget F) (z : ℕ) (hz : 0 < z) where
  ord : B S.ℓ ≃ B S.ℓ
  s : ℕ
  index : ∀ j : Kind S P (S.e + 2), (kind S P z hz j).Span ↪ B s
  d : ℕ
  len : B d → ℕ
  put : ℕ → B d
  zero : len 0 = 0
  old : len (put (P.b * z)) = P.b * z
  unit : len (put z) = z

namespace Book
variable (b : Book S P z hz)

abbrev names := Kind.names S P (S.e + 2) b.ord
abbrev menu := History.menu (kind S P z hz) b.names b.index b.len
abbrev scheme (m d h e cap : ℕ) := Post.scheme m d h e (.addr cap) b.menu (Dense.unpack (m := e) cap)
abbrev overhead (e : ℕ) := Post.bookkeeping e e b.s b.d S.ℓ (Kind.width S P (S.e + 2))

end Book
end History

namespace State
variable {a h Δ D k e m' d' h' : ℕ} {B' : ℝ} {hle : Δ ≤ D}
    (u : State S P a h z Δ D k B') (b : Book S P z hz) (r : u.Room e)

abbrev codeAt := u.packedCode r b.names b.index (b.put (P.b * z)) (b.put z)

def data (cap : ℕ) : B cap := Dense.encode cap (u.codeAt b r)

theorem unpack_data (cap : ℕ) (h : b.overhead e + u.inherited b.ord ≤ cap) :
    Dense.unpack cap (u.data b r cap) = u.codeAt b r := by
  apply Dense.unpack_encode
  exact (Post.packed_length S P b.ord _ _ _ _ rfl).trans h

abbrev sizes (j : Face u.g u.m P u.i u.p.toPresentation) :=
  b.put (visibleWidth u.g u.m P u.i u.p.toPresentation z j)

def payload (cap : ℕ) (v : Site u.H.V (h - a)) : B cap :=
  (u.recenter v).data b (r.recenter v) cap

variable (cap : ℕ)
    (A : Allocation P u.H u.g u.m u.i u.p.toPresentation (u.G.project a u.ha Δ D hle)
      (b.scheme m' d' h' e cap))

def localRecord : (Post.record d' e b.d (.addr cap)).obj :=
  (true, A.fields (u.sizes b) u.v, u.data b r cap)

abbrev records := A.records (u.sizes b) (u.payload b r cap)

theorem record_at (v : Site u.H.V (h - a)) :
    u.records b r cap A (A.vertex v).1 (A.vertex v).2.1 =
      (u.recenter v).localRecord b (r.recenter v) cap A := A.record_at _ _ _

end State
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Common dictionaries of factor spans and lengths

Exterior widths use a fixed palette. The two interior lengths and the
idle length cost at most three further entries.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Book
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] (S : Scheme F) (P : Gadget F) (z : ℕ) (hz : 0 < z)

abbrev spanBits := S.e + 2 + Nat.clog 2 (P.b + 1)

private theorem role_card (t : Role P) : Fintype.card t.Port ≤ 4 * (P.b + 1) := by
  have hd : Fintype.card t.Demand ≤ 4 :=
    (Fintype.card_subtype_le _).trans_eq (by simp)
  have hs : Fintype.card t.Supply ≤ ∑ j, t.1.2.val j :=
    (Fintype.card_subtype_le _).trans_eq (by simp)
  have hb := P.cost t.1.2.val t.1.2.property
  change Fintype.card (t.Demand ⊕ t.Supply) ≤ _
  rw [Fintype.card_sum]
  omega

private theorem exists_index (j : Kind S P (S.e + 2)) :
    Nonempty ((kind S P z hz j).Span ↪ B (spanBits S P)) := by
  have h : 2 ^ (S.e + 2) * (P.b + 1) ≤ 2 ^ spanBits S P := by
    rw [spanBits, pow_add 2 (S.e + 2)]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
  have hf : 4 ≤ 2 ^ (S.e + 2) := by
    rw [pow_add]
    have hpos : 0 < 2 ^ S.e := by positivity
    omega
  rcases j with t|t|q
  · exact ⟨Fin.castLEEmb (Nat.pow_le_pow_right (by decide) (by unfold spanBits; omega))⟩
  · change Nonempty (t.Port ↪ B (spanBits S P))
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    exact (role_card P t).trans ((Nat.mul_le_mul_right _ hf).trans h)
  · change Nonempty (Fin q.val × Option (Fin P.b) ↪ B (spanBits S P))
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ q.isLt.le).trans h

abbrev lenBits (W : Finset ℕ) := Nat.clog 2 (W.card + 3)

private theorem exists_lengths (W : Finset ℕ) :
    ∃ f : (ℕ → B (lenBits W)) × (B (lenBits W) → ℕ), f.2 0 = 0 ∧
      f.2 (f.1 (P.b * z)) = P.b * z ∧ f.2 (f.1 z) = z ∧ ∀ j ∈ W, f.2 (f.1 j) = j := by
  let U := insert 0 (insert z (insert (P.b * z) W))
  have hc : U.card ≤ W.card + 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))))
  obtain ⟨i⟩ : Nonempty (↥U ↪ B (lenBits W)) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_coe, Fintype.card_fin]
      exact hc.trans (Nat.le_pow_clog (by decide) _))
  let a : ↥U := ⟨0, by simp [U]⟩
  let e := i.trans (Equiv.swap (i a) 0).toEmbedding
  have he : e a = 0 := Equiv.swap_apply_left _ _
  let len := Function.extend e Subtype.val (fun _ => 0)
  let put (j : ℕ) := if h : j ∈ U then e ⟨j, h⟩ else 0
  have hu (j : ℕ) (h : j ∈ U) : len (put j) = j := by
    simp only [put, dif_pos h, len, e.injective.extend_apply]
  have h0 : len 0 = 0 := by
    rw [← he]
    exact e.injective.extend_apply _ _ a
  exact ⟨(put, len), h0, hu _ (by simp [U]), hu _ (by simp [U]), fun j hj => hu j (by simp [U, hj])⟩

variable (ord : B S.ℓ ≃ B S.ℓ) (W : Finset ℕ)

def make : Book S P z hz where
  ord := ord
  s := spanBits S P
  index j := Classical.choice (exists_index S P z hz j)
  d := lenBits W
  len := (exists_lengths P z W).choose.2
  put := (exists_lengths P z W).choose.1
  zero := (exists_lengths P z W).choose_spec.1
  old := (exists_lengths P z W).choose_spec.2.1
  unit := (exists_lengths P z W).choose_spec.2.2.1

theorem represent {j : ℕ} (hj : j ∈ W) :
    let b := make S P z hz ord W
    b.len (b.put j) = j :=
  (exists_lengths P z W).choose_spec.2.2.2 _ hj

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Book
end

/-! # Locality of every nonempty atom argument in the packed history -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing
open scoped Classical

private theorem pair_eq {m n : ℕ} {A : Type} (h : m = n)
    (i : Fin m × A) (j : Fin n × A) (e : HEq i j) : i.1.val = j.1.val ∧ i.2 = j.2 := by
  subst n
  rw [eq_of_heq e]
  exact ⟨rfl, rfl⟩

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k n : ℕ} {B' : ℝ}
    {u v : State S P a h z Δ D k B'}

theorem Same.atom_slot (e : u.Same v n) (hn : 4 ≤ n)
    {i : u.H.Atom u.g u.m} {j : v.H.Atom v.g v.m}
    (hu : u.H.anchor u.g u.m u.col i = u.v) (hv : v.H.anchor v.g v.m v.col j = v.v)
    (hk : u.q.atomKey u.g u.m u.col i = v.q.atomKey v.g v.m v.col j)
    (x : (History.kind S P z u.hz (u.kind i)).Span)
    (y : (History.kind S P z v.hz (v.kind j)).Span)
    (he : HEq x y) (hx : 0 < (History.kind S P z u.hz (u.kind i)).width x)
    (hy : 0 < (History.kind S P z v.hz (v.kind j)).width y) :
    u.q.portKey P u.g u.m u.i u.p.toPresentation u.v ((u.atomMap i hu).slot x hx) =
      v.q.portKey P v.g v.m v.i v.p.toPresentation v.v ((v.atomMap j hv).slot y hy) := by
  have hr := (Prod.mk.inj hk).2
  rcases i with i|⟨i, r⟩|i <;> rcases j with j|⟨j, t⟩|j <;>
    simp only [Navigation.role, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at hr
  · change B S.e at x y
    have eq : x = y := eq_of_heq he
    subst y
    exact e.oldMap_key hn hu hv hk x hx hy
  · exact e.match_key hn hu hv hk x y he
  · have hs := congrArg Prod.fst hk
    have hc := e.checkCount hn hu hv hs
    change Fin (Fintype.card (u.CheckRow i)) × Option (Fin P.b) at x
    change Fin (Fintype.card (v.CheckRow j)) × Option (Fin P.b) at y
    obtain ⟨b, l⟩ := x
    obtain ⟨c, r⟩ := y
    obtain ⟨h₁, h₂⟩ := pair_eq hc (b, l) (c, r) he
    change l = r at h₂
    subst r
    exact e.check_key hn hu hv hs b c h₁ l

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

/-!
# Equal local windows emit identical packed histories

Compact each of the three name dictionaries in its fixed order.
Raw key equality then gives equality of numerical labels and links.
The padding conventions agree also on unused keys and empty spans.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing History.Subround Navigation Finset
open scoped Classical

private theorem compact_extend {A T K Z : Type} [Fintype A] [Fintype T] [Encodable K] {e : ℕ}
    {f : A ↪ K} {g : T ↪ K} {hf : Fintype.card A ≤ 2 ^ e} {hg : Fintype.card T ≤ 2 ^ e}
    (h : univ.map f = univ.map g) (a : A → Z) (t : T → Z) (base : B e → Z)
    (he : ∀ i j, f i = g j → a i = t j) :
    Function.extend (compact f hf) a base = Function.extend (compact g hg) t base := by
  funext x
  by_cases hx : x ∈ Set.range (compact f hf)
  · obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, _, hj⟩ := mem_map.mp (h ▸ mem_map_of_mem f (mem_univ i))
    rw [(compact f hf).injective.extend_apply, compact_eq (hg := hg) h hj.symm,
      (compact g hg).injective.extend_apply]
    exact he i j hj.symm
  have hy : x ∉ Set.range (compact g hg) := by
    rintro ⟨j, rfl⟩
    obtain ⟨i, _, hi⟩ := mem_map.mp (h.symm ▸ mem_map_of_mem g (mem_univ j))
    exact hx ⟨i, compact_eq h hi⟩
  rw [Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hy]

private theorem extend_slot {F L X Y Z : Type} {s : ℕ} (a : L → History.Atom F)
    (index : ∀ i, (a i).Span ↪ B s) {i j : L} (e : i = j)
    (f : ∀ x, 0 < (a i).width x → X) (g : ∀ y, 0 < (a j).width y → Y)
    (p : X → Z) (q : Y → Z) (x : X) (y : Y) (he : p x = q y)
    (hs : ∀ b c, HEq b c → ∀ h h', p (f b h) = q (g c h')) (t : B s) :
    p (Function.extend (index i) (fun b => if h : 0 < (a i).width b then f b h else x) (fun _ => x) t) =
    q (Function.extend (index j) (fun c => if h : 0 < (a j).width c then g c h else y) (fun _ => y) t) := by
  subst j
  by_cases h : t ∈ Set.range (index i)
  · obtain ⟨b, rfl⟩ := h
    simp only [(index i).injective.extend_apply]
    by_cases hb : 0 < (a i).width b
    · rw [dif_pos hb, dif_pos hb]
      exact hs _ _ HEq.rfl _ _
    · simpa only [dif_neg hb] using he
  simpa only [Function.extend_apply' _ _ _ h] using he

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F}
  {a h z Δ D k n e l s d : ℕ} {B' : ℝ} {u v : State S P a h z Δ D k B'}

private theorem compact_val {A K : Type} [Fintype A] [Encodable K]
    (f : A ↪ K) (h : Fintype.card A ≤ 2 ^ e) (x : A) :
    (compact f h x).val = Navigation.index (univ.map f) (f x) := rfl

theorem visible_index (R : u.Room e) (x : Visible u.g u.m P u.H.units u.i u.p.toPresentation u.v) :
    (R.visible x).val = Navigation.index u.lists.2.2 (u.q.faceKey P u.H u.g u.m u.i u.p.toPresentation x.val) := by
  unfold Room.visible Navigation.visible lists Scheme.Posting.dictionaries
  erw [@compact_val]
  congr 3
  exact Subsingleton.elim _ _

private theorem Same.link (same : u.Same v n) (hn : 4 ≤ n) (R : u.Room e) (T : v.Room e)
    {x : PortMap.Port u.g u.m P u.H.units u.i u.p.toPresentation u.v}
    {y : PortMap.Port v.g v.m P v.H.units v.i v.p.toPresentation v.v}
    (he : u.q.portKey P u.g u.m u.i u.p.toPresentation u.v x =
      v.q.portKey P v.g v.m v.i v.p.toPresentation v.v y) :
    History.Packed.link R.hidden (x.map R.visible id, (0 : B d)) =
      History.Packed.link T.hidden (y.map T.visible id, (0 : B d)) := by
  have hs := same.lists hn
  rcases x with x|x <;> rcases y with y|y
  · have hv : R.visible x = T.visible y := by
      apply Fin.ext
      rw [visible_index, visible_index]
      exact congrArg₂ Navigation.index (congrArg (fun p => p.2.2) hs) (congrArg Prod.snd he)
    exact congrArg (fun i => (false, i, (0 : B d))) hv
  · exact (Bool.false_ne_true (congrArg Prod.fst he)).elim
  · exact (Bool.false_ne_true (congrArg Prod.fst he.symm)).elim
  · have hv : R.hidden x = T.hidden y :=
      compact_eq (congrArg (fun p => p.2.1) hs) (congrArg Prod.snd he)
    exact congrArg (fun i => (true, i, (0 : B d))) hv

theorem Same.packedCode (same : u.Same v n) (hn : 4 ≤ n) (R : u.Room e) (T : v.Room e)
    (names : History.Kind S P (S.e + 2) ↪ B l)
    (index : ∀ j : History.Kind S P (S.e + 2), (History.kind S P z u.hz j).Span ↪ B s)
    (old new : B d) :
    u.packedCode R names index old new = v.packedCode T names index old new := by
  have keys := same.lists hn
  apply Prod.ext
  · apply compact_extend (congrArg (fun p => p.2.1) keys)
    intro i j hij
    exact congrArg (fun x => if x.isRight then new else old) hij
  · unfold State.packedCode History.Packed.encode Room.atoms Navigation.atoms
    dsimp only
    refine compact_extend (congrArg Prod.fst keys) _ _ _ ?_
    intro i j hij
    have hu : u.H.anchor u.g u.m u.col i.val = u.v :=
      (anchor_eq _).trans (includeAtom u.hz i).property
    have hv : v.H.anchor v.g v.m v.col j.val = v.v :=
      (anchor_eq _).trans (includeAtom v.hz j).property
    have he := same.kind hn hu hv hij
    refine Prod.ext rfl (Prod.ext (congrArg names he) (funext fun q => ?_))
    refine extend_slot (History.kind S P z u.hz) index he
      (fun x h => ((u.atomMap i.val hu).slot x h).map R.visible id)
      (fun x h => ((v.atomMap j.val hv).slot x h).map T.visible id)
      (fun x => History.Packed.link R.hidden (x, (0 : B d)))
      (fun x => History.Packed.link T.hidden (x, (0 : B d)))
      (.inl 0) (.inl 0) rfl ?_ q
    intro x y hxy hx hy
    exact same.link hn R T (same.atom_slot hn hu hv hij x y hxy hx hy)

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

/-! # Local determination of a complete contraction record -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing History

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
    {u v : State S P a h z Δ D k B'} {m' d' h' e n : ℕ} {hz : 0 < z} {hle : Δ ≤ D}

theorem Same.localRecord (same : u.Same v n) (hn : 8 ≤ n) (b : Book S P z hz)
    (ru : u.Room e) (rv : v.Room e) (cap : ℕ)
    (α : u.Assignment hle (b.scheme m' d' h' e cap)) (β : v.Assignment hle (b.scheme m' d' h' e cap))
    (hindex : ∀ (x : Site (u.G.V × Cell a) (h - a)) (y : Site (v.G.V × Cell a) (h - a)),
      Window.Related u.env v.env 4 x.1 y.1 → intervalCode _ x.2 = intervalCode _ y.2 →
      α.index (u.v.1.1, u.v.2) (x.1.1, x.2) = β.index (v.v.1.1, v.v.2) (y.1.1, y.2))
    (ha : u.Ranked α) (hb : v.Ranked β) :
    u.localRecord b ru cap α = v.localRecord b rv cap β := by
  have hp := same.packedCode (by omega) ru rv b.names b.index (b.put (P.b * z)) (b.put z)
  have hf := same.fields hn α β (u.sizes b) (v.sizes b) (fun _ _ he => congrArg b.put he) hindex ha hb
  exact Prod.ext rfl (Prod.ext hf (congrArg (Dense.encode cap) hp))

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

/-! # Posting a contracted host from its local histories -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing History History.Subround
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
  {hz : 0 < z} {e m' d' h' : ℕ}
  (u : State S P a h z Δ D k B') (b : Book S P z hz) (r : u.Room e) (cap : ℕ)
  (hle : Δ ≤ D)

abbrev allocate (host : Site u.G.V (h - a) ↪ B m') (block : Cell a ↪ B h')
    (slot : Site u.G.V (h - a) → Site u.G.V (h - a) → B d') :
    u.Assignment hle (b.scheme m' d' h' e cap) :=
  ⟨host, block, slot, fun v => (r.recenter v).visible⟩

variable {hle} (A : u.Assignment hle (b.scheme m' d' h' e cap)) (nav : B m' → B d' → B m')

abbrev output := Post.write b.menu (Dense.unpack (m := e) cap) nav (u.records b r cap A)

/-- The bounds necessary to store this family of local histories. -/
structure Ready : Prop where
  seat : ∀ v, A.seat v = (r.recenter v).visible
  sizes : ∀ j, b.len (b.put (u.p.toPresentation.borderWidth j)) = u.p.toPresentation.borderWidth j
  hop : ∀ v w, w ∈ (u.G.project a u.ha Δ D hle).C v → nav (A.host v) (A.index v w) = A.host w
  neutral : ∀ v, u.G.diagram.arity v = 0 → ∀ x, Transcript.sample (u.G.diagram.table v) x = 1
  budget : ∀ v, b.overhead e + (u.recenter v).inherited b.ord ≤ cap

private theorem offsets {e : ℕ} (w : B e → ℕ) {x y : B e} (he : x = y)
    {n : ℕ} (i : Fin n) (hx : n = w x) (hy : n = w y) :
    (⟨x, i.cast hx⟩ : Σ j, Fin (w j)) = ⟨y, i.cast hy⟩ := by subst y; rfl

namespace Ready

variable {u b r cap A nav} (H : Ready u b r cap A nav)

include H in
theorem emitted : A.Emitted (u.sizes b) nav (u.records b r cap A) := by
  refine A.emitted _ _ _ b.zero ?_ (A.end_nav nav H.hop)
  rintro (j|j)
  · exact H.sizes j
  · exact b.unit

include H in
theorem ranked : u.Ranked A := by
  intro v j
  rw [H.seat v]
  exact visible_index (r.recenter v) j

local notation "Z" => b.scheme m' d' h' e cap
local notation "out" => u.output b r cap A nav
local notation "len" => H.emitted.lengths

include H in
set_option maxHeartbeats 800000 in
theorem agrees : A.Agrees len u.hz := by
  apply H.emitted.agrees
  intro v t
  rw [u.record_at b r cap A v]
  let u' := u.recenter v
  let r' := r.recenter v
  let w := fun j => (Z).width out (A.vertex v, j)
  change b.menu.decode w (Dense.unpack (m := e) cap (u'.data b r' cap)) t = _
  rw [u'.unpack_data b r' cap (H.budget v)]
  have ho (j : Visible u.g u.m P u.H.units u.i u.p.toPresentation v) :
      w (r'.visible j) = visibleWidth u.g u.m P u.i u.p.toPresentation z j.val := by
    rw [show r'.visible = A.seat v from (H.seat v).symm]
    exact A.length_at len v j
  let pin := A.pin len u.hz v
  have hp (j : Visible u.g u.m P u.H.units u.i u.p.toPresentation v)
      (k : Fin (visibleWidth u.g u.m P u.i u.p.toPresentation z j.val)) :
      pin (visibleBits u.g u.m P u.H.units u.hz u.i u.p.toPresentation v ⟨j, k⟩) =
        ⟨r'.visible j, k.cast (ho j).symm⟩ := by
    refine (A.pin_at len u.hz v j k).trans ?_
    exact offsets w (congrArg (· j) (H.seat v)) k _ _
  exact u'.bundle.decode b.names b.index r'.visible (u'.hiddenSize (b.put (P.b * z)) (b.put z))
    b.len w b.zero (u'.hiddenSize_spec _ _ b.len b.old b.unit) ho pin hp H.neutral r'.atoms r'.hidden t

include H in
def posting : (Z).Posting out (HostNet.contracted (u.G.project a u.ha Δ D hle) u.g u.m u.hz hle u.i) :=
  A.posting len u.hz H.agrees hle

theorem floor {w : ℕ} (hw : ∀ j, w ≤ u.p.toPresentation.borderWidth j) :
    ∀ j, w ≤ H.posting.toPresentation.borderWidth j :=
  H.emitted.floor u.hz H.agrees hw

theorem palette (W : Finset ℕ) (hw : ∀ j, u.p.toPresentation.borderWidth j ∈ W) :
    ∀ j, H.posting.toPresentation.borderWidth j ∈ W := by
  let p' := A.presentation len u.hz H.agrees
  intro j
  let x : p'.BorderBit := ⟨j, ⟨0, j.property.1⟩⟩
  obtain ⟨t, ht⟩ := u.p.toPresentation.exteriorBits.surjective (p'.exteriorBits x)
  have h := (H.emitted.boundary u.hz H.agrees (p'.exteriorBits x)).1
  rw [p'.border_pin, ← ht] at h
  have h := h.trans (congrArg (fun q : S.Pin u.r => S.width u.r q.1) (u.p.toPresentation.border_pin t))
  exact Eq.mp (congrArg (· ∈ W) h.symm) (hw t.1)

include H in
theorem stored (v : Site u.H.V (h - a)) :
    Dense.used (Post.order d' e b.d cap ((out (A.vertex v).1).2 (A.vertex v).2.1)).val ≤
      (Post.headerFmt d' e b.d).width + b.overhead e + (u.recenter v).inherited b.ord := by
  let u' := u.recenter v
  let r' := r.recenter v
  let p := u'.bundle.packed b.names b.index r'.visible (u'.hiddenSize (b.put (P.b * z)) (b.put z))
  let q := u'.localRecord b r' cap A
  have h := u'.stored b.ord p (fun _ => rfl) r'.atoms r'.hidden (H.budget v) q rfl
  change Dense.used (Post.order d' e b.d cap ((Post.record _ _ _ _).serial
    (u.records b r cap A (A.vertex v).1 (A.vertex v).2.1))).val ≤ _
  rw [u.record_at]
  exact h.2

end Ready
end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

/-!
# Amortizing the length of a contraction history

Charge an old table name just once against its occurrence's current
and retired ports. In particular, the previous maximum name length
is not multiplied by the number of contributing stations.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Packing
open scoped Classical

namespace Packing.HostNet

variable {F T : Type} {x y : Wire} {L : Fringe x y T} {h u : ℕ} (G : HostNet F L h u)

theorem active_floor (he : ∀ t, u ≤ G.tetherLoad (G.far t)) (w : G.V × Cell h)
    (hp : 0 < G.tetherLoad w + degree G.pair w * u) : u ≤ G.footprint w := by
  by_cases hx : G.tetherLoad w = 0
  · have hh : 0 < degree G.pair w := by
      by_contra! hz
      simp [hx, Nat.eq_zero_of_le_zero hz] at hp
    have := Nat.le_mul_of_pos_left u hh
    unfold footprint
    omega
  · have hf : ∃ t, G.far t = w := by
      by_contra! hn
      have hv : (G.tetherLoad w : ℝ) = 0 := by
        rw [tetherLoad, port_load]
        change push G.far (fun _ => 1) w = 0
        simp [push, hn]
      exact hx (Nat.cast_eq_zero.mp hv)
    obtain ⟨t, rfl⟩ := hf
    have := he t
    unfold footprint
    omega

theorem arity_active [Fintype T] (v : G.diagram.V) (hv : 0 < G.diagram.arity v) :
    0 < G.tetherLoad (G.units.place v) + degree G.pair (G.units.place v) * u := by
  let w := G.units.place v
  have ht : (G.diagram.arity v : ℝ) ≤ push G.units.place (fun i => (G.diagram.arity i : ℝ)) w := by
    unfold push
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => by split_ifs <;> positivity) (Finset.mem_univ v))
    simp [w]
  have he := G.load_eq w
  simp only [load, Prod.mk.eta] at he
  have hp : (0 : ℝ) < (G.diagram.arity v : ℝ) := Nat.cast_pos.mpr hv
  have h : 0 < (G.tetherLoad w : ℝ) + degree G.pair w * (u : ℝ) := by linarith only [ht, he, hp]
  exact_mod_cast h

end Packing.HostNet

namespace Assembly.State
open Coloring History

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B') (o : B S.ℓ ≃ B S.ℓ) (unit cost : ℕ)

def Charged := ∀ w : u.G.V × Cell h, 0 < u.G.tetherLoad w + degree u.G.pair w * (P.b * z) →
  Dense.used (o ((u.r (u.p.host w.1)).2 (u.p.block w.2))).val * unit ≤ cost * u.G.footprint w

variable {o unit cost} (hc : Δ ≤ D)

local notation "pr" => u.G.project a u.ha Δ D hc
local notation "Q" => HostNet.contracted pr u.g u.m u.hz hc u.i

theorem inherited_charge (tag : u.Charged o unit cost) (hu : 0 < unit) :
    u.inherited o * unit ≤ cost * (Q).footprint ((pr).place u.v) := by
  let c : ℝ := (cost : ℝ) / unit
  have hc' : 0 ≤ c := by unfold c; positivity
  have hu' : (0 : ℝ) < unit := Nat.cast_pos.mpr hu
  let mass (p : u.H.V × Cell (h - a)) := c * (u.H.footprint p : ℝ)
  have hh := u.inherited_le o mass (fun t => mul_nonneg hc' (Nat.cast_nonneg _)) (by
    intro v hv
    let w := u.G.units.place v
    have ht := tag w (u.G.arity_active v hv)
    rw [oldTag, u.p.vertex_eq]
    change (Dense.used (o ((u.r (u.p.host w.1)).2 (u.p.block w.2))).val : ℝ) ≤
      (cost : ℝ) / unit * (u.G.regroup a u.ha).footprint (splitAddr u.G.V a u.ha w)
    rw [u.G.regroup_footprint, div_mul_eq_mul_div, le_div_iff₀ hu']
    exact_mod_cast ht)
  have hf := HostNet.footprint_route pr u.g u.m u.hz hc u.i u.v
  have hm : push (fun t => u.g.route u.m u.col t.1 t.2) mass u.v ≤ c * (Q).footprint ((pr).place u.v) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hf hc')
    have ee := push_div (Function.uncurry (u.g.route u.m u.col))
      (fun t => (u.H.footprint t : ℝ)) c⁻¹ u.v
    simp only [div_inv_eq_mul, mul_comm _ c] at ee
    exact ee.le
  have hh := hh.trans hm
  rw [show c = (cost : ℝ) / unit from rfl, div_mul_eq_mul_div, le_div_iff₀ hu'] at hh
  exact_mod_cast hh

theorem inherited_bound (tag : u.Charged o unit cost) (hu : 0 < unit) (B : ℕ)
    (hm : (Q).mass ≤ u.L.cap) (hl : ∀ v i, (Q).load v i ≤ (B : ℝ) * unit) :
    u.inherited o ≤ cost * (2 ^ u.L.discount * B) := by
  let w := (pr).place u.v
  have hp : (Q).footprint w ≤ 2 ^ u.L.discount * B * unit := by
    have he := ((Q).footprint_le hm w).trans (mul_le_mul_of_nonneg_left (hl w.1 w.2) (by positivity))
    rw [← mul_assoc] at he
    exact_mod_cast he
  apply Nat.le_of_mul_le_mul_right _ hu
  rw [mul_assoc]
  exact (u.inherited_charge hc tag hu).trans (Nat.mul_le_mul_left _ hp)

end Assembly.State
end OAI.LinearAlgebra.MatrixExponent
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Assembly.History.BoardPush -/

/-!
# A short dictionary input at a child occurrence

An interval code and group index specify the occurrence within the
parent. Equality tests on the surrounding addresses are encoded in
the common mask. No global host name enters the dictionary.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Window.Tile
open Coloring

abbrev radius (d : ℕ) := (d + 1) * 8
abbrev mask (d n k : ℕ) := Format.vec (radius d + (n + 1)) (.vec k (.vec (radius d + (n + 1)) .bit))
abbrev word (d a n k : ℕ) (A : Format) :=
  Format.pair .bit (.pair .bit (.pair (.addr a)
    (.pair (.addr (n + 1)) (.pair (mask d n k) (.vec (radius d) A)))))

abbrev incoming (m d a n k : ℕ) (A : Format) :=
  Format.pair (.vec (m + (n + 1)) .bit) (.pair .bit
    (.pair (.vec m (mask d n k)) (Fmt.groups m d a (.vec (radius d) A))))

variable {m d a n k : ℕ} {A : Format}

def tile (x : (incoming m d a n k A).obj) (v : B (m + (n + 1))) (b : B a) : (word d a n k A).obj :=
  let p := Match.rowIndex m (n + 1) v
  (x.1 v, x.2.1, b, p.2, x.2.2.1 p.1, (x.2.2.2 p.1).2 b)

def bank (live : B (m + (n + 1)) → Bool) (col : Bool) (nav : (Neighborhood.Rows (m + (n + 1)) k).obj)
    (x : (Fmt.groups m d a A).obj) : (incoming m d a n k A).obj :=
  (live, col, Child.mask (Neighborhood.walks 8 (fun v => (x v).1)) nav, reads 8 x)

theorem width : (word d a n k A).width = 2 + a + (n + 1) +
    2 ^ (radius d + (n + 1)) * (2 ^ k * 2 ^ (radius d + (n + 1))) + 2 ^ (radius d) * A.width := by
  simp only [word, mask, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit, Format.width_addr (n + 1)]
  ring

def atHost (p : B m × B a) (label : B (n + 1)) : B (m + (n + 1)) :=
  (Match.rowIndex m (n + 1)).symm (p.1, label)

theorem tile_at (x : (incoming m d a n k A).obj) (p : B m × B a) (label : B (n + 1)) :
    tile x (atHost p label) p.2 =
      (x.1 (atHost p label), x.2.1, p.2, label, x.2.2.1 p.1, (x.2.2.2 p.1).2 p.2) := by
  simp only [tile, atHost, Equiv.apply_symm_apply]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Window.Tile
end

/-! # One shared dictionary gate per child and group -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Window.Tile
open Coloring
open scoped Classical

variable {F : Type} [Field F] {u m d a n k : ℕ} {A H : Format} {L : Set (Table F)}

theorem project_const {f : A.obj → H.obj}
    (hf : ∀ i, (∃ j, ∀ x, H.code (f x) i = A.code x j) ∨ ∃ b, ∀ x, H.code (f x) i = b) :
    Circuit F A H f (A.width + 34 * H.width) := by
  have h : Install.Depends (H.code ∘ f ∘ A.code.symm) 1 := by
    intro i
    rcases hf i with ⟨j, hj⟩ | ⟨b, hb⟩
    · refine ⟨{j}, by simp, fun x y e => ?_⟩
      simpa only [Function.comp_apply, hj, Equiv.apply_symm_apply] using e j (by simp)
    · exact ⟨∅, by simp, fun x y _ => (hb _).trans (hb _).symm⟩
  exact h.bnet F

abbrev output (m a n : ℕ) (H : Format) := Format.vec (m + (n + 1)) (.vec a H)

private theorem prepare :
    Circuit F (incoming m d a n k A) (output m a n (word d a n k A)) tile
      ((incoming m d a n k A).width + 34 * (output m a n (word d a n k A)).width) := by
  apply project_const
  rintro ⟨v, b, i | i | i | i | i | i⟩
  · exact .inl ⟨.inl (v, i), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inl i), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr a).code b i, fun _ => rfl⟩
  · exact .inr ⟨(Format.addr (n + 1)).code (Match.rowIndex m (n + 1) v).2 i, fun _ => rfl⟩
  · exact .inl ⟨.inr (.inr (.inl ((Match.rowIndex m (n + 1) v).1, i))), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inr (.inr ((Match.rowIndex m (n + 1) v).1, .inr (b, i)))), fun _ => rfl⟩

def cost (m d a n k : ℕ) (A H : Format) :=
  4 * (incoming m d a n k A).width +
    2 ^ (m + (n + 1)) * 2 ^ a * (1 + 137 * (word d a n k A).width + H.width)

def gate (F : Type) [Field F] (g : (word d a n k A).obj → H.obj) :=
  lookup F (word d a n k A) H (fun x y => if g x = y then 1 else 0)

theorem computes (hu : 3 ≤ u) (g : (word d a n k A).obj → H.obj)
    (fit : (word d a n k A).width + H.width ≤ u) (allowed : gate F g ∈ L) :
    Map F u L (incoming m d a n k A) (output m a n H)
      (fun x v b => g (tile x v b)) (cost m d a n k A H) := by
  have one : Map F u L (word d a n k A) H g (1 + (word d a n k A).width + H.width) :=
    Kernel.lookup fit allowed
  have run := Map.vec _ (fun _ : B (m + (n + 1)) => Map.vec _ (fun _ : B a => one))
  refine ((Map.circuit hu prepare).comp run).mono ?_
  simp only [cost, output, Format.width_vec]
  exact le_of_eq (by ring)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Window.Tile
end

/-!
# Printing child records from their parent bank

The walk table and the mask of address coincidences are computed once
per host. Eight grouped reads share the long addresses across all groups.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Window.Tile

open Coloring

abbrev raw (m d a n k : ℕ) (A : Format) :=
  Format.pair (.vec (m + (n + 1)) .bit) (.pair .bit
    (.pair (Neighborhood.Rows (m + (n + 1)) k) (Fmt.groups m d a A)))

def bankCost (m d a n k : ℕ) (A : Format) (v N t : ℕ) :=
  24 * (raw m d a n k A).width +
    4 * (2 ^ m * (100 + (m + 2 ^ radius d)) ^ 20 + 2 ^ (m + (n + 1)) * (100 + t) ^ 40) + 9 * readCost m d v N

variable {F : Type} [Field F] {u m d a n k v N t : ℕ} {L : Set (Table F)} {A H : Format}

def fill (x : (raw m d a n k A).obj) : (incoming m d a n k A).obj :=
  bank x.1 x.2.1 x.2.2.1 x.2.2.2

variable {I : Type*} (hu : 3 ≤ u) (ht : Access F u L (m + d) v N)
    (cap : 2 ^ a * (Walks 8 d A).width ≤ v)
    (hm : m + (n + 1) ≤ t) (hq : 2 ^ (radius d + (n + 1)) ≤ t) (hk : 2 ^ k ≤ t)
    (X : I → (raw m d a n k A).obj)
    (recip : ∀ i, Fmt.Reciprocal (.vec a A) (X i).2.2.2)

include hu ht cap hm hq hk recip

theorem bank_net :
    Computes F u L (raw m d a n k A) (incoming m d a n k A) X (fill ∘ X) (fun _ => 1)
      (bankCost m d a n k A v N t) := by
  let R := raw m d a n k A
  let T := Format.vec (m + (n + 1)) .bit
  let W := Neighborhood.Rows m d
  let C := Neighborhood.Rows (m + (n + 1)) k
  let G := Fmt.groups m d a A
  let M := Format.pair T (.pair .bit (.pair (.pair W C) G))
  let nav (x : R.obj) : W.obj := fun i => (x.2.2.2 i).1
  let prepare (x : R.obj) : M.obj := (x.1, x.2.1, (nav x, x.2.2.1), x.2.2.2)
  have pre : Circuit F R M prepare (R.width + 2 * M.width) := by
    let idx : M.pins → R.pins
      | .inl i => .inl i
      | .inr (.inl i) => .inr (.inl i)
      | .inr (.inr (.inl (.inl (i, j)))) => .inr (.inr (.inr (i, .inl j)))
      | .inr (.inr (.inl (.inr i))) => .inr (.inr (.inl i))
      | .inr (.inr (.inr i)) => .inr (.inr (.inr i))
    exact Circuit.project idx (by rintro x (i | i | (⟨i, j⟩ | i) | i) <;> rfl)
  obtain ⟨s, hs, h₁⟩ := Neighborhood.cheap_walks F m d 8 (by decide)
  obtain ⟨p, hp, h₂⟩ := Child.cheap_mask F hm hq hk
  have run := (hs.par (Circuit.id F C)).comp hp
  have moves := reads_net hu ht (fun i => (X i).2.2.2) recip cap
  have mask := Computes.of_map (x := fun i => (nav (X i), (X i).2.2.1))
    (Map.circuit (L := L) hu run) (fun _ => rfl)
  have live := Computes.of_map (x := fun i => (X i).1)
    (Map.circuit (L := L) hu (Circuit.id F T)) (fun _ => rfl)
  have col := Computes.of_map (x := fun i => (X i).2.1)
    (Map.circuit (L := L) hu (Circuit.id F .bit)) (fun _ => rfl)
  have post := live.par (col.par (mask.par moves))
  have done := (Computes.of_map (x := X) (Map.circuit hu pre) (fun _ => rfl)).comp post
  simp only [one_mul] at done
  refine done.mono ?_
  have hr : R.width = T.width + Format.bit.width + C.width + G.width := by
    simp only [R, raw, T, C, G, Format.width_pair]
    omega
  have hd : M.width = R.width + W.width := by
    simp only [M, Format.width_pair, hr]
    omega
  have hv : W.width ≤ G.width := by
    unfold W G Neighborhood.Rows Fmt.groups Fmt.bank
    simp only [Format.width_vec, Format.width_pair]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  change _ ≤ 24 * R.width + 4 * (2 ^ m * (100 + (m + 2 ^ ((d + 1) * 8))) ^ 20 +
    2 ^ (m + (n + 1)) * (100 + t) ^ 40) + 9 * readCost m d v N
  omega

theorem print_net (g : (word d a n k A).obj → H.obj)
    (fit : (word d a n k A).width + H.width ≤ u) (ok : gate F g ∈ L) :
    Computes F u L (raw m d a n k A) (output m a n H) X
      (fun i w j => g (tile (fill (X i)) w j)) (fun _ => 1)
      (bankCost m d a n k A v N t + cost m d a n k A H) := by
  have b := bank_net hu ht cap hm hq hk X recip
  have p := Computes.of_map (x := fill ∘ X) (y := fun i w j => g (tile (fill (X i)) w j))
    (computes hu g fit ok) (fun _ => rfl)
  simpa only [mul_one] using b.comp p

end OAI.LinearAlgebra.MatrixExponent.Assembly.Window.Tile
end

/-! # Comparing local windows from gathered records and child masks -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Window

open Coloring

variable {V W X : Type} {A : Format} {d h e ℓ a m m' k t r : ℕ}

/-- The group coordinate stays fixed along each walk. The record
decoders are common to all host names and both environments. -/
structure View (α : Env V X d h e ℓ) (loc : V ↪ B m × B a) (T : (Fmt.groups m d a A).obj)
    (D : A.obj → (Match.Input d h e e ℓ).obj) (R : A.obj → B h → B e → Option (B d))
    (Z : A.obj → X) : Prop where
  nav : ∀ v j, loc (α.nav v j) = ((T (loc v).1).1 j, (loc v).2)
  data : ∀ v, α.data v = D ((T (loc v).1).2 (loc v).2)
  recv : ∀ v, α.recv v = R ((T (loc v).1).2 (loc v).2)
  extra : ∀ v, α.extra v = Z ((T (loc v).1).2 (loc v).2)

variable {α : Env V X d h e ℓ} {β : Env W X d h e ℓ} {loc : V ↪ B m × B a} {loc' : W ↪ B m' × B a}
  {T : (Fmt.groups m d a A).obj} {T' : (Fmt.groups m' d a A).obj}
  {D : A.obj → (Match.Input d h e e ℓ).obj} {R : A.obj → B h → B e → Option (B d)} {Z : A.obj → X}
  (H : View α loc T D R Z) (H' : View β loc' T' D R Z)

include H in
theorem View.node (p : List (B d)) :
    loc (α.node p) = (visit (fun v => (T v).1) (loc α.root).1 p, (loc α.root).2) := by
  induction p with
  | nil => rfl
  | cons j p ih => rw [show α.node (j :: p) = α.nav (α.node p) j from rfl, H.nav, ih]; rfl

variable {b : (Neighborhood.Rows (m + t) k).obj} {b' : (Neighborhood.Rows (m' + t) k).obj}
  (hmask : Child.mask (Neighborhood.walks r (fun v => (T v).1)) b (loc α.root).1 =
    Child.mask (Neighborhood.walks r (fun v => (T' v).1)) b' (loc' β.root).1)

include H H' hmask

theorem View.index_agree {v v' : V} {w w' : W} (hv : Related α β r v w)
    (hv' : Related α β r v' w') (i j : B t) :
    Child.index b ((Match.rowIndex m t).symm ((loc v).1, i)) ((Match.rowIndex m t).symm ((loc v').1, j)) =
      Child.index b' ((Match.rowIndex m' t).symm ((loc' w).1, i))
        ((Match.rowIndex m' t).symm ((loc' w').1, j)) := by
  obtain ⟨p, hp, rfl, rfl⟩ := hv
  obtain ⟨q, hq, rfl, rfl⟩ := hv'
  simp only [H.node, H'.node]
  exact Child.index_agree hmask hp hq i j

theorem View.agree (hself : ∀ i, b i 0 = i) (hself' : ∀ i, b' i 0 = i)
    (hr : (reads r T (loc α.root).1).2 (loc α.root).2 =
      (reads r T' (loc' β.root).1).2 (loc' β.root).2) : Agree α β r := by
  have recs (p : List (B d)) (hp : p.length ≤ r) :
      (T (loc (α.node p)).1).2 (loc (α.node p)).2 =
      (T' (loc' (β.node p)).1).2 (loc' (β.node p)).2 := by
    obtain ⟨i, hi⟩ := Child.visit_slot p hp
    simpa only [reads, hi, H.node, H'.node] using congrFun hr i
  refine ⟨fun p q hp hq => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [← loc.injective.eq_iff, ← loc'.injective.eq_iff]
    simp only [H.node, H'.node, Prod.mk.injEq, and_true]
    exact Child.visit_agree hmask hp hq hself hself'
  · rw [H.data, H'.data, recs p hp]
  · rw [H.recv, H'.recv, recs p hp]
  · rw [H.extra, H'.extra, recs p hp]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Window
end

/-!
# The window input for a grouped contraction

The host record keeps the original pattern codes, the local selectors
and one matching input. The latter contains the neighboring interval
labels, with no long host name in a block record.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Window
open Coloring Packing

variable {F : Type} (S : Scheme F) (a n b : ℕ)

abbrev Tags := Format.vec S.m (.vec a (.vec n (.addr (n + 1))))
abbrev Fields := Format.pair S.format
  (.pair (Tags S a n) (.pair (.vec n .bit) (Branches.format S.m a (n + S.e) b)))

abbrev Source := Format.pair (.vec n (.addr S.ℓ)) (.pair (.vec (n + S.e) (.addr b))
  (Match.Input S.d n S.e S.e (n + 1)))

def gather (order : B a → B n → B S.h) (x : (Fields S a n b).obj) :
    (Fmt.groups S.m S.d a (Source S n b)).obj :=
  fun v =>
    let nav := (x.1 v).1
    (nav, fun i =>
      let atom j := (x.1 v).2 (order i j)
      (atom, fun j => x.2.2.2 ((v, i), j), x.2.2.1,
       fun j => (x.2.1 v i j, (S.decode (atom j)).outgoing),
       fun j w => x.2.1 (nav w) i j))

variable {n b}

def matching (x : (Source S n b).obj) := x.2.2

def receiving (x : (Source S n b).obj) (j : B n) (i : B S.e) :=
  ((S.decode (x.1 j)).peer 0 i).map Prod.fst

def detail [Field F] (P : Gadget F) (x : (Source S n b).obj) :
    Scheme.Posting.Detail S (ChoiceTag P) n :=
  (x.1, fun j => Branches.read P (x.2.1 j))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Window
end

/-!
# Forming the grouped window records

Use one exchange for all neighboring labels. Pattern decoding is local
to one old occurrence. The other operations only copy or permute bits.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Window
open Coloring
open scoped Classical

variable {F : Type} (S : Scheme F) (a n b : ℕ)

abbrev Outgoing := Format.vec S.e (.pair .bit (.pair (.addr S.d) (.addr S.e)))
abbrev LabelSet := Format.vec a (.vec n (.addr (n + 1)))
private abbrev ByBlock (A : Format) := Format.vec S.m (.vec a (.vec n A))
private abbrev Remote := Format.vec S.m (.vec S.d (LabelSet a n))

def labelBank (x : (Fields S a n b).obj) : (Fmt.bank S.m S.d (LabelSet a n)).obj :=
  fun i => ((x.1 i).1, x.2.1 i)

def collectCost (v N p : ℕ) :=
  gatherCost S.m S.d v N + 100 * ((Fields S a n b).width + (Fmt.groups S.m S.d a (Source S n b)).width)
    + 2 ^ S.m * 2 ^ a * 2 ^ n * p

variable [Field F] {u v N p : ℕ} {L : Set (Table F)} {I : Type*}

def outgoingGate : Table F :=
  letI : DecidableEq (Outgoing S).obj := Classical.typeDecidableEq _
  lookup F (.addr S.ℓ) (Outgoing S) (fun i y => if (S.decode i).outgoing = y then 1 else 0)

theorem map_outgoing (fit : S.ℓ + (Outgoing S).width ≤ u) (ok : outgoingGate S ∈ L) :
    Map F u L (.addr S.ℓ) (Outgoing S) (fun i => (S.decode i).outgoing)
      (1 + S.ℓ + (Outgoing S).width) := by
  have hw : (Format.addr S.ℓ).width + (Outgoing S).width ≤ u := by rwa [Format.width_addr]
  have hg := Kernel.lookup hw ok
  rw [Format.width_addr] at hg
  exact hg

/-- The arbitrary function in the hypothesis is evaluated on one old
pattern code, independently of the number of hosts and blocks. -/
theorem computes_gather (hu : 3 ≤ u) (ht : Access F u L (S.m + S.d) v N)
    (cap : (LabelSet a n).width ≤ v)
    (out : Map F u L (.addr S.ℓ) (Outgoing S) (fun i => (S.decode i).outgoing) p)
    (order : B a → B n → B S.h) (X : I → (Fields S a n b).obj)
    (recip : ∀ i, Fmt.Reciprocal (LabelSet a n) (labelBank S a n b (X i))) :
    Computes F u L (Fields S a n b) (Fmt.groups S.m S.d a (Source S n b))
      X (gather S a n b order ∘ X) (fun _ => 1) (collectCost S a n b v N p) := by
  let A := Fields S a n b
  let H := Fmt.bank S.m S.d (LabelSet a n)
  let C := ByBlock S a n (.addr S.ℓ)
  let O := ByBlock S a n (Outgoing S)
  let R := Remote S a n
  let D := Fmt.groups S.m S.d a (Source S n b)
  have label : Circuit F A H (labelBank S a n b) (A.width + 2 * H.width) := by
    let pins : H.pins → A.pins
      | (i, .inl t) => .inl (i, .inl t)
      | (i, .inr t) => .inr (.inl (i, t))
    apply Circuit.project pins
    rintro x ⟨i, t|t⟩ <;> rfl
  let pattern (x : A.obj) : C.obj := fun i j k => (x.1 i).2 (order j k)
  have locate : Circuit F A C pattern (A.width + 2 * C.width) :=
    Circuit.project (fun z => .inl (z.1, .inr (order z.2.1 z.2.2.1, z.2.2.2))) (fun _ _ => rfl)
  have expand : Map F u L C O (fun x i j k => (S.decode (x i j k)).outgoing)
      (2 ^ S.m * (2 ^ a * (2 ^ n * p))) :=
    Map.vec _ fun _ => Map.vec _ fun _ => Map.vec _ fun _ => out
  let Y := labelBank S a n b ∘ X
  have relay := (Computes.of_map (x := X) (y := Y) (Map.circuit (L := L) hu label) (fun _ => rfl)).comp
    (gather_neighbors (LabelSet a n) hu ht cap Y recip)
  have keep := Computes.of_map (x := X) (y := X) (Map.circuit (L := L) hu (Circuit.id F A)) (fun _ => rfl)
  have localMap := (Map.circuit hu locate).comp expand
  have middle := keep.pair hu ((Computes.of_map (x := X) localMap (fun _ => rfl)).pair hu relay)
  let W := Format.pair A (.pair O R)
  let join (x : W.obj) : D.obj := fun i =>
    ((x.1.1 i).1, fun j =>
      (pattern x.1 i j, fun t => x.1.2.2.2 ((i, j), t), x.1.2.2.1,
       fun k => (x.1.2.1 i j k, x.2.1 i j k), fun k w => x.2.2 i w j k))
  have post : Circuit F W D join (W.width + 2 * D.width) := by
    let pins : D.pins → W.pins
      | (i, .inl s) => .inl (.inl (i, .inl s))
      | (i, .inr (j, .inl (k, s))) => .inl (.inl (i, .inr (order j k, s)))
      | (i, .inr (j, .inr (.inl (t, s)))) => .inl (.inr (.inr (.inr ⟨((i, j), t), s⟩)))
      | (_, .inr (_, .inr (.inr (.inl s)))) => .inl (.inr (.inr (.inl s)))
      | (i, .inr (j, .inr (.inr (.inr (.inl (k, .inl s)))))) => .inl (.inr (.inl (i, j, k, s)))
      | (i, .inr (j, .inr (.inr (.inr (.inl (k, .inr s)))))) => .inr (.inl (i, j, k, s))
      | (i, .inr (j, .inr (.inr (.inr (.inr (k, w, s)))))) => .inr (.inr (i, w, j, k, s))
    apply Circuit.project pins
    rintro x ⟨i, s | ⟨j, ⟨k, s⟩ | ⟨t, s⟩ | s | ⟨k, s | s⟩ | ⟨k, w, s⟩⟩⟩ <;> rfl
  have H' := middle.comp (Computes.of_map (Map.circuit hu post) (y := gather S a n b order ∘ X)
    (fun _ => rfl))
  simp only [one_mul] at H'
  refine H'.mono ?_
  have hsize : H.width + C.width + O.width + R.width ≤ D.width := by
    simp only [H, C, O, R, D, Remote, LabelSet, ByBlock, Fmt.groups, Fmt.bank, Source,
      Match.Input, Fmt.occ, Outgoing, Format.width_vec, Format.width_pair]
    ring_nf
    omega
  change _ ≤ gatherCost _ _ _ _ + 100 * (A.width + D.width) + _
  rw [show W.width = A.width + (O.width + R.width) by simp only [W, Format.width_pair]]
  simp only [mul_assoc, A]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Window
end

/-!
# Reading a state from its window tape

The block permutation and the letter decoders are common to all terms.
The state supplies the chosen grouping, color and selectors.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing Window
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B')
  (order : B a → B (h - a) → B S.h) (x : (Fields S a (h - a) b).obj)

structure Supplied : Prop where
  old : x.1 = u.r
  closed : ∀ v j, (u.r (u.p.host v)).1 j ∈ Set.range u.p.host
  index : ∀ v i, order (cellIndex a v) i = u.p.block ((splitCell a u.ha).symm (v, (cellIndex _).symm i))
  label : ∀ v i j, x.2.1 (u.p.host v) (cellIndex a i) j =
    Scheme.Posting.label a u.g (v, i) ((cellIndex _).symm j)
  color : ∀ i, x.2.2.1 i = decide (thick u.m.color ((cellIndex _).symm i))
  choice : ∀ v i, Branches.read P (x.2.2.2 (u.p.placeGroup a v, i)) = u.selector (v, i)

variable {u order x} (hs : u.Supplied order x)
include hs

theorem Supplied.navigate (v : u.G.V) (j : B S.d) :
    u.p.host (u.p.nav v j) = (u.r (u.p.host v)).1 j := by
  have h : ∃ w, u.p.host w = (u.r (u.p.host v)).1 j := hs.closed v j
  rw [Scheme.Posting.nav, dif_pos h]
  exact h.choose_spec

theorem Supplied.view :
    Window.View u.env (u.p.placeGroup a) (Window.gather S a (h - a) b order x)
      (Window.matching S) (Window.receiving S) (Window.detail S P) := by
  let tape := Window.gather S a (h - a) b order x
  have layer v i j : ((tape (u.p.host v)).2 (cellIndex a i)).1 j =
      (u.r (u.p.host v)).2 (u.p.block ((splitCell a u.ha).symm (i, (cellIndex _).symm j))) := by
    change (x.1 (u.p.host v)).2 (order (cellIndex a i) j) = _
    rw [hs.old, hs.index]
  constructor
  · rintro ⟨v, i⟩ j
    change (u.p.host (u.p.nav v j), cellIndex a i) = ((x.1 (u.p.host v)).1 j, cellIndex a i)
    rw [hs.old, hs.navigate]
  · rintro ⟨v, i⟩
    change u.p.records a u.ha u.g u.m.color (v, i) =
      (x.2.2.1, fun j => (x.2.1 (u.p.host v) (cellIndex a i) j,
        (S.decode (((tape (u.p.host v)).2 (cellIndex a i)).1 j)).outgoing),
      fun j w => x.2.1 ((x.1 (u.p.host v)).1 w) (cellIndex a i) j)
    simp only [layer, hs.old, ← hs.navigate, hs.label, show x.2.2.1 = _ from funext hs.color]
    rfl
  · rintro ⟨v, i⟩
    funext j t
    change _ = ((S.decode (((tape (u.p.host v)).2 (cellIndex a i)).1 j)).peer 0 t).map Prod.fst
    rw [layer]
    rfl
  · rintro ⟨v, i⟩
    exact Prod.ext (funext fun j => (layer v i j).symm) (funext fun j => (hs.choice (v, i) j).symm)

end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

/-! # The short inputs that determine a local contraction record -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing Window
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B')

/-- A parent-group record may include additional counters along with
the source packet. The last field allows the long host names to be
compared using short masks. -/
structure Board (d : ℕ) (A : Format) (read : A.obj → (Source S (h - a) b).obj) where
  parent : (Fmt.groups S.m S.d a A).obj
  child : (Neighborhood.Rows (S.m + ((h - a) + 1)) d).obj
  live : B (S.m + ((h - a) + 1)) → Bool
  self : ∀ i, child i 0 = i
  view : Window.View u.env (u.p.placeGroup a) parent
    (matching S ∘ read) (receiving S ∘ read) (detail S P ∘ read)

variable {u} {v : State S P a h z Δ D k B'} {d : ℕ} {A : Format}
  {read : A.obj → (Source S (h - a) b).obj}

namespace Board
variable (p : u.Board d A read)

abbrev tape := Tile.bank p.live u.col p.child p.parent

def childAt (t : Site (u.G.V × Cell a) (h - a)) :=
  Child.host u.p.host (h - a) (t.1.1, t.2)

def look := Tile.tile p.tape (childAt u.v) (cellIndex a u.v.1.2)

private theorem look_eq :
    p.look = (p.live (childAt u.v), u.col, cellIndex a u.v.1.2, intervalCode _ u.v.2,
      Child.mask (Neighborhood.walks 8 (fun w => (p.parent w).1)) p.child (u.p.host u.v.1.1),
      (reads 8 p.parent (u.p.host u.v.1.1)).2 (cellIndex a u.v.1.2)) :=
  Tile.tile_at p.tape (u.p.placeGroup a u.v.1) (intervalCode _ u.v.2)

variable {p} {q : v.Board d A read}

theorem agrees (he : p.look = q.look) : u.Same v 8 ∧ u.v.1.2 = v.v.1.2 := by
  rw [look_eq, look_eq] at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨_, hc, hg, hl, hm, hr⟩ := he
  exact ⟨⟨p.view.agree q.view hm p.self q.self hr, hc, hl⟩, (cellIndex a).injective hg⟩

theorem index_eq (he : p.look = q.look)
    (x : Site (u.G.V × Cell a) (h - a)) (y : Site (v.G.V × Cell a) (h - a))
    (hr : Related u.env v.env 4 x.1 y.1) (hk : intervalCode _ x.2 = intervalCode _ y.2) :
    Child.index p.child (childAt u.v) (childAt x) = Child.index q.child (childAt v.v) (childAt y) := by
  rw [look_eq, look_eq] at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨_, _, _, hl, hm, _⟩ := he
  have hi := p.view.index_agree q.view hm (related_root.widen (by decide)) (hr.widen (by decide))
    (intervalCode _ u.v.2) (intervalCode _ x.2)
  exact hi.trans (congrArg₂ (fun i j => Child.index q.child (Tile.atHost (v.p.placeGroup a v.v.1) i)
    (Tile.atHost (v.p.placeGroup a y.1) j)) hl hk)

end Board
end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

/-! # Canonical host, block, and span addresses for a contraction -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State.Board
open Coloring Packing History Window
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
  {u : State S P a h z Δ D k B'} {d : ℕ} {A : Format}
  {read : A.obj → (Source S (h - a) b).obj}
  (p : u.Board d A read)

def recenter (v : Site (u.G.V × Cell a) (h - a)) : (u.recenter v).Board d A read :=
  ⟨p.parent, p.child, p.live, p.self, ⟨p.view.nav, p.view.data, p.view.recv, p.view.extra⟩⟩

def Live : Prop := ∀ i, p.live i = true ↔ i ∈ Set.range (Child.host u.p.host (h - a))

variable {hz : 0 < z} {e : ℕ} (M : Book S P z hz) (room : u.Room e) (cap : ℕ) (le : Δ ≤ D)

abbrev assign : u.Assignment le (M.scheme (S.m + ((h - a) + 1)) d a e cap) :=
  let address := Child.host u.p.host (h - a)
  ⟨address, (cellIndex a).toEmbedding, fun v w => Child.index p.child (address v) (address w),
    fun v => (room.recenter v).visible⟩

theorem look_at (v : Site (u.G.V × Cell a) (h - a)) :
    Tile.tile p.tape ((p.assign M room cap le).vertex v).1 ((p.assign M room cap le).vertex v).2.1 =
      (p.recenter v).look := rfl

theorem live_at (live : p.Live) (i : B (S.m + ((h - a) + 1))) (j : B a) :
    p.live i = true ↔ (i, j, 0) ∈ Set.range (p.assign M room cap le).vertex := by
  rw [live]
  constructor
  · rintro ⟨⟨v, w⟩, rfl⟩
    obtain ⟨b, rfl⟩ := (cellIndex a).surjective j
    exact ⟨((v, b), w), rfl⟩
  · rintro ⟨v, hv⟩
    exact ⟨(v.1.1, v.2), congrArg Prod.fst hv⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.State.Board
end

/-!
# Transport of charges to a contracted occurrence

Agreement on the local records identifies the contributors to an
occurrence, counting each host once even if several walks reach it.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State
open Coloring Packing Window Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
    {u v : State S P a h z Δ D k B'}

theorem Same.route_iff (e : u.Same v 8) {i : u.H.V} {j : v.H.V}
    (hr : Related u.env v.env 2 i j) (t : Cell (h - a)) :
    u.g.route u.m u.col i t = u.v ↔ v.g.route v.m v.col j t = v.v := by
  let w := e.agree.restrict (by decide : 4 ≤ 8)
  have center : Names u.env v.env (u.c.site u.v) (v.c.site v.v) :=
    ⟨related_root.widen (by decide), e.key⟩
  have move : Names u.env v.env
      (u.c.site (u.g.route u.m u.col i t)) (v.c.site (v.g.route v.m v.col j t)) := by
    have hm := w.motion hr u.col (cellIndex _ t)
    have hv := v.c.moved v.col j t
    rw [← e.layout] at hv
    rw [← e.layout]
    exact (u.c.moved u.col i t) ▸ hv ▸ hm
  simpa only [u.c.site.injective.eq_iff, v.c.site.injective.eq_iff] using w.identical move center

namespace Board
variable {d : ℕ} {A : Format} {read : A.obj → (Source S (h - a) b).obj}
    {p : u.Board d A read} {q : v.Board d A read}

/-- Agreement preserves the complete parent record, including any counters
in addition to the fields consumed by the history decoder. -/
theorem source_eq (he : p.look = q.look) {i : u.H.V} {j : v.H.V}
    (hr : Related u.env v.env 2 i j) :
    (p.parent (u.p.placeGroup a i).1).2 (u.p.placeGroup a i).2 =
      (q.parent (v.p.placeGroup a j).1).2 (v.p.placeGroup a j).2 := by
  obtain ⟨path, hp, rfl, rfl⟩ := hr
  have ha := Tile.tile_at p.tape (u.p.placeGroup a u.v.1) (intervalCode _ u.v.2)
  have hb := Tile.tile_at q.tape (v.p.placeGroup a v.v.1) (intervalCode _ v.v.2)
  have hrec := congrArg (fun z => z.2.2.2.2.2) (ha.symm.trans (he.trans hb))
  change (reads 8 p.parent (u.p.placeGroup a u.env.root).1).2 (u.p.placeGroup a u.env.root).2 =
    (reads 8 q.parent (v.p.placeGroup a v.env.root).1).2 (v.p.placeGroup a v.env.root).2 at hrec
  obtain ⟨t, ht⟩ := Child.visit_slot path (hp.trans (by decide : 2 ≤ 8))
  simpa only [reads, ht, p.view.node, q.view.node] using congrFun hrec t

private def inbound (u : State S P a h z Δ D k B') :=
  univ.filter fun t : u.H.V × Cell (h - a) => u.g.route u.m u.col t.1 t.2 = u.v

private theorem inbound_eq (u : State S P a h z Δ D k B') (l : u.H.V × Cell (h - a) → ℝ) :
    push (Function.uncurry (u.g.route u.m u.col)) l u.v = ∑ i ∈ inbound u, l i := by
  unfold Packing.push inbound
  rw [sum_filter]
  apply sum_congr rfl
  rintro ⟨i, b⟩ _
  by_cases he : u.g.route u.m u.col i b = u.v <;> simp [he]

private theorem counterpart (e : u.Same v 8) (i : u.H.V × Cell (h - a)) (hi : i ∈ inbound u) :
    ∃ j ∈ inbound v, Related u.env v.env 2 i.1 j.1 ∧ i.2 = j.2 := by
  have hloc := (mem_filter.mp hi).2
  have place : (u.g.route u.m u.col i.1 i.2).1 = u.v.1 := congrArg Prod.fst hloc
  have win : i.1 ∈ u.env.issuers :=
    (congrArg (fun x => i.1 ∈ u.q.neighborhood x) place).mp (u.q.window_move u.g u.m u.col i.1 i.2)
  obtain ⟨j, _, hj⟩ := Related.issuers (β := v.env) win
  exact ⟨(j, i.2), mem_filter.mpr ⟨mem_univ _, (e.route_iff hj _).mp hloc⟩, hj, rfl⟩

/-- Pushforward adds the charges on the entire fiber of the receiving site. -/
theorem push_eq (he : p.look = q.look) (l : u.H.V × Cell (h - a) → ℝ) (r : v.H.V × Cell (h - a) → ℝ)
    (agree : ∀ i j, Related u.env v.env 2 i j → ∀ t, l (i, t) = r (j, t)) :
    push (Function.uncurry (u.g.route u.m u.col)) l u.v =
      push (Function.uncurry (v.g.route v.m v.col)) r v.v := by
  have e := (agrees he).1
  have same {i i' : u.H.V} {j j' : v.H.V}
      (hi : Related u.env v.env 2 i j) (hj : Related u.env v.env 2 i' j') :
      i = i' ↔ j = j' := (e.agree.restrict (by decide : 2 ≤ 8)).equal hi hj
  choose f hf hrel hblk using counterpart e
  rw [inbound_eq, inbound_eq]
  apply sum_bij f hf
  · intro i hi j hj eq
    exact Prod.ext ((same (hrel _ hi) (hrel _ hj)).mpr (congrArg Prod.fst eq))
      ((hblk _ hi).trans ((congrArg Prod.snd eq).trans (hblk _ hj).symm))
  · intro j hj
    obtain ⟨i, hi, ⟨path, hs, hj', hi'⟩, hb⟩ := counterpart e.symm j hj
    have h : Related u.env v.env 2 i.1 j.1 := ⟨path, hs, hi', hj'⟩
    exact ⟨i, hi, Prod.ext ((same (hrel _ hi) h).mp rfl) ((hblk _ hi).symm.trans hb.symm)⟩
  · intro i hi
    exact (agree _ _ (hrel i hi) i.2).trans (congrArg (fun b => r ((f i hi).1, b)) (hblk i hi))

end Board
end OAI.LinearAlgebra.MatrixExponent.Assembly.State
end

/-! # One local lookup table for every reachable contraction branch -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State.Board
open Coloring Packing History Window
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
  {d : ℕ} {A : Format} {read : A.obj → (Source S (h - a) b).obj}
  {hz : 0 < z} {e : ℕ} (M : Book S P z hz) (cap : ℕ) (le : Δ ≤ D)
  {I : Type*} (U : I → State S P a h z Δ D k B')
  (board : ∀ i, (U i).Board d A read) (room : ∀ i, (U i).Room e)
  {Y : Type} (blank : Y)
  (post : I → B (S.m + ((h - a) + 1)) → B a → (Post.record d e M.d (.addr cap)).obj → Y)

theorem print_table (live : ∀ i, (board i).Live)
    (agree : ∀ i j t u, ((board i).recenter t).look = ((board j).recenter u).look →
      ∀ v, post i (childAt t) (cellIndex a t.1.2) v = post j (childAt u) (cellIndex a u.1.2) v)
    (vacant : ∀ i x y, (board i).live x = false → post i x y Post.vacant = blank) :
    ∃ f : (Tile.word S.d a (h - a) d A).obj → Y, ∀ i x y,
      f (Tile.tile (board i).tape x y) =
        post i x y ((U i).records M (room i) cap ((board i).assign M (room i) cap le) x y) := by
  let g i := (board i).assign M (room i) cap le
  have ranked (i : I) : (U i).Ranked (g i) :=
    fun v j => visible_index ((room i).recenter v) j
  let J := Σ i : I, Site ((U i).G.V × Cell a) (h - a)
  let key (x : J) := ((board x.1).recenter x.2).look
  let value (x : J) := post x.1 (childAt x.2) (cellIndex a x.2.1.2)
    (((U x.1).recenter x.2).localRecord M ((room x.1).recenter x.2) cap (g x.1))
  have eqn : Function.FactorsThrough value key := by
    rintro ⟨i, t⟩ ⟨j, u⟩ he
    change ((board i).recenter t).look = ((board j).recenter u).look at he
    have H := (agrees he).1.localRecord (le_refl 8) M ((room i).recenter t) ((room j).recenter u)
      cap (g i) (g j) (index_eq he) (ranked i) (ranked j)
    exact (congrArg _ H).trans (agree i j t u he _)
  let f := Function.extend key value (fun _ => blank)
  refine ⟨f, fun i x y => ?_⟩
  have ht := (board i).live_at M (room i) cap le (live i) x y
  by_cases hl : (board i).live x = true
  · obtain ⟨t, he⟩ := ht.mp hl
    have h₁ : ((g i).vertex t).1 = x := congrArg Prod.fst he
    have h₂ : ((g i).vertex t).2.1 = y := congrArg (fun z => z.2.1) he
    rw [← h₁, ← h₂]
    exact (eqn.extend_apply (fun _ => blank) ⟨i, t⟩).trans
      (congrArg _ ((U i).record_at M (room i) cap (g i) t).symm)
  · have he : Tile.tile (board i).tape x y ∉ Set.range key := by
      rintro ⟨⟨j, t⟩, hq⟩
      have hq' : (board j).live (childAt t) = (board i).live x := congrArg Prod.fst hq
      exact hl (hq' ▸ (live j _).mpr ⟨(t.1.1, t.2), rfl⟩)
    have hv : (U i).records M (room i) cap (g i) x y = Post.vacant :=
      (g i).record_vacant _ _ (x, y, 0) (mt ht.mpr hl)
    exact (Function.extend_apply' _ _ _ he).trans
      ((congrArg _ hv).trans (vacant i x y (Bool.eq_false_iff.mpr hl))).symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.State.Board
end

/-! # Cost of producing every child record with one additional table label -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.State.Board
open Coloring Packing History Window
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
  {u : State S P a h z Δ D k B'} {d : ℕ} {A : Format}
  {read : A.obj → (Source S (h - a) b).obj}

def raw (p : u.Board d A read) : (Tile.raw S.m S.d a (h - a) d A).obj :=
  (p.live, u.col, p.child, p.parent)

variable {hz : 0 < z} {e : ℕ} (M : Book S P z hz) (cap : ℕ) (le : Δ ≤ D)
    {I : Type*} (U : I → State S P a h z Δ D k B')
    (board : ∀ i, (U i).Board d A read) (room : ∀ i, (U i).Room e)
    (Y : Format) (blank : Y.obj)
    (post : I → B (S.m + ((h - a) + 1)) → B a → (Post.record d e M.d (.addr cap)).obj → Y.obj)

/-- The table is fixed for the entire family, before choosing the
routing bound or admissible dictionary. -/
theorem print_net (live : ∀ i, (board i).Live)
    (agree : ∀ i j t u, ((board i).recenter t).look = ((board j).recenter u).look →
      ∀ v, post i (childAt t) (cellIndex a t.1.2) v = post j (childAt u) (cellIndex a u.1.2) v)
    (vacant : ∀ i x y, (board i).live x = false → post i x y Post.vacant = blank)
    (recip : ∀ i, Fmt.Reciprocal (.vec a A) (board i).parent) :
    ∃ table : Table F, wd table.1 + wd table.2.1 = (Tile.word S.d a (h - a) d A).width + Y.width ∧
      ∀ {u v N t : ℕ} {L : Set (Table F)},
      3 ≤ u → table ∈ L → (Tile.word S.d a (h - a) d A).width + Y.width ≤ u →
      Access F u L (S.m + S.d) v N → 2 ^ a * (Walks 8 S.d A).width ≤ v →
      S.m + ((h - a) + 1) ≤ t → 2 ^ (Tile.radius S.d + ((h - a) + 1)) ≤ t → 2 ^ d ≤ t →
      Computes F u L (Tile.raw S.m S.d a (h - a) d A) (Tile.output S.m a (h - a) Y)
        (fun i => (board i).raw)
        (fun i x y => post i x y ((U i).records M (room i) cap ((board i).assign M (room i) cap le) x y))
        (fun _ => 1) (Tile.bankCost S.m S.d a (h - a) d A v N t + Tile.cost S.m S.d a (h - a) d A Y) := by
  obtain ⟨f, hf⟩ := print_table M cap le U board room blank post live agree vacant
  refine ⟨Tile.gate F (H := Y) f, by simp only [Tile.gate, lookup, wd_word], ?_⟩
  intro u v N t L hu allowed fit access send hm hq hd
  have H := Tile.print_net hu access send hm hq hd (fun i => (board i).raw) recip f fit allowed
  have eqn : (fun i x y => f (Tile.tile (Tile.fill (board i).raw) x y)) =
      fun i x y => post i x y ((U i).records M (room i) cap ((board i).assign M (room i) cap le) x y) :=
    funext fun i => funext fun x => funext fun y => hf i x y
  rwa [eqn] at H

end OAI.LinearAlgebra.MatrixExponent.Assembly.State.Board
end


