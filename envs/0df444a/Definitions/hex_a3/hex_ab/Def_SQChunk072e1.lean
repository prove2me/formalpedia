-- Prove2me | Definitions.hex_a3.hex_ab.Def_SQChunk072e1
-- name    : SQChunk072e1
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:33:29.710705+00:00
-- url     : https://prove2.me/theorems/a3ab9ecf-9d7b-5608-8cb3-62f68f9b66d5
-- title:
--   SQChunk072e1
-- statement:
--   SQChunk072e1 is a chunk in the square-exponent development, the 072 successor (part 1) importing only the published Def_SQChunk071e module. It develops the terminal outer, apply and sweep estimates for the square-exponent assembly.

import Definitions.hex_fd.hex_42.Def_SQChunk071e

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Outer -/

/-! Permute whole padded chunks, fixing each zero-width or exterior span. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring
open scoped Classical

variable {F : Type} (S : Scheme F) (r : S.format.obj)

def partner (s : S.Span) := if S.width r s = 0 then s else (S.peer r s).getD s

theorem partner_edge {s v : S.Span} (h : S.peer r s = some v) (hw : 0 < S.width r s) :
    partner S r s = v := by simp [partner, h, hw.ne']

theorem partner_cases (s : S.Span) : partner S r s = s ∨
    (S.peer r s = some (partner S r s) ∧ 0 < S.width r s) := by
  by_cases h : S.width r s = 0
  · exact .inl (if_pos h)
  cases hs : S.peer r s with
  | none => simp [partner, h, hs]
  | some v => exact .inr ⟨by simp [partner, h, hs], Nat.pos_of_ne_zero h⟩

theorem partner_width (ok : S.Proper r) (s : S.Span) : S.width r (partner S r s) = S.width r s := by
  rcases partner_cases S r s with h|⟨h, _⟩
  · rw [h]
  · exact (ok _ _ h).2.1.symm

theorem partner_inv (ok : S.Proper r) : Function.Involutive (partner S r) := by
  intro s
  rcases partner_cases S r s with h|⟨h, hp⟩
  · rw [h, h]
  · exact partner_edge _ _ (ok _ _ h).1 ((partner_width S r ok s).symm ▸ hp)

theorem partner_live (ok : S.Proper r) (s : S.Span) (h : Active S r s.1) :
    Active S r (partner S r s).1 := by
  rcases partner_cases S r s with he|⟨_, hp⟩
  · rwa [he]
  · exact ⟨(partner S r s).2, 0, (partner_width S r ok s).symm ▸ hp⟩

theorem partner_chunk (ok : S.Proper r) (t : ℕ) (s : S.Span) :
    chunk S r t (partner S r s) = chunk S r t s := by
  have hi : Active S r (partner S r s).1 ↔ Active S r s.1 :=
    ⟨fun h => by simpa only [partner_inv S r ok s] using partner_live S r ok _ h, partner_live S r ok s⟩
  simp only [chunk, hi]

variable (t : ℕ) {w z : ℕ}

def Lengths (a : SpanPlan.Entries S.m w z S.spanRows) : Prop :=
  ∀ s, (a s.1.1 (S.spanIndex s)).2.1.val = chunk S r t s

def endpoint (a : SpanPlan.Entries S.m w z S.spanRows) (s : S.Span) :=
  (Match.rowIndex S.m z).symm (s.1.1, (a s.1.1 (S.spanIndex s)).1)

structure Inner (peer : B (S.m + z) → B (S.m + z)) (send take : SpanPlan.Entries S.m w z S.spanRows) : Prop where
  bij : Function.Bijective peer
  lengths : Lengths S r t send
  paired : ∀ s, send s.1.1 (S.spanIndex s) =
    ((take s.1.1 (S.spanIndex s)).1, (take s.1.1 (S.spanIndex s)).2.1, S.spanIndex (partner S r s))
  order : ∀ s, (take s.1.1 (S.spanIndex s)).2.2 = S.spanIndex s
  contacts : ∀ s, 0 < chunk S r t s → peer (endpoint S send s) = endpoint S take (partner S r s)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

/-! The two sides of each contact reserve the same space in destination order. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Inner
open Coloring

variable {F : Type} {S : Scheme F} {r : S.format.obj} {t w z : ℕ}
  {peer : B (S.m + z) → B (S.m + z)} {send take : SpanPlan.Entries S.m w z S.spanRows}
  (h : Inner S r t peer send take) (ok : S.Proper r)

abbrev src (S : Scheme F) (z : ℕ) := Match.rowIndex S.m z
def dst := (Equiv.ofBijective peer h.bij).trans (src S z)

local notation "A" => Equiv.toEmbedding (src S z)
local notation "D" => Equiv.toEmbedding (dst h)
local notation "L" => SpanPlan.offsets ∘ send
local notation "R" => SpanPlan.offsets ∘ take

include h
theorem target_lengths : Lengths S r t take := by
  intro s
  have hh := h.lengths s
  rwa [h.paired] at hh

theorem send_order (s : S.Span) :
    (send s.1.1 (S.spanIndex s)).2.2 = S.spanIndex (partner S r s) := by rw [h.paired]

theorem taken (s : S.Span) (hs : 0 < chunk S r t s) :
    h.dst (endpoint S send s) =
      ((partner S r s).1.1, (take (partner S r s).1.1 (S.spanIndex (partner S r s))).1) := by
  change src S z (peer (endpoint S send s)) = _
  rw [h.contacts s hs]
  exact (src S z).apply_symm_apply _

theorem target_unique (v : B S.m) : SpanPlan.Unique (SpanPlan.offsets (take v)) := by
  have key (i : B S.spanRows) : (take v i).2.2 = i := by
    simpa only [Scheme.hostSpan_owner, Scheme.spanIndex_hostSpan] using h.order (S.hostSpan (v, i))
  intro i j _ _ _ he
  exact (key i).symm.trans (he.trans (key j))

omit h in
private theorem source_endpoint (e : B (S.m + z)) (i : B S.spanRows)
    (hi : SpanPlan.port ((L) (src S z e).1) i = (src S z e).2) :
    endpoint S send (S.hostSpan ((src S z e).1, i)) = e := by
  simp only [endpoint, Scheme.hostSpan_owner, Scheme.spanIndex_hostSpan]
  change (send _ _).1 = _ at hi
  rw [hi]
  exact (src S z).symm_apply_apply _

theorem is_pair {e : B (S.m + z)} {i j : B S.spanRows} (q : SpanPlan.Paired le_rfl A D (L) (R) e i j) :
    partner S r (S.hostSpan ((src S z e).1, i)) = S.hostSpan ((h.dst e).1, j) := by
  let s := S.hostSpan ((src S z e).1, i)
  have hp : 0 < chunk S r t s := by
    rw [← h.lengths s, S.spanIndex_hostSpan]
    exact q.left
  have he := h.taken s hp
  rw [source_endpoint (send := send) e i q.source] at he
  let v := S.hostSpan ((h.dst e).1, j)
  have ho : S.spanIndex (partner S r s) = S.spanIndex v := by
    rw [← h.send_order, ← h.order v]
    simp only [s, v, Scheme.hostSpan_owner, Scheme.spanIndex_hostSpan]
    exact q.order
  exact S.hostSpan.symm.injective (Prod.ext (congrArg Prod.fst he).symm ho)

include ok
theorem source_unique (v : B S.m) : SpanPlan.Unique (SpanPlan.offsets (send v)) := by
  intro i j hi hj hc ho
  let s := S.hostSpan (v, i)
  let u := S.hostSpan (v, j)
  have hs : 0 < chunk S r t s := by rw [← h.lengths s, S.spanIndex_hostSpan]; exact hi
  have hu : 0 < chunk S r t u := by rw [← h.lengths u, S.spanIndex_hostSpan]; exact hj
  have hh : endpoint S send s = endpoint S send u := by
    simp only [endpoint, s, u, Scheme.hostSpan_owner, Scheme.spanIndex_hostSpan]
    exact congrArg (fun a => (src S z).symm (v, a)) hc
  have ha := (h.taken s hs).symm.trans ((congrArg h.dst hh).trans (h.taken u hu))
  have hb : S.spanIndex (partner S r s) = S.spanIndex (partner S r u) := by
    rw [← h.send_order, ← h.send_order]
    simp only [s, u, Scheme.hostSpan_owner, Scheme.spanIndex_hostSpan]
    exact ho
  have hv : (partner S r s).1.1 = (partner S r u).1.1 := by
    have eq := congrArg Prod.fst ha
    exact eq
  have eq : partner S r s = partner S r u :=
    S.hostSpan.symm.injective (Prod.ext hv hb)
  exact congrArg Prod.snd (S.hostSpan.injective ((partner_inv S r ok).injective eq))

theorem matched : SpanPlan.Match le_rfl A D (L) (R) := by
  intro e o
  let x := SpanPlan.offsets (send (src S z e).1)
  let y := SpanPlan.offsets (take (h.dst e).1)
  change SpanPlan.amount x (src S z e).2 o = SpanPlan.amount y (h.dst e).2 o
  have equal (s : S.Span) (hs : 0 < chunk S r t s)
      (he : endpoint S send s = e) (ho : S.spanIndex (partner S r s) = o) :
      SpanPlan.amount x (src S z e).2 o = SpanPlan.amount y (h.dst e).2 o := by
    have hv := h.taken s hs
    rw [he] at hv
    have hu : src S z e = (s.1.1, (send s.1.1 (S.spanIndex s)).1) := by
      rw [← he]; exact (src S z).apply_symm_apply _
    let a := partner S r s
    have A₁ := SpanPlan.amount_at _ (h.source_unique ok s.1.1) (S.spanIndex s) (hs.trans_eq (h.lengths s).symm)
    have A₂ := SpanPlan.amount_at _ (h.target_unique a.1.1) (S.spanIndex a)
      ((hs.trans_eq (partner_chunk S r ok t s).symm).trans_eq (h.target_lengths a).symm)
    unfold x y
    rw [hu, hv, ← ho]
    simp only [SpanPlan.port, SpanPlan.pos, SpanPlan.len, SpanPlan.offsets] at A₁ A₂
    rw [h.send_order s, h.lengths s] at A₁
    rw [h.order a, h.target_lengths a, partner_chunk S r ok] at A₂
    exact A₁.trans A₂.symm
  by_cases hs : 0 < SpanPlan.amount x (src S z e).2 o
  · obtain ⟨i, hi, hc, ho⟩ := SpanPlan.amount_pos _ _ _ hs
    let s := S.hostSpan ((src S z e).1, i)
    exact equal s (by rw [← h.lengths s, S.spanIndex_hostSpan]; exact hi)
      (source_endpoint (send := send) _ _ hc) (by rw [← h.send_order, S.spanIndex_hostSpan]; exact ho)
  by_cases ht : 0 < SpanPlan.amount y (h.dst e).2 o
  · obtain ⟨i, hi, hc, ho⟩ := SpanPlan.amount_pos _ _ _ ht
    let u := S.hostSpan ((h.dst e).1, i)
    let s := partner S r u
    have hp : 0 < chunk S r t s := by
      rw [partner_chunk S r ok, ← h.target_lengths u, S.spanIndex_hostSpan]
      exact hi
    have hv : partner S r s = u := partner_inv S r ok u
    apply equal s hp
    · apply h.dst.injective
      rw [h.taken s hp, hv, S.spanIndex_hostSpan]
      exact Prod.ext rfl hc
    · rw [hv, ← h.order u, S.spanIndex_hostSpan]
      exact ho
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Inner
end

/-! Matching full padded chunks is exactly the internal-wire condition. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {t V : ℕ}

def segment (i : Data S r t) : S.Span := (i.1.val, i.2.1)

def mate (ok : S.Proper r) (i : Data S r t) : Data S r t :=
  let u := partner S r (segment i)
  (⟨u.1, partner_live _ _ ok _ i.1.property⟩, u.2, i.2.2)

theorem data_ext {a b : Data S r t} (hs : segment a = segment b) (hi : a.2.2 = b.2.2) : a = b :=
  Prod.ext (Subtype.ext (congrArg Prod.fst hs)) (Prod.ext (congrArg Prod.snd hs) hi)

theorem mate_inv (ok : S.Proper r) : Function.Involutive (mate (t := t) ok) :=
  fun i => data_ext (partner_inv S r ok (segment i)) rfl

variable (h : Fits S r V t) (ok : S.Proper r)

theorem mate_join (i j : S.Pin r) (e : S.Joins r i j) : mate ok (pin S r h i) = pin S r h j :=
  data_ext (partner_edge S r e.1 (Nat.zero_lt_of_lt i.2.isLt)) (Fin.ext e.2)

theorem mate_iff (a : S.Pin r → Bool) :
    (∀ i, store S r h a (slot S r h i) = store S r h a (slot S r h (mate ok i))) ↔
      ∀ i j, S.Joins r i j → a i = a j := by
  constructor
  · intro eq i j he
    have e := eq (pin S r h i)
    rw [mate_join h ok i j he] at e
    exact (read_store S r h a i).symm.trans (e.trans (read_store S r h a j))
  · intro eq i
    by_cases hi : i ∈ Set.range (pin S r h)
    · obtain ⟨p, rfl⟩ := hi
      rcases partner_cases S r p.1 with he|⟨he, _⟩
      · rw [show mate ok (pin S r h p) = pin S r h p from data_ext he rfl]
      · let q : S.Pin r := ⟨partner S r p.1, p.2.cast (partner_width S r ok p.1).symm⟩
        have e : S.Joins r p q := ⟨he, rfl⟩
        rw [mate_join h ok p q e]
        exact (read_store S r h a p).trans ((eq p q e).trans (read_store S r h a q).symm)
    · have le : S.width r (segment i) ≤ i.2.2.val := le_of_not_gt (mt (pin_range S r h i).mpr hi)
      have le' : S.width r (partner S r (segment i)) ≤ i.2.2.val := (partner_width S r ok _).trans_le le
      exact ((padded h a).2 i le).trans ((padded h a).2 (mate ok i) le').symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

/-! Turning length declarations into actual addresses in the padded argument bank. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {t V w z : ℕ}

theorem segment_lt (i : Data S r t) : i.2.2.val < chunk S r t (segment i) := by
  rw [chunk, if_pos (show Active S r (segment i).1 from i.1.property)]
  exact i.2.2.isLt

def cell (s : S.Span) (j : ℕ) (hj : j < chunk S r t s) : Data S r t :=
  let hp : Active S r s.1 := by by_contra he; simp [chunk, he] at hj
  (⟨s.1, hp⟩, s.2, ⟨j, by simpa only [chunk, if_pos hp] using hj⟩)

namespace Lengths
variable {a : SpanPlan.Entries S.m w z S.spanRows} (hl : Lengths S r t a)
  (h : Fits S r V t) (hw : height S t < w)
include hl

theorem at_row (v : B S.m) (j : B S.spanRows) :
    (a v j).2.1.val = chunk S r t (S.hostSpan (v, j)) := by
  simpa only [Scheme.hostSpan_owner, Scheme.spanIndex_hostSpan] using hl (S.hostSpan (v, j))

theorem sum (v : B S.m) : (∑ j, (a v j).2.1.val) = (bank S r h).length v := by
  simp_rw [hl.at_row]
  exact chunks_sum h v

include h hw

theorem small (v : B S.m) : (∑ j, (a v j).2.1.val) < 2 ^ w :=
  (hl.sum h v).trans_lt (((bank S r h).longest v).trans_lt (Nat.pow_lt_pow_right (by decide) hw))

theorem total (v : B S.m) : (SpanPlan.total (a v)).val = (bank S r h).length v :=
  (SpanPlan.total_val _ (hl.small h hw v)).trans (hl.sum h v)

theorem offset (s : S.Span) :
    SpanPlan.offset (SpanPlan.offsets (a s.1.1)) (S.spanIndex s) = chunkStart S r t s := by
  change ((SpanPlan.offsets (a s.1.1) (S.spanIndex s)).2.2.2).val = _
  rw [SpanPlan.offset_val _ (hl.small h hw _)]
  simp_rw [hl.at_row]
  rfl

theorem offset_row (v : B S.m) (j : B S.spanRows) :
    SpanPlan.offset ((SpanPlan.offsets ∘ a) v) j = chunkStart S r t (S.hostSpan (v, j)) := by
  simpa only [Scheme.hostSpan_owner, Scheme.spanIndex_hostSpan, Function.comp_apply] using
    hl.offset h hw (S.hostSpan (v, j))

theorem covers : SpanPlan.Covers (bank S r h) (SpanPlan.offsets ∘ a) := by
  intro v j hj
  obtain ⟨i, hi⟩ := (index S r h).surjective ⟨v, j, hj⟩
  have hv : (segment i).1.1 = v := congrArg Sigma.fst hi
  have ho : (index S r h i).2.val = j := congrArg (fun b => b.2.val) hi
  rw [← hv]
  refine ⟨S.spanIndex (segment i), i.2.2.val, ?_, ?_⟩
  · exact (segment_lt i).trans_eq (hl _).symm
  · rw [Function.comp_apply, hl.offset h hw]
    exact (index_val h i).symm.trans ho

theorem side (place : B (S.m + z) ≃ B S.m × B z) (hu : ∀ v, SpanPlan.Unique (SpanPlan.offsets (a v))) :
    SpanPlan.Side (bank S r h) le_rfl place.toEmbedding (SpanPlan.offsets ∘ a) := by
  let length (v : B S.m) (i : B S.spanRows) := (a v i).2.1.val
  have address (v i) : SpanPlan.offset ((SpanPlan.offsets ∘ a) v) i = Routing.offset (length v) Fin.val i :=
    SpanPlan.offset_val _ (hl.small h hw v) i
  refine ⟨?_, hu, ?_, ?_, ?_⟩
  · intro v c
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_lt (hl.small h hw v)
  · intro v i hi
    rw [address, ← hl.sum h v]
    change Routing.offset (length v) Fin.val i + length v i ≤ ∑ k, length v k
    have hp : 0 < length v i := hi
    have lt := (Routing.offsetIndex (length v) Fin.val ⟨i, _, Nat.sub_lt hp Nat.one_pos⟩).isLt
    change Routing.offset (length v) Fin.val i + (length v i - 1) < _ at lt
    omega
  · intro v i j k l hk hl' he
    rw [address, address] at he
    let order := Routing.pack (length v) Fin.val (fun _ _ _ _ eq => Fin.ext eq)
    have eq : order ⟨i, k, hk⟩ = order ⟨j, l, hl'⟩ := Fin.ext he
    exact congrArg Sigma.fst (order.injective eq)
  · intro v j _
    exact ⟨place.symm (v, (a v j).1), congrArg Prod.fst (place.apply_symm_apply _),
      congrArg Prod.snd (place.apply_symm_apply _)⟩

end Lengths
end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

/-! Each physical transmission carries one padded bit to its partner. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Inner
open Coloring
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {t V w z : ℕ}
  {peer : B (S.m + z) → B (S.m + z)} {send take : SpanPlan.Entries S.m w z S.spanRows}
  (h : Inner S r t peer send take) (ok : S.Proper r) (fit : Fits S r V t) (hw : height S t < w)

def traffic : Payload.Traffic (bank S r fit) (bank S r fit) (2 ^ z) :=
  SpanPlan.traffic (h.lengths.side fit hw (src S z) (h.source_unique ok))
    (h.target_lengths.side fit hw h.dst h.target_unique) (h.matched ok)
    (h.target_lengths.covers fit hw)

theorem valid : Payload.Script.Valid (h.traffic ok fit hw) le_rfl (SpanPlan.emit peer (send, take)) := by
  refine SpanPlan.valid _ _ _ _ _ _ _ (h.lengths.total fit hw) (h.target_lengths.total fit hw) ?_
  intro e _
  change peer ((src S z).symm (src S z e)) = (src S z).symm (src S z (peer e))
  simp

private theorem eq_bit {m V k : ℕ} (P : Payload m V k) {a b : P.Bit}
    (he : a.1 = b.1) (hb : a.2.val = b.2.val) : a = b :=
  Sigma.ext he ((Fin.heq_ext_iff (congrArg _ he)).mpr hb)

theorem carries_bit (e : B (S.m + z)) (i : Fin ((h.traffic ok fit hw).length e)) :
    ∃ a : Data S r t, (h.traffic ok fit hw).source e i = index S r fit a ∧
      (h.traffic ok fit hw).target e i = index S r fit (mate ok a) := by
  obtain ⟨u, v, j, q, hj, hs, hd⟩ := SpanPlan.transmission
    (h.lengths.side fit hw (src S z) (h.source_unique ok))
    (h.target_lengths.side fit hw h.dst h.target_unique) (h.matched ok)
    (h.target_lengths.covers fit hw) e i
  let s := S.hostSpan ((src S z e).1, u)
  let a := cell s j (hj.trans_eq (h.lengths.at_row _ _))
  have he : partner S r s = S.hostSpan ((h.dst e).1, v) := h.is_pair q
  refine ⟨a, ?_, ?_⟩
  · have hi := index_val fit a
    change _ = chunkStart S r t s + j at hi
    rw [h.lengths.offset_row fit hw] at hs
    exact eq_bit (bank S r fit) rfl (hs.trans hi.symm)
  · have hv : (h.dst e).1 = (index S r fit (mate ok a)).1 :=
      (congrArg (fun t : S.Span => t.1.1) he).symm
    have hi := index_val fit (mate ok a)
    change _ = chunkStart S r t (partner S r s) + j at hi
    rw [he] at hi
    rw [h.target_lengths.offset_row fit hw] at hd
    exact eq_bit (bank S r fit) hv (hd.trans hi.symm)

local notation "P" => PeerLayout.S S.m V (height S t) S.m V (height S t) (2 ^ z)
local notation "C" => Payload.Script.decode le_rfl (SpanPlan.emit peer (send, take))

include h hw in
theorem carries (a : Tape S V t) :
    (P).Carries C a a ↔ outerZero fit a ∧ ∀ i, a (slot S r fit i) = a (slot S r fit (mate ok i)) := by
  let M := h.traffic ok fit hw
  rw [(h.valid ok fit hw).carries]
  change M.links.Matches a a ↔ _
  unfold Bank.Links.Matches
  simp only [show ∀ i, M.links.pad i = true ↔ i ∉ Set.range (bank S r fit).wire from
    fun _ => decide_eq_true_iff]
  apply and_congr_right
  intro _
  change (∀ e j, a ((bank S r fit).wire (M.source e j)) = a ((bank S r fit).wire (M.target e j))) ↔ _
  constructor
  · intro eq i
    obtain ⟨e, j, hj⟩ := M.covers (index S r fit (mate ok i))
    change M.target e j = _ at hj
    obtain ⟨b, hb, hb'⟩ := h.carries_bit ok fit hw e j
    have eq' := eq e j
    rw [hb, hb'] at eq'
    have he : b = i := (mate_inv ok).injective ((index S r fit).injective (hb'.symm.trans hj))
    rwa [he] at eq'
  · intro eq e j
    obtain ⟨i, hi, hi'⟩ := h.carries_bit ok fit hw e j
    rw [hi, hi']
    exact eq i

include h hw ok in
theorem carries_store (a : S.Pin r → Bool) :
    (P).Carries C (store S r fit a) (store S r fit a) ↔ ∀ i j, S.Joins r i j → a i = a j := by
  rw [h.carries ok fit hw, and_iff_right (padded fit a).1, mate_iff]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Inner
end

/-! # Projecting the terminal assignment to its exterior payload -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Outer
open Coloring
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj}
  {V t V' k' w z : ℕ} (h : Fits S r V t) (hx : S.Fits r V' k')

private def fromBank (i : (S.payload r hx).Bit) :=
  place S r h ((S.index r hx).symm i).val

private theorem from_host (i : (S.payload r hx).Bit) : (fromBank h hx i).1 = i.1 := by
  obtain ⟨i, rfl⟩ := (S.index r hx).surjective i
  rw [fromBank, Equiv.symm_apply_apply]
  rfl

private def send (v : B S.m) : Fin (S.load r v) ↪ Fin ((bank S r h).length v) where
  toFun i := ⟨(fromBank h hx ⟨v, i⟩).2.val, by
    have := (fromBank h hx ⟨v, i⟩).2.isLt
    exact this.trans_eq (congrArg _ (from_host h hx ⟨v, i⟩))⟩
  inj' i j he := by
    have eq : fromBank h hx ⟨v, i⟩ = fromBank h hx ⟨v, j⟩ := by
      have e := (from_host h hx ⟨v, i⟩).trans (from_host h hx ⟨v, j⟩).symm
      exact Sigma.ext e ((Fin.heq_ext_iff (congrArg _ e)).mpr (congrArg Fin.val he))
    have hv := (S.index r hx).symm.injective (Subtype.ext ((place S r h).injective eq))
    exact eq_of_heq (Sigma.mk.inj hv).2

private def post (m : ℕ) : B m ↪ B m × Fin 1 :=
  ⟨fun v => (v, 0), fun _ _ he => congrArg Prod.fst he⟩

private def traffic : Payload.Traffic (bank S r h) (S.payload r hx) 1 where
  E := B S.m
  src := post _
  dst := post _
  length := S.load r
  send := send h hx
  get _ := .refl _
  disjoint_send i j a b he hv := by
    change i = j at he
    subst j
    exact ⟨rfl, congrArg Fin.val ((send h hx i).injective (Fin.ext hv))⟩
  disjoint_get _ _ _ _ he hv := ⟨he, hv⟩
  covers i := ⟨i.1, i.2, rfl⟩

private theorem transfer (v : B S.m) (i : Fin (S.load r v)) :
    fromBank h hx ((traffic h hx).target v i) = (traffic h hx).source v i :=
  Sigma.ext (from_host h hx ⟨v, i⟩)
    ((Fin.heq_ext_iff (congrArg _ (from_host h hx ⟨v, i⟩))).mpr rfl)

private theorem matches_named (v : S.Pin r → Bool) (x : S.exposed r → Bool) :
    (traffic h hx).links.Matches (store S r h v) (S.store r hx x) ↔ ∀ i, v i.val = x i := by
  unfold store
  rw [(traffic h hx).matches_iff _ (transfer h hx)]
  have eq : Function.extend (place S r h) v (fun _ => false) ∘ fromBank h hx =
      (fun i : S.exposed r => v i.val) ∘ (S.index r hx).symm := by
    funext i
    exact (place S r h).injective.extend_apply _ _ _
  rw [eq]
  change S.store r hx x = S.store r hx _ ↔ _
  constructor
  · intro he i
    simpa using congrFun he.symm (S.wire r hx i)
  · intro he; rw [funext he]

variable (a : SpanPlan.Entries S.m w z S.spanRows) (b : SpanPlan.Entries S.m w 0 S.spanRows)
  (hw : height S t < w) (hw' : k' < w)
  (ha : Lengths S r t a) (hb : ∀ i j, (b i j).2.1.val = S.extent r i j)
  (ho : ∀ i j, (b i j).2.2 = j)
include hw hw' ha hb ho

private theorem valid : Payload.Script.Valid (traffic h hx) le_rfl (script (a, b)) := by
  let l := fun i => outgoing (a i) (b i)
  let u := SpanPlan.offsets ∘ b
  have hl : Aligned S r l := ⟨hb, ho⟩
  have hu : Aligned S r u := ⟨hb, ho⟩
  have total (v : B S.m) : (SpanPlan.total (b v)).val = S.load r v := by
    rw [SpanPlan.total_val _ (hu.small hx hw' v)]
    simp only [hb, S.load_eq]
  have src (i : S.exposed r) :
      Payload.Script.At (SpanPlan.pack (l (S.owner r i))).2 0 (S.index r hx i).2.val
        (place S r h i.val).2.val := by
    have H := hl.at_bit hx hw' i
    change Payload.Script.At _ _ _
      (SpanPlan.offset (SpanPlan.offsets (a i.val.1.1.1)) (S.spanIndex i.val.1) + i.val.2.val) at H
    rw [ha.offset h hw i.val.1] at H
    change Payload.Script.At _ _ _ (index S r h (pin S r h i.val)).2.val
    rw [index_val]
    exact H
  have dst (i : S.exposed r) : Payload.Script.At (SpanPlan.pack (u (S.owner r i))).2 0
      (S.index r hx i).2.val (S.index r hx i).2.val := by
    have he : SpanPlan.offset (u (S.owner r i)) (S.spanIndex i.val.1) =
        S.start r (S.owner r i) (S.spanIndex i.val.1) := by
      refine (SpanPlan.offset_val _ (hu.small hx hw' _) _).trans ?_
      simp only [hb, Scheme.start]
    have hh := hu.at_bit hx hw' i
    dsimp only at hh
    rwa [he, ← S.index_val r hx i] at hh
  refine ⟨?_, fun i => SpanPlan.bounds (l i) (hl.fits hx hw' _) (hl.unique _),
    fun i => SpanPlan.bounds (u i) (hu.fits hx hw' _) (hu.unique _), ?_, ?_⟩
  · exact ⟨ha.total h hw, total, hl.length hx hw', hu.length hx hw',
      fun i j _ => ⟨i, rfl, (zero j).symm⟩, fun i j _ => ⟨i, rfl, (zero j).symm⟩, fun _ _ => rfl⟩
  · intro v j
    let i := (S.index r hx).symm ⟨v, j⟩
    have hi : S.index r hx i = ⟨v, j⟩ := (S.index r hx).apply_symm_apply _
    have hv : S.owner r i = v := congrArg Sigma.fst hi
    have he := src i
    rw [hi, hv] at he
    exact he
  · intro v j
    let i := (S.index r hx).symm ⟨v, j⟩
    have hi : S.index r hx i = ⟨v, j⟩ := (S.index r hx).apply_symm_apply _
    have hv : S.owner r i = v := congrArg Sigma.fst hi
    have he := dst i
    rw [hi, hv] at he
    exact he

/-- The one-port script reads only exterior bits from the padded
argument bank, in the order of the original exterior payload. -/
theorem correct (v : S.Pin r → Bool) (x : S.exposed r → Bool) :
    (PeerLayout.S S.m V (height S t) S.m V' k' 1).Carries
      (Payload.Script.decode le_rfl (script (a, b))) (store S r h v) (S.store r hx x) ↔
      ∀ i, v i.val = x i :=
  ((valid h hx a b hw hw' ha hb ho).carries _ _).trans (matches_named h hx v x)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Outer
end

/-! # Span records for the two terminal transfers -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring
open scoped Classical
variable {F : Type} (S : Scheme F) (r : S.format.obj)

def path (s : S.Span) : Option (B S.d) :=
  if (partner S r s).1.1 = s.1.1 then none else ((S.pattern r s.1).peer s.1.2.2 s.2).map Prod.fst

private theorem path_link {s q : S.Span} (h : partner S r s = q) (ne : s.1.1 ≠ q.1.1) :
    ∃ i, path S r s = some i ∧ (r s.1.1).1 i = q.1.1 := by
  rcases partner_cases S r s with e|⟨a, _⟩
  · exact (ne (congrArg (fun p => p.1.1) (e.symm.trans h))).elim
  rw [h, Scheme.peer] at a
  cases b : (S.pattern r s.1).peer s.1.2.2 s.2 with
  | none => simp [b] at a
  | some v =>
    rw [b, Option.map_some, Option.some.injEq] at a
    exact ⟨v.1, by simp only [path, h, if_neg ne.symm, b, Option.map_some], congrArg (fun p => p.1.1) a⟩

private theorem route (proper : S.Proper r) (hr : Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) r) (s : S.Span) :
    perm S r (contact S s.1.1 (path S r s)) =
      contact S (partner S r s).1.1 (path S r (partner S r s)) := by
  have inv := partner_inv S r proper s
  by_cases he : s.1.1 = (partner S r s).1.1
  · simp only [path, inv, ← he, ite_true, perm_self]
  · obtain ⟨i, hi, hi'⟩ := path_link S r rfl he
    obtain ⟨j, hj, hj'⟩ := path_link S r inv (Ne.symm he)
    rw [hi, hj]
    exact perm_link S r hr _ _ _ _ he hi' hj'

abbrev flanks (w : ℕ) := SpanPlan.Entries S.m w (S.d + 1) S.spanRows

def send (S : Scheme F) (t w : ℕ) (r : S.format.obj) : flanks S w := fun i j =>
  let s := S.hostSpan (i, j)
  (hop (path S r s), Fin.ofNat _ (chunk S r t s), S.spanIndex (partner S r s))

def take (S : Scheme F) (t w : ℕ) (r : S.format.obj) : flanks S w := fun i j =>
  let s := S.hostSpan (i, j)
  (hop (path S r s), Fin.ofNat _ (chunk S r t s), j)

def outer (S : Scheme F) (w : ℕ) (r : S.format.obj) : SpanPlan.Entries S.m w 0 S.spanRows :=
  fun i j => (0, Fin.ofNat _ (S.extent r i j), j)

theorem inner_plan (proper : S.Proper r) (hr : Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) r)
    {t w : ℕ} (ht : t < w) : Inner S r t (perm S r) (send S t w r) (take S t w r) where
  bij := (perm_involutive S r hr).bijective
  lengths s := by
    simp only [send, Scheme.hostSpan_spanIndex]
    have le : chunk S r t s ≤ 2 ^ t := by unfold chunk; split <;> simp
    exact Nat.mod_eq_of_lt (le.trans_lt (Nat.pow_lt_pow_right (by decide) ht))
  paired s := by simp only [send, take, Scheme.hostSpan_spanIndex]
  order _ := rfl
  contacts s _ := by
    simp only [endpoint, send, take, Scheme.hostSpan_spanIndex]
    exact route S r proper hr s

theorem outer_length {V t w : ℕ} (h : Fits S r V t) (ht : t < w) (i : B S.m) (j : B S.spanRows) :
    (outer S w r i j).2.1.val = S.extent r i j := by
  have he : S.extent r i j ≤ 2 ^ t := by
    dsimp only [Scheme.extent]
    split
    · exact h.width _
    · exact Nat.zero_le _
  exact Nat.mod_eq_of_lt (he.trans_lt (Nat.pow_lt_pow_right (by decide) ht))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

/-! # Terminal commands and station headers -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal

variable {F : Type} (S : Scheme F) (V t w : ℕ)

def orders (r : S.format.obj) : (instruction S V t (S.d + 1) w S.spanRows).obj :=
  ((SpanPlan.emit (perm S r) (send S t w r, take S t w r),
    Outer.script (send S t w r, outer S w r)), Header.eval S V t r)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

/-!
# Preparing a terminal lane

The local table reads the short block label, lane index, and flags
indicating which neighbors are aliases of the same host.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Prepare
open Coloring
open scoped Classical
variable {F : Type} (S : Scheme F) (t w : ℕ)

abbrev key := Format.pair (.addr S.spanRows) (.pair (.addr S.ℓ) (.vec S.d .bit))
abbrev answer := Format.pair (SpanPlan.header w (S.d + 1) S.spanRows)
    (.pair (SpanPlan.header w (S.d + 1) S.spanRows) (SpanPlan.header w 0 S.spanRows))

def get (r : S.format.obj) (b : (Flags S).obj) (s : S.Span) : (key S).obj :=
  (S.spanIndex s, (r s.1.1).2 s.1.2.1, b s.1.1)

def read (x : (key S).obj) : (answer S w).obj :=
  let s := S.hostSpan (0, x.1)
  let p := S.decode x.2.1
  let v := s.1.2.2
  let L := p.width v s.2
  let R := p.peer v s.2
  let A := if L = 0 then none else R
  let c := hop (A.bind fun i => if x.2.2 i.1 then none else some i.1)
  let j := A.elim x.1 fun i => S.spanIndex ((0, s.1.2.1, i.2.1), i.2.2)
  let n := Fin.ofNat (2 ^ w) (if Nonempty (Σ i, Fin (p.width v i)) then 2 ^ t else 0)
  ((c, n, j), (c, n, x.1), (0, Fin.ofNat _ (if R = none then L else 0), x.1))

theorem read_get (r : S.format.obj) (s : S.Span) :
    read S t w (get S r (flags S r) s) =
    (send S t w r s.1.1 (S.spanIndex s), take S t w r s.1.1 (S.spanIndex s),
      outer S w r s.1.1 (S.spanIndex s)) := by
  have he : S.hostSpan (0, S.spanIndex s) = ((0, s.1.2), s.2) := by
    exact S.hostSpan_spanIndex ((0, s.1.2), s.2)
  let R := (S.pattern r s.1).peer s.1.2.2 s.2
  let A := if S.width r s = 0 then none else R
  have hp : (A.bind fun i => if flags S r s.1.1 i.1 then none else some i.1) = path S r s := by
    unfold path partner
    by_cases h : S.width r s = 0
    · simp [A, h]
    unfold Scheme.peer
    simp only [A, R, h, ite_false]
    cases (S.pattern r s.1).peer s.1.2.2 s.2 <;> simp [flags]
  have hj : (A.elim (S.spanIndex s) fun i => S.spanIndex ((0, s.1.2.1, i.2.1), i.2.2)) =
      S.spanIndex (partner S r s) := by
    unfold partner
    by_cases h : S.width r s = 0
    · simp [A, h]
    unfold Scheme.peer
    simp only [A, R, h, ite_false]
    cases (S.pattern r s.1).peer s.1.2.2 s.2 <;> rfl
  have hR : R = none ↔ S.peer r s = none := by simp [R, Scheme.peer]
  simp only [read, get, he, send, take, outer, Scheme.extent, Scheme.hostSpan_spanIndex]
  simp only [← hp, ← hj, ← hR]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Prepare
end

/-! # Parallel span instructions from one shared lookup table -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Prepare
open Coloring
open scoped Classical
variable {F : Type} [Field F] (S : Scheme F) (t w : ℕ)

abbrev permFmt := Perm (S.m + (S.d + 1))
abbrev nav := (permFmt S).pair (Flags S)
abbrev input := S.format.pair (nav S)
abbrev grid (A : Format) := (permFmt S).pair (.vec S.m (.vec S.spanRows A))
abbrev source := grid S (key S)
abbrev target := grid S (answer S w)

def query (x : (input S).obj) : (source S).obj :=
  (x.2.1, fun i j => get S x.1 x.2.2 (S.hostSpan (i, j)))

def plan (r : S.format.obj) : (target S w).obj :=
  (perm S r, fun i j => (send S t w r i j, take S t w r i j, outer S w r i j))

def arity := (key S).width + (answer S w).width

def label : Table F := lookup F (key S) (answer S w) (fun x y => @ite F (read S t w x = y) (Classical.propDecidable _) 1 0)

def cost (n : ℕ) :=
  4 * (5 * S.format.width + S.format.width + n + ((input S).width + 34 * (source S).width)) +
    (4 * (permFmt S).width + 2 ^ S.m * (2 ^ S.spanRows * (1 + (key S).width + (answer S w).width)))

private theorem query_net : Circuit F (input S) (source S) (query S)
    ((input S).width + 34 * (source S).width) := by
  apply Window.Tile.project_const
  rintro (i | ⟨i, j, k|k|k⟩)
  · exact .inl ⟨.inr (.inl i), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr S.spanRows).code (S.spanIndex (S.hostSpan (i, j))) k, fun _ => rfl⟩
  · exact .inl ⟨.inl (i, .inr ((S.hostSpan (i, j)).1.2.1, k)), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inr (i, k)), fun _ => rfl⟩

theorem realize {u n : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (ha : arity S w ≤ u) (hl : label S t w ∈ L)
    (hn : Circuit F S.format (nav S) (fun r => (perm S r, flags S r)) n) :
    Map F u L S.format (target S w) (plan S t w) (cost S w n) := by
  have a := ((Circuit.id F S.format).pair hn).comp (query_net S)
  have b : Map F u L (key S) (answer S w) (read S t w) (1 + (key S).width + (answer S w).width) :=
    Kernel.lookup ha hl
  have c := (Map.circuit (L:=L) hu (Circuit.id F (permFmt S))).par
    (Map.vec _ fun _ : B S.m => Map.vec _ fun _ : B S.spanRows => b)
  have h := (Map.circuit hu a).comp c
  have e : (fun r => (perm S r, fun i j => read S t w (get S r (flags S r) (S.hostSpan (i, j))))) =
      plan S t w := by
    funext r
    refine Prod.ext rfl ?_
    funext i j
    simpa only [plan, Scheme.spanIndex_hostSpan, Scheme.hostSpan_owner] using read_get S t w r (S.hostSpan (i, j))
  rw [← e]
  exact h

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Prepare
end

/-! # The three shared terminal lookup tables -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring
open scoped Classical
variable {F : Type} [Field F] (S : Scheme F) (t w : ℕ)

def labels : Finset (Table F) := {Dictionary.label S t, Header.label S, Prepare.label S t w}

theorem labels_card : (labels S t w).card ≤ 3 := by
  unfold labels
  have := Finset.card_insert_le (Header.label S) {Prepare.label S t w}
  have := Finset.card_insert_le (Dictionary.label S t) {Header.label S, Prepare.label S t w}
  simp only [Finset.card_singleton] at *
  omega

def arity := Dictionary.arity S t + Header.arity S + Prepare.arity S w

theorem arity_le (i : Rates.Size) : arity i.S i.t i.w ≤ 2 ^ (i.S.e + i.t) + 64 * i.T := by
  simp only [arity, Dictionary.arity, Dictionary.header, Header.arity, Header.key, Prepare.arity,
    Prepare.key, Prepare.answer, SpanPlan.header]
  repeat' rw [Format.width_pair]
  rw [Format.width_vec, Format.width_bit, mul_one]
  repeat' rw [Format.width_addr]
  unfold Scheme.spanRows Rates.Size.w Rates.Size.T Rates.Size.B Rates.Size.k height
  have := Nat.lt_two_pow_self (n := i.S.d)
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

/-! # Compiling both transfer scripts in parallel -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Prepare
open Coloring
variable {F : Type} (S : Scheme F) (t w : ℕ)
local notation "m" => S.m
local notation "z" => S.d + 1
local notation "n" => S.spanRows

abbrev both := (Emit.source m z w n).pair (Outer.input m z w n)
abbrev commands := (Payload.Script m m z w n).pair (Payload.Script m m 0 w n)

def separate (x : (target S w).obj) : (both S w).obj :=
  let a := fun i j => (x.2 i j).1
  ((x.1, a, fun i j => (x.2 i j).2.1), (a, fun i j => (x.2 i j).2.2))

def programs (r : S.format.obj) : (commands S w).obj :=
  (SpanPlan.emit (perm S r) (send S t w r, take S t w r), Outer.script (send S t w r, outer S w r))

def spending (c : ℕ) := cost S w c +
  4 * ((target S w).width + 2 * (both S w).width + (Emit.cost m z w n + Outer.cost m z w n))

variable [Field F]

private theorem divide : Circuit F (target S w) (both S w) (separate S w)
    ((target S w).width + 2 * (both S w).width) := by
  let e : (both S w).pins → (target S w).pins
    | .inl (.inl i) => .inl i
    | .inl (.inr (.inl (i, j, k))) => .inr (i, j, .inl k)
    | .inl (.inr (.inr (i, j, k))) => .inr (i, j, .inr (.inl k))
    | .inr (.inl (i, j, k)) => .inr (i, j, .inl k)
    | .inr (.inr (i, j, k)) => .inr (i, j, .inr (.inr k))
  exact Circuit.project e (by rintro _ ((i|i|i)|i|i) <;> rfl)

theorem scripts {u c : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (ha : arity S w ≤ u) (hl : label S t w ∈ L)
    (hn : Circuit F S.format (nav S) (fun r => (perm S r, flags S r)) c) :
    Map F u L S.format (commands S w) (programs S t w) (spending S w c) := by
  have send := (Emit.circuit m z w n F).par (Outer.circuit F m z w n)
  exact (realize S t w hu ha hl hn).comp (Map.circuit hu ((divide S w).comp send))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Prepare
end

/-! # Computing all the terminal instructions from the common records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring
open scoped Classical
variable (i : Rates.Size)

def orderCost := 20 * i.S.format.width + Prepare.spending i.S i.w (linkCost i.S) + i.header

theorem generate (hm : 1 ≤ i.S.m) (hi : i.S.m ≤ i.W.w) {u : ℕ} {L : Set (Table i.F)}
    (hu : 3 ≤ u) (ha : arity i.S i.t i.w ≤ u) (hl : (↑(labels i.S i.t i.w) : Set _) ⊆ L) :
    Map i.F u L i.S.format (instruction i.S i.V i.t i.p i.w i.n)
      (orders i.S i.V i.t i.w) (orderCost i) := by
  have hs : Prepare.arity i.S i.w ≤ u := by unfold arity at ha; omega
  have hh : Header.arity i.S ≤ u := by unfold arity at ha; omega
  obtain ⟨c, hc, tag⟩ := i.W.tag i.S.m i.v hm hi (Nat.le_add_left ..)
  have e : Header.cost i.S i.V i.t i.v c ≤ i.header := by
    unfold Rates.Size.header Rates.Size.c Header.cost Redistribute.cost
    gcongr
  have h₁ := Prepare.scripts i.S i.t i.w hu hs (hl (by simp [labels])) (links_net i.S)
  have h₂ := (Header.realize (V:=i.V) (t:=i.t) hu hh (hl (by simp [labels])) tag
    (Nat.le_add_right ..)).mono e
  exact Map.pair hu h₁ h₂

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Apply -/

/-! # Fetching ordered labels after changing the host and block sets -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Receive
open Coloring

abbrev Input (m d n l m' d' a p t : ℕ) (A : Format) :=
  Format.pair (Fmt.rows m d n (.addr l))
    (Fmt.bank m' d' (.vec a (A.pair (.vec t (.pair (.addr p) (.addr n))))))

abbrev Output (m d _n l m' d' a p t : ℕ) (A : Format) :=
  Fmt.bank m' d' (.pair (.vec p (.addr m))
    (.pair (.vec p (.vec d (.addr m))) (.vec a (A.pair (.vec t (.addr l))))))

def cost (m d n l m' d' a p t : ℕ) (A : Format) (v c : ℕ) :=
  gatherCost m d v c + 500 * ((Input m d n l m' d' a p t A).width +
    (Output m d n l m' d' a p t A).width + 2 ^ (m + d) * (2 ^ d * m + 2 ^ n * l) +
    2 ^ m' * (2 ^ p * (2 ^ n * l) + 2 ^ n * (100 + n + 2 ^ p + 2 ^ t + l) ^ 100))

variable {m d n l m' d' a p t : ℕ} {A : Format}
variable (parent : B m' → B m) (step : B p → Option (B d))

local notation "X" => Input m d n l m' d' a p t A
local notation "Y" => Output m d n l m' d' a p t A

def nav (x : (X).obj) (i : B m') (j : B p) : B m :=
  (step j).elim (parent i) (x.1 (parent i)).1

def receive (x : (X).obj) : (Y).obj := fun i =>
  ((x.2 i).1, nav parent step x i, fun j => (x.1 (nav parent step x i j)).1,
   fun k => (((x.2 i).2 k).1, fun b =>
     let e := ((x.2 i).2 k).2 b
     (x.1 (nav parent step x i e.1)).2 e.2))

local notation "R" => Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l))
local notation "G" => Format.vec m (Format.vec d R)
local notation "Side" => Fmt.bank m' d' (Format.pair (Format.vec p (Format.addr m))
  (Format.pair (Format.vec p (Format.vec d (Format.addr m))) (Format.vec a A)))
local notation "Ask" => Format.vec m' (Format.pair (Format.vec p (Format.vec n (Format.addr l)))
  (Format.vec a (Format.vec t (Format.pair (Format.addr p) (Format.addr n)))))
local notation "Got" => Format.vec m' (Format.vec a (Format.vec t (Format.addr l)))

private def prep (x : (X).obj) : ((X).pair (Fmt.bank m d R)).obj :=
  (x, fun i => ((x.1 i).1, x.1 i))

private def remote (x : ((X).pair G).obj) (i : B m') (j : B p) : (R).obj :=
  (step j).elim (x.1.1 (parent i)) (x.2 (parent i))

private def spread (x : ((X).pair G).obj) : ((Side).pair Ask).obj :=
  (fun i => ((x.1.2 i).1, nav parent step x.1 i, fun j => (remote parent step x i j).1,
     fun k => ((x.1.2 i).2 k).1),
   fun i => (fun j => (remote parent step x i j).2, fun k => ((x.1.2 i).2 k).2))

private def join (x : ((Side).pair Got).obj) : (Y).obj := fun i =>
  ((x.1 i).1, (x.1 i).2.1, (x.1 i).2.2.1, fun k => ((x.1 i).2.2.2 k, x.2 i k))

variable {F : Type} [Field F]

private theorem prep_net : Circuit F X ((X).pair (Fmt.bank m d R)) prep
    ((X).width + 2 * ((X).pair (Fmt.bank m d R)).width) := by
  let tap : ((X).pair (Fmt.bank m d R)).pins → (X).pins
    | .inl z => z
    | .inr (i, .inl z) => .inl (i, .inl z)
    | .inr (i, .inr z) => .inl (i, z)
  exact Circuit.project tap (by rintro x (z|⟨i, z|z⟩) <;> rfl)

private theorem spread_net : Circuit F ((X).pair G) ((Side).pair Ask) (spread parent step)
    (((X).pair G).width + 34 * ((Side).pair Ask).width) := by
  have tap (i : B m') (j : B p) (z : (R).pins) :
      ∃ w, ∀ x, (R).code (remote parent step x i j) z = ((X).pair G).code x w := by
    cases h : step j with
    | none => exact ⟨.inl (.inl (parent i, z)), fun _ => by rw [remote, h]; rfl⟩
    | some k => exact ⟨.inr (parent i, k, z), fun _ => by rw [remote, h]; rfl⟩
  apply Window.Tile.project_const
  rintro (⟨i, z|⟨j, z⟩|⟨j, z⟩|⟨k, z⟩⟩|⟨i, ⟨j, z⟩|⟨k, z⟩⟩)
  · exact .inl ⟨.inl (.inr (i, .inl z)), fun _ => rfl⟩
  · change (∃ w, ∀ x, (Format.addr m).code (nav parent step x.1 i j) z = ((X).pair G).code x w) ∨
      ∃ b, ∀ x : ((X).pair G).obj, (Format.addr m).code (nav parent step x.1 i j) z = b
    cases h : step j with
    | none => exact .inr ⟨(Format.addr m).code (parent i) z, fun _ => by rw [nav, h]; rfl⟩
    | some k => exact .inl ⟨.inl (.inl (parent i, .inl (k, z))), fun _ => by rw [nav, h]; rfl⟩
  · exact .inl (tap i j (.inl z))
  · exact .inl ⟨.inl (.inr (i, .inr (k, .inl z))), fun _ => rfl⟩
  · exact .inl (tap i j (.inr z))
  · exact .inl ⟨.inl (.inr (i, .inr (k, .inr z))), fun _ => rfl⟩

private theorem join_net : Circuit F ((Side).pair Got) Y join
    (((Side).pair Got).width + 2 * (Y).width) := by
  let tap : (Y).pins → ((Side).pair Got).pins
    | (i, .inl z) => .inl (i, .inl z)
    | (i, .inr (.inl z)) => .inl (i, .inr (.inl z))
    | (i, .inr (.inr (.inl z))) => .inl (i, .inr (.inr (.inl z)))
    | (i, .inr (.inr (.inr (k, .inl z)))) => .inl (i, .inr (.inr (.inr (k, z))))
    | (i, .inr (.inr (.inr (k, .inr z)))) => .inr (i, k, z)
  exact Circuit.project tap (by rintro x ⟨i, z|z|z|⟨k, z|z⟩⟩ <;> rfl)


variable {u v c : ℕ} {L : Set (Table F)} {I : Type*}

/-- Only the old graph needs to be reciprocal. Each old host sends its neighbor
list and block labels together. The fixed parent and step maps then place the
required lists at the new hosts before any block requests are resolved. -/
theorem run (hu : 3 ≤ u) (ha : a ≤ n) (ht : Access F u L (m + d) v c)
    (hv : 2 ^ d * m + 2 ^ n * l ≤ v) (x : I → (X).obj)
    (hx : ∀ i, Fmt.Reciprocal (.vec n (.addr l)) (x i).1) :
    Computes F u L X Y x (fun i => receive parent step (x i)) (fun _ => 1)
      (cost m d n l m' d' a p t A v c) := by
  have start := Computes.of_map (L := L) (x := x) (Map.circuit hu (prep_net (F := F))) (fun _ => rfl)
  have keep := Computes.of_map (L := L) (x := x) (Map.circuit hu (Circuit.id F X)) (fun _ => rfl)
  have move := gather_neighbors R hu ht (by simpa using hv)
    (fun i => (prep (x i)).2) hx
  let y (i : I) : ((X).pair G).obj := (x i, Fmt.gather R (prep (x i)).2)
  have pick (i : I) (j : B m') (k : B p) :
      remote parent step (y i) j k = (x i).1 (nav parent step (x i) j k) := by
    unfold remote nav
    cases step k <;> rfl
  have read := Circuit.map (fun _ : B m' => _) (fun _ => local_read F n a p t l ha)
  have endNet := ((spread_net (F := F) (d' := d') (A := A) parent step).comp
    ((Circuit.id F Side).par read)).comp (join_net (n := n))
  have stop := Computes.of_map (L := L) (x := y) (y := fun i => receive parent step (x i))
    (Map.circuit hu endNet) (by
      intro i
      simp only [Function.comp_apply, Prod.map, id_eq, spread, pick]
      rfl)
  have done := (start.comp (keep.par move)).comp stop
  simp only [mul_one] at done
  refine done.mono ?_
  have hb : (Fmt.bank m d R).width ≤ 2 * (X).width := by
    simp only [Input, Fmt.bank, Fmt.rows, Format.width_pair, Format.width_vec, mul_add]
    omega
  have hg : (G).width = 2 ^ (m + d) * (2 ^ d * m + 2 ^ n * l) := by
    simp only [Format.width_pair, Format.width_vec, Format.width_addr, pow_add, mul_assoc]
  have hs : (Side).width + (Got).width = (Y).width := by
    simp only [Output, Fmt.bank, Format.width_pair, Format.width_vec, mul_add]
    omega
  have hq : (Ask).width ≤ 2 ^ m' * (2 ^ p * (2 ^ n * l)) + (X).width := by
    simp only [Input, Fmt.bank, Format.width_pair, Format.width_vec, Format.width_addr, mul_add]
    omega
  unfold cost
  rw [Format.width_pair X (Fmt.bank m d R), Format.width_pair X G, Format.width_pair Side Ask,
    Format.width_pair Side Got, mul_add (2 ^ m')]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Receive
end

/-! # Wiring the requests for old attachment labels -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring
open scoped Classical

variable {F : Type} {D Y : Template F} (A : Attachment D) (Y : Template F) (k p : ℕ)

abbrev Requests := A.format.pair
  (Y.format.pair (.vec Y.scheme.m (.vec Y.scheme.h (.pair .bit (A.orders Y k p)))))

abbrev Inputs := Receive.Input D.scheme.m D.scheme.d D.scheme.h A.ℓ
  Y.scheme.m Y.scheme.d Y.scheme.h p (depth Y k) (A.ticket Y k p)

variable {A Y k p}

private theorem question_pin (self : B p) (b : (ask (D := D) Y k p).pins) :
    (∃ w, ∀ x, (ask (D := D) Y k p).code (A.question self x) b =
      (A.ticket Y k p).code x w) ∨
    ∃ c, ∀ x : (A.ticket Y k p).obj, (ask (D := D) Y k p).code (A.question self x) b = c := by
  let H := Format.pair (.addr p) (.addr D.scheme.h)
  obtain ⟨i, z⟩ := b
  change (∃ w, ∀ x, H.code (A.question self x i) z = (A.ticket Y k p).code x w) ∨
    ∃ c, ∀ x : (A.ticket Y k p).obj, H.code (A.question self x i) z = c
  by_cases hi : ∃ j, request Y k j = i
  · obtain ⟨l|l, rfl⟩ := hi
    · simp only [question, (request Y k).injective.extend_apply, Sum.elim_inl]
      rcases z with z|z
      · exact .inl ⟨.inr (.inr (.inl (l, .inr (.inl z)))), fun _ => rfl⟩
      · exact .inl ⟨.inr (.inr (.inl (l, .inr (.inr (.inl z))))), fun _ => rfl⟩
    · simp only [question, (request Y k).injective.extend_apply, Sum.elim_inr]
      rcases z with z|z
      · exact .inr ⟨(Format.addr p).code self z, fun _ => rfl⟩
      · exact .inl ⟨.inr (.inr (.inr (l, .inr (.inl z)))), fun _ => rfl⟩
  · exact .inr ⟨H.code (self, 0) z, fun _ => by rw [question, Function.extend_apply' _ _ _ hi]⟩

namespace Query
variable (q : Query A Y k p) (self : B p)

def requests : (A.Requests Y k p).obj := (q.old, q.fresh, fun i j => (q.ticketAt i j).2)

def inputs : (A.Inputs Y k p).obj :=
  (A.rows q.old, fun i => (Y.nav q.fresh i, fun j => (q.ticketAt i j, A.question self (q.ticketAt i j))))

theorem inputs_net [Field F] {u : ℕ} {L : Set (Table F)} {I : Type*}
    (hu : 3 ≤ u) (q : I → Query A Y k p) (self : B p) :
    Computes F u L (A.Requests Y k p) (A.Inputs Y k p)
      (fun i => (q i).requests) (fun i => (q i).inputs self) (fun _ => 1)
      (4 * ((A.Requests Y k p).width + 34 * (A.Inputs Y k p).width)) := by
  let X := A.Requests Y k p
  let Z := A.Inputs Y k p
  let T := A.ticket Y k p
  let pull (i : B Y.scheme.m) (j : B Y.scheme.h) (x : X.obj) : T.obj :=
    ((x.2.1.1 i).2 j, x.2.2 i j)
  let f (x : X.obj) : Z.obj :=
    (A.rows x.1, fun i => (Y.nav x.2.1 i, fun j => (pull i j x, A.question self (pull i j x))))
  have ht (i : B Y.scheme.m) (j : B Y.scheme.h) (z : T.pins) :
      ∃ w, ∀ x, T.code (pull i j x) z = X.code x w := by
    rcases z with z|z
    · exact ⟨.inr (.inl (.inl (i, .inr (j, z)))), fun _ => rfl⟩
    · exact ⟨.inr (.inr (i, j, z)), fun _ => rfl⟩
  have net : Circuit F X Z f (X.width + 34 * Z.width) := by
    apply Window.Tile.project_const
    rintro (⟨i, z|z⟩ | ⟨i, z|⟨j, z|z⟩⟩)
    · exact .inl ⟨.inl (.inl (.inl (i, .inl z))), fun _ => rfl⟩
    · exact .inl ⟨.inl (.inr (i, z)), fun _ => rfl⟩
    · exact .inl ⟨.inr (.inl (.inl (i, .inl z))), fun _ => rfl⟩
    · exact .inl (ht i j z)
    · rcases question_pin (A := A) (Y := Y) (k := k) self z with ⟨w, hw⟩ | ⟨b, hb⟩
      · obtain ⟨l, hl⟩ := ht i j w
        exact .inl ⟨l, fun x => (hw (pull i j x)).trans (hl x)⟩
      · exact .inr ⟨b, fun x => hb (pull i j x)⟩
  exact Computes.of_map (Map.circuit hu net) (fun _ => rfl)

end Query
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Computing the inspection records for a family of attachment queries -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring

variable {F : Type} {D Y : Template F} (A : Attachment D) (Y : Template F) (k p : ℕ)

def reviewCost (v c v' c' : ℕ) :=
  4 * ((A.Requests Y k p).width + 34 * (A.Inputs Y k p).width) +
  Receive.cost D.scheme.m D.scheme.d D.scheme.h A.ℓ Y.scheme.m Y.scheme.d Y.scheme.h p
    (depth Y k) (A.ticket Y k p) v c +
  Inspect.cost D.scheme.m D.scheme.d Y.scheme.m Y.scheme.d p Y.scheme.h (A.bundle Y k p) v' c'

variable {A Y k p} [Field F] {u v c v' c' : ℕ} {L : Set (Table F)} {I : Type*}

/-- The two exchanges use the old and new host graphs respectively.
The parent map and the choice of steps are fixed across the family. -/
theorem Query.review_net (hu : 3 ≤ u) (ha : Y.scheme.h ≤ D.scheme.h)
    (ht : Access F u L (D.scheme.m + D.scheme.d) v c)
    (hv : 2 ^ D.scheme.d * D.scheme.m + 2 ^ D.scheme.h * A.ℓ ≤ v)
    (ht' : Access F u L (Y.scheme.m + Y.scheme.d) v' c')
    (hv' : (Inspect.Packet D.scheme.m D.scheme.d p Y.scheme.h (A.bundle Y k p)).width ≤ v')
    (parent : B Y.scheme.m → B D.scheme.m) (step : B p → Option (B D.scheme.d))
    (Q : I → Query A Y k p) (self : B p)
    (nav : ∀ i j l, (Q i).M.nav j l = (step l).elim (parent j) (D.nav (Q i).old.1 (parent j)))
    (oldRecip : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (Q i).old.1.1)
    (newRecip : ∀ i, Fmt.Reciprocal (.vec Y.scheme.h (.addr Y.scheme.ℓ)) (Q i).fresh.1) :
    Computes F u L (A.Requests Y k p) (.vec Y.scheme.m (.vec Y.scheme.h (A.Review Y k p)))
      (fun i => (Q i).requests) (fun i => (Q i).review self) (fun _ => 1)
      (A.reviewCost Y k p v c v' c') := by
  let X i := (Q i).inputs self
  let Z i := Receive.receive parent step (X i)
  have pre := Query.inputs_net (L := L) hu Q self
  have fetch := Receive.run parent step hu ha ht hv X oldRecip
  have post := Inspect.run hu ht' hv' Z newRecip
  have he (i : I) : Inspect.view (Z i) = (Q i).review self := by
    have hn : (Q i).M.nav = Receive.nav parent step (X i) :=
      funext fun j => funext fun l => nav i j l
    funext j l
    unfold Query.review Query.received
    rw [hn]
    rfl
  have done := (pre.comp fetch).comp post
  simp only [he, mul_one] at done
  exact done

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-!
# Rebuilding the attached network with one short dictionary

The same dictionary reads the two local records and the shared
address mask at each occurrence. Its arity does not include the
width of a global host name.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (Y : Template F) (k p : ℕ)

def rebuildWidth := (A.Review Y k p).width + (A.transport Y k).ℓ

def rebuildLabel (self : B p) (x : (A.Review Y k p).obj) : B (A.transport Y k).ℓ :=
  (A.record Y k).serial (rebuild self x)

def rebuildGate (self : B p) :=
  weightTable (A := A.Review Y k p) (D := .addr (A.transport Y k).ℓ)
    (A.rebuildLabel Y k p self) (fun _ => (1 : F))

def rebuildCost (v c v' c' : ℕ) :=
  24 * (A.Requests Y k p).width + 8 * Y.format.width + A.reviewCost Y k p v c v' c' +
    2 ^ Y.scheme.m * (2 ^ Y.scheme.h * (1 + A.rebuildWidth Y k p))

theorem rebuild_arity (self : B p) : wd (A.rebuildGate Y k p self).1 + wd (A.rebuildGate Y k p self).2.1 =
    A.rebuildWidth Y k p := by
  simp only [rebuildGate, weightTable, lookup, wd_word, rebuildWidth]
  rw [Format.width_addr]

variable {A Y k p}

abbrev Query.result (q : Query A Y k p) := q.R.write q.old q.fresh q.active (q.R.links q.old q.fresh q.M)

theorem Query.rebuild_net {u v c v' c' : ℕ} {L : Set (Table F)} {I : Type*}
    (hu : 3 ≤ u) (ha : Y.scheme.h ≤ D.scheme.h)
    (ht : Access F u L (D.scheme.m + D.scheme.d) v c)
    (hv : 2 ^ D.scheme.d * D.scheme.m + 2 ^ D.scheme.h * A.ℓ ≤ v)
    (ht' : Access F u L (Y.scheme.m + Y.scheme.d) v' c')
    (hv' : (Inspect.Packet D.scheme.m D.scheme.d p Y.scheme.h (A.bundle Y k p)).width ≤ v')
    (parent : B Y.scheme.m → B D.scheme.m) (step : B p → Option (B D.scheme.d))
    (Q : I → Query A Y k p) (self : B p)
    (nav : ∀ i j l, (Q i).M.nav j l = (step l).elim (parent j) (D.nav (Q i).old.1 (parent j)))
    (oldRecip : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (Q i).old.1.1)
    (newRecip : ∀ i, Fmt.Reciprocal (.vec Y.scheme.h (.addr Y.scheme.ℓ)) (Q i).fresh.1)
    (back : ∀ i j, (Q i).M.nav j self = (Q i).R.parent j)
    (fit : A.rebuildWidth Y k p ≤ u) (allow : A.rebuildGate Y k p self ∈ L) :
    Computes F u L (A.Requests Y k p) (A.transport Y k).format
      (fun i => (Q i).requests) (fun i => (Q i).result) (fun _ => 1)
      (A.rebuildCost Y k p v c v' c') := by
  let X := A.Requests Y k p
  let E := A.Review Y k p
  let H := Format.addr (A.transport Y k).ℓ
  let μ := A.rebuildLabel Y k p self
  have hwidth : E.width + H.width = A.rebuildWidth Y k p := by rw [show H.width = _ from Format.width_addr _]; rfl
  have localMap : Map F u L E H μ (1 + A.rebuildWidth Y k p) := by
    rw [← hwidth, ← add_assoc]
    exact Kernel.lookup (hwidth.le.trans fit) allow
  have inspect := review_net hu ha ht hv ht' hv' parent step Q self nav oldRecip newRecip
  have decode := Map.vec (t := Y.scheme.m) _ (fun _ =>
    Map.vec (t := Y.scheme.h) _ (fun _ => localMap))
  have codes := inspect.comp (Computes.of_map decode (y := fun i => (Q i).result.2) (by
    intro i
    funext j t
    exact congrArg (A.record Y k).serial ((Q i).rebuild_eq self (back i) j t)))
  have keep : Circuit F X Y.format (fun r => r.2.1) (X.width + 2 * Y.format.width) :=
    Circuit.project (Sum.inr ∘ Sum.inl) (fun _ _ => rfl)
  have view := Computes.of_map (x := fun i => (Q i).requests) (L := L) (Map.circuit hu keep) (fun _ => rfl)
  have h := view.pair hu codes
  simp only [mul_one] at h
  exact h.mono (by unfold rebuildCost; unfold X; omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Withdrawing core scalars while preserving attachment requests -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Assembly Coloring Packing
open scoped Classical

variable {F : Type} [Field F]

namespace BatchDescent.Trail.Move
variable {S U : Scheme F} {k : ℕ}

abbrev sweep (M : Move S U k) : Move S U.sweep k := ⟨M.nav, M.read⟩

theorem Agrees.sweep {x y : Wire} {G H : Diagram F x y}
    {r : S.format.obj} {s : U.format.obj} {M : Move S U k}
    {p : S.Presentation r G} {q : U.Presentation s H}
    (h : M.Agrees p q) : M.sweep.Agrees p q.sweep := by
  have hb (j : slots x ⊕ slots y) : (q.sweep.boundary j).val = (q.boundary j).val := by
    cases j with
    | inl i => exact q.sweep_end (.inl (.inl i))
    | inr i => exact q.sweep_end (.inr (.inl i))
  constructor
  · intro j
    rw [hb]
    exact h.mapped j
  · intro w hw
    obtain ⟨j, hj⟩ := h.active w hw
    exact ⟨j, by rw [hb]; exact hj⟩

end BatchDescent.Trail.Move

namespace Assembly.Attachment
variable {D Y : Template F} {A : Attachment D} {k p : ℕ}

namespace Relocation

abbrev sweep (R : A.Relocation Y k) : A.Relocation Y.sweep k := ⟨R.parent, R.prev⟩

variable {T : Type} [Fintype T] {x y a b : Wire} {u v : ℕ} {L : Fringe x y T}
  {G : HostNet F L D.scheme.h u} {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y}
  {r : A.format.obj} {s : Y.format.obj} {q : A.Encloses r G Z} {e : Y.Encodes s H}

theorem Moves.sweep {R : A.Relocation Y k} {slot : T → B k} (h : R.Moves q e slot) :
    R.sweep.Moves q e.sweep slot := ⟨h.positive, h.iff⟩

theorem WriteActive.sweep {live : B Y.scheme.m → B Y.scheme.h → Bool} (h : WriteActive e live) :
    WriteActive e.sweep live := h

end Relocation

abbrev Query.sweep (q : A.Query Y k p) : A.Query Y.sweep k p :=
  ⟨q.R.sweep, q.M.sweep, q.old, q.fresh, q.active⟩

def Query.sweep_weight (q : A.Query Y k p) : F := Fmt.weight Y.scheme.scalar q.fresh.1

def sweepCost (A : Attachment D) (Y : Template F) (k p : ℕ) :=
  4 * A.format.width +
    (updateCost Y.scheme.m Y.scheme.d Y.scheme.h (.addr Y.scheme.ℓ) (.addr Y.scheme.ℓ) +
      4 * (Format.vec Y.scheme.m Y.header).width +
      4 * (Format.vec Y.scheme.m (.vec Y.scheme.h (.pair .bit (A.orders Y k p)))).width)

theorem Query.sweep_net {u : ℕ} {L : Set (Table F)} {I : Type*}
    (q : I → A.Query Y k p) (hu : 3 ≤ u) (ha : 2 * Y.scheme.ℓ ≤ u)
    (hl : BatchDescent.Snapshot.sweepTable Y ∈ L) :
    Computes F u L (A.Requests Y k p) (A.Requests Y.sweep k p)
      (fun i => (q i).requests) (fun i => (q i).sweep.requests)
      (fun i => (q i).sweep_weight) (A.sweepCost Y k p) := by
  let B := Format.addr Y.scheme.ℓ
  let V := Format.vec Y.scheme.m (.vec Y.scheme.h (.pair .bit (A.orders Y k p)))
  have step := update (m := Y.scheme.m) (d := Y.scheme.d) (h := Y.scheme.h) (A := B) (D := B)
    id Y.scheme.scalar hu (by simpa [B, two_mul] using ha) hl
  have keep (X : Format) := Action.of_map (Map.circuit (L := L) hu (Circuit.id F X))
  have run := (keep A.format).par ((step.par (keep (.vec Y.scheme.m Y.header))).par (keep V))
  simp only [one_mul, mul_one] at run
  exact Computes.of_action run (fun _ => rfl) (fun _ => rfl)

end Assembly.Attachment
end OAI.LinearAlgebra.MatrixExponent
end

/-! # Applying a validated move and core sweep to an attached frame -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Query
open Packing Coloring BatchDescent
open scoped Classical

variable {F : Type} [Field F] {T : Type} [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D}
  {k m u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u} {H : HostNet F L Y.scheme.h v}
  {Z : Border F T a b x y} (q : A.Query Y k m)
  {old : A.Encloses q.old G Z} {fresh : Y.Encodes q.fresh H} {slot : T → B k}
  (h : q.R.Moves old fresh slot) (ok : Relocation.WriteActive fresh q.active)
  (move : q.M.Agrees old.core.post.toPresentation fresh.post.toPresentation) (full : Y.full = true)

def apply : (A.transport Y.sweep k).Data a b v :=
  ⟨T, x, y, L, H.sweep, Z, q.sweep.result, h.sweep.enclose ok.sweep move.sweep full⟩

theorem fits {height : ℕ} (fit : A.scheme.Fits (A.rows q.old) (volume a b D.scheme.m) height) :
    (q.apply h ok move full).Fits height :=
  h.sweep.fits ok.sweep move.sweep full fit

theorem floor {w : ℕ} (low : ∀ j, w ≤ fresh.post.toPresentation.borderWidth j) :
    ∀ j, w ≤ (q.apply h ok move full).q.core.post.toPresentation.borderWidth j := low

theorem spare {δ : ℝ} {N : ℕ} (hd : 0 < δ) (charge : ∀ t, δ ≤ L.scale * L.charge t)
    (bound : ∀ v i, H.load v i ≤ (N : ℝ) * δ) :
    A.Sparse Y.sweep k N (q.apply h ok move full).raw :=
  q.sweep.R.sparse (q.apply h ok move full).q hd charge bound

theorem exterior (j : slots a ⊕ slots b) :
    let v := ((q.apply h ok move full).q.pres.boundary j).val
    let w := (old.pres.boundary j).val
    q.sweep.R.kept q.old v.1.1 = some w.1.1 ∧ v.1.2 = A.outer Y.sweep w.1.2 ∧ v.2.val = w.2.val :=
  h.sweep.exterior_pin ok.sweep move.sweep full j

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Query
end

/-! # Control and contraction share the same three cost scales -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Rates
open Coloring

private theorem localWidth : Short (fun i => Prepare.arity i.S i.w) := by
  have base : Short Size.T := BatchDescent.Phase.Poly.of_le Size.t_two fun _ => le_rfl
  refine ((num 64).short.mul base).mono fun i => ?_
  have h := arity_le i
  unfold arity Dictionary.arity at h
  omega

private theorem key : Short (fun i => (Prepare.key i.S).width) :=
  localWidth.mono fun _ => Nat.le_add_right ..
private theorem answer : Short (fun i => (Prepare.answer i.S i.w).width) :=
  localWidth.mono fun _ => Nat.le_add_left ..

private theorem pair {A D : Size → Format}
    (a : Work (fun i => (A i).width)) (b : Work (fun i => (D i).width)) :
    Work (fun i => ((A i).pair (D i)).width) :=
  (a.add b).mono fun _ => (Format.width_pair ..).le

private theorem grid {A : Size → Format} (h : Short (fun i => (A i).width)) :
    Work (fun i => (Format.vec i.S.m (.vec i.n (A i))).width) :=
  (Work.spans h).mono fun _ => by rw [Format.width_vec, Format.width_vec, Size.spans, mul_assoc]

private theorem bothWidths : Work (fun i => (Prepare.both i.S i.w).width) := by
  have split (A D : Format) : A.width ≤ (A.pair (A.pair D)).width ∧
      D.width ≤ (A.pair (A.pair D)).width := by simp only [Format.width_pair]; omega
  have left : Short (fun i => (SpanPlan.header i.w i.p i.n).width) :=
    answer.mono fun _ => (split _ _).1
  have right : Short (fun i => (SpanPlan.header i.w 0 i.n).width) :=
    answer.mono fun _ => (split _ _).2
  exact pair (pair names (pair (grid left) (grid left))) (pair (grid left) (grid right))

private theorem traffic : Work (fun i => linkCost i.S) := by
  have f := ((num 100).long.add (m.add links.long)).pow 24
  exact format.add ((Work.hosts f).scale (num 512))

private theorem prepare : Work (fun i => Prepare.cost i.S i.w (linkCost i.S)) := by
  have mask : Work (fun i => (Flags i.S).width) :=
    (Work.hosts neighbors.long).mono fun _ => by
      rw [Flags, Format.width_vec, Format.width_vec, Format.width_bit, mul_one]
  have src := (pair format (pair names mask)).add ((pair names (grid key)).scale (num 34))
  have q := (((format.scale (num 5)).add format).add traffic).add src
  have slot := Work.spans (((num 1).short.add key).add answer)
  refine ((q.scale (num 4)).add ((names.scale (num 4)).add slot)).mono fun i => ?_
  unfold Prepare.cost Size.spans
  rw [mul_assoc i.hosts]

theorem order : Work orderCost := by
  have stage := ((pair names (grid answer)).add (bothWidths.scale (num 2))).add (emit.add project)
  exact ((format.scale (num 20)).add (prepare.add (stage.scale (num 4)))).add header

theorem terminal : Work (fun i => 8 * i.S.format.width + orderCost i + i.price) :=
  ((format.scale (num 8)).add order).add price

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Rates
end

/-! # Checking internal and exterior wires when contracting the terminal network -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj} {t V V' k' w z : ℕ}
  {peer : B (S.m + z) → B (S.m + z)} {send take : SpanPlan.Entries S.m w z S.spanRows}
  {b : SpanPlan.Entries S.m w 0 S.spanRows}

local notation "I" => PeerLayout.S S.m V (height S t) S.m V (height S t) (2 ^ z)
local notation "O" => PeerLayout.S S.m V (height S t) S.m V' k' 1
local notation "P" => Payload.Script.decode le_rfl (SpanPlan.emit peer (send, take))
local notation "Q" => Payload.Script.decode le_rfl (Outer.script (send, b))

theorem shipment (h : Fits S r V t) (hx : S.Fits r V' k') (ok : S.Proper r) (hn : Neutral S r)
    (hw : height S t < w) (hw' : k' < w) (inner : Inner S r t peer send take)
    (hb : ∀ i j, (b i j).2.1.val = S.extent r i j) (ho : ∀ i j, (b i j).2.2 = j)
    (x : S.exposed r → Bool) :
    ∑ a, ((I).kernel F (P, a) a * (O).kernel F (Q, a) (S.store r hx x)) * localValue h a = S.eval r x := by
  apply contract h hn x
  · intro a ha
    have hh : (I).Carries P a a := by
      by_contra he
      simp only [Channels.kernel, if_neg he, zero_mul, ne_eq, not_true_eq_false] at ha
    exact ((inner.carries ok h hw a).mp hh).1
  · intro v
    have hi := inner.carries_store ok h hw v
    have he := Outer.correct h hx send b hw hw' inner.lengths hb ho v x
    simp only [Channels.kernel, hi, he, Scheme.Agrees]
    by_cases hext : ∀ i : S.exposed r, v i.val = x i
    · simp [hext]
    · simp only [hext, false_and, ite_false, mul_zero]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

/-! # Evaluating the generated command on a valid presentation -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj} {V t w V' k : ℕ}

theorem value_orders (h : Fits S r V t) (hx : S.Fits r V' k)
    (hp : S.Proper r) (hr : Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) r)
    (hn : Neutral S r) (hw : height S t < w) (hk : k < w) (x : S.exposed r → Bool) :
    value S V t V' k (S.d + 1) w S.spanRows (orders S V t w r) (S.store r hx x) = S.eval r x := by
  have ht : t < w := (by unfold height at hw; omega)
  have he := shipment h hx hp hn hw hk (inner_plan S r hp hr ht) (outer_length S r h ht)
    (fun _ _ => rfl) x
  unfold value orders
  simp only [Header.correct h, Dictionary.weight_encode]
  exact he

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

/-!
# Frozen station addresses in a grouping

A frozen station stays in its own colony. The old within-group block
suffix and the old seat identify the station even if its colony has
many blocks. Zero remains reserved for the new core station.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Packing Coloring History
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D)
    {P : Gadget F} {a : ℕ} {ha : a ≤ D.scheme.h} {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ}
    {hu : 0 < P.b * z} {hz : 0 < z} {e : ℕ}
    (t : D.Branch P a ha b k cost Δ C z σ hu) (M : Book D.scheme P z hz) (e cap : ℕ) (K : Template.Meter)

local notation "n" => (D.scheme.h - a)
local notation "Y" => D.after a Δ C M e cap K

def lookupSeat (g : B a) (iv : B (n + 1)) (live : Bool) (tags : B n → B (n + 1))
    (l : B (n + A.k)) : Option (B D.scheme.h × B A.k) :=
  let p := Match.rowIndex n A.k l
  if live = true ∧ tags p.1 = iv then some (D.position a ha g p.1, p.2) else none

def grouped : A.Relocation Y (n + A.k) where
  parent := D.parent a
  prev i j := A.lookupSeat (ha := ha) j (Match.rowIndex _ _ i).2 (D.childLive a t.r i)
    (D.tags a ha k cost Δ C t.r (D.parent a i) j)

def newSlot (s : t.T → B A.k) (i : t.T) : B (n + A.k) :=
  (Match.rowIndex n A.k).symm (cellIndex _ (suffix a (t.G.park i).2), s i)

theorem slot_pos (s : t.T → B A.k) (hs : ∀ i, s i ≠ 0) (i : t.T) : A.newSlot t s i ≠ 0 := by
  intro he
  have hf : (Match.rowIndex n A.k 0).2 = 0 := by apply Fin.ext; simp [Match.rowIndex]
  have hit := congrArg (fun w => (Match.rowIndex n A.k w).2) he
  rw [newSlot, Equiv.apply_symm_apply, hf] at hit
  exact hs i hit

omit [Field F] in
private theorem position_iff (i : B a) (j : B n) (t : Cell D.scheme.h) :
    D.position a ha i j = cellIndex _ t ↔
      i = cellIndex _ (ancestor ha t) ∧ j = cellIndex _ (suffix a t) := by
  unfold Template.position
  rw [(cellIndex _).injective.eq_iff, Equiv.symm_apply_eq]
  change (_, _) = (ancestor ha t, suffix a t) ↔ _
  rw [Prod.mk.injEq, Equiv.symm_apply_eq, Equiv.symm_apply_eq]

private theorem sameHost (i : t.T) :
    let w := splitAddr t.G.V a ha (t.G.park i)
    t.s.group.route t.s.matching (t.s.group.layout t.s.matching P t.i) w.1 w.2 =
      t.s.group.here w.1 w.2 := by
  intro w
  rcases t.s.group.route_cases t.s.matching (t.s.group.layout t.s.matching P t.i) w.1 w.2 with h|⟨f, h, _⟩
  · exact h
  · have hfixed : (t.G.regroup a ha).frozen w.1 := t.G.kept i
    exact (((t.G.regroup a ha).core f.val).1 (h.symm ▸ hfixed)).elim

variable (hc : Δ ≤ C)

theorem frozen_address (i : t.T) :
    let w := t.G.park i
    let g := ancestor ha w.2
    let j := suffix a w.2
    (t.layout hc).park i = ((w.1, (t.s.group.here (w.1, g) j).2), g) := by
  intro w g j
  exact congrArg (t.G.project a ha Δ C hc).place (sameHost t i)

theorem back_iff (slot : t.T → B A.k) (i : t.T) (u : B (D.size a)) (g : B a) (l : B (n + A.k)) :
    (A.grouped t M e cap K).back (u, g, l) =
      some (t.p.post.host (t.G.park i).1, t.p.post.block (t.G.park i).2, slot i) ↔
    (u, g, l) = (Child.host t.p.post.host n ((t.layout hc).park i).1,
      cellIndex a ((t.layout hc).park i).2, A.newSlot t slot i) := by
  let w := t.G.park i
  let host := t.p.post.host w.1
  let block := cellIndex _ (ancestor ha w.2)
  let suf := cellIndex _ (suffix a w.2)
  let iv := (t.s.group.here (w.1, ancestor ha w.2) (suffix a w.2)).2
  let dest := Child.host t.p.post.host n (w.1, iv)
  let s := Match.rowIndex n A.k
  let r := Match.rowIndex D.scheme.m (n + 1)
  have he : r dest = (host, intervalCode n iv) := Child.host_parts _ _
  have ht : D.tags a ha k cost Δ C t.r host block suf = intervalCode n iv := t.s.tags _ _ _
  have hv : D.childLive a t.r dest = true := (D.child_live a t.p _).mpr ⟨_, rfl⟩
  rw [frozen_address t hc i, t.p.block]
  change Option.map (Prod.mk (r u).1)
    (if D.childLive a t.r u = true ∧ D.tags a ha k cost Δ C t.r (r u).1 g (s l).1 = (r u).2
     then some (D.position a ha g (s l).1, (s l).2) else none) =
      some (host, cellIndex _ w.2, slot i) ↔ (u, g, l) = (dest, block, s.symm (suf, slot i))
  constructor
  · intro h
    split_ifs at h with hh
    · obtain ⟨hu, hg, hslot⟩ := (by simpa only [Option.map_some, Option.some.injEq, Prod.mk.injEq] using h)
      obtain ⟨hg', hs'⟩ := (position_iff g _ _).mp hg
      have hi : (r u).2 = intervalCode n iv := by rw [← hh.2, hu, hg', hs']; exact ht
      exact Prod.ext (r.injective ((Prod.ext hu hi).trans he.symm))
        (Prod.ext hg' (s.eq_symm_apply.mpr (Prod.ext hs' hslot)))
    · cases h
  · intro eq
    simp only [Prod.mk.injEq] at eq
    rw [eq.1, eq.2.1, eq.2.2, he, Equiv.apply_symm_apply]
    simp only [ht, hv, and_self, ite_true, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
    exact (position_iff _ _ _).mpr ⟨rfl, rfl⟩

variable (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (hd : 0 < Δ)
    (rm : (t.state hb).Room e) (ready : t.Ready hb hc M rm cap) (valid : K.Valid (t.layout hc))
    {x y : Wire} {Z : Border F t.T x y t.x t.y} {labels : A.label.obj}
    (q : A.Encloses (t.r, labels) t.G Z)

theorem grouped_moves (h : q.core = t.p) :
    (A.grouped t M e cap K).Moves q (t.encodes hb hc M rm cap K hd ready valid) (A.newSlot t q.slot) where
  positive := A.slot_pos t q.slot q.positive
  iff := by
    rintro ⟨u, g, l⟩ i
    rw [q.frozen, h]
    exact A.back_iff t M e cap K hc q.slot i u g l

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Issuing the frozen predecessor and the core predecessor together -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Packing Coloring History Window State.Board
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D)
    {P : Gadget F} {a : ℕ} {ha : a ≤ D.scheme.h} {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ}
    {hu : 0 < P.b * z} {hz : 0 < z} {e : ℕ}
    (M : Book D.scheme P z hz) (cap : ℕ) (K : Template.Meter)
    (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (hc : Δ ≤ C)

local notation "n" => (D.scheme.h - a)
local notation "Y" => D.after a Δ C M e cap K
local notation "I" => D.Branch P a ha b k cost Δ C z σ hu

abbrev Supplement (a e : ℕ) := (D.Pointers e).pair (.vec (D.scheme.h - a + A.k) A.pointer)

def supplement (t : I) (rm : (t.state hb).Room e) :
    (Tile.output D.scheme.m a n (A.Supplement a e)).obj :=
  fun i j => ((t.move hb hc M rm cap).commands i j, (A.grouped t M e cap K).flags i j)

private theorem tag_eq (s t : I) (v : Site (s.G.V × Cell a) n) (w : Site (t.G.V × Cell a) n)
    (he : ((s.board hb).recenter v).look = ((t.board hb).recenter w).look) :
    D.tags a ha k cost Δ C s.r (s.p.post.host v.1.1) (cellIndex a v.1.2) =
      D.tags a ha k cost Δ C t.r (t.p.post.host w.1.1) (cellIndex a w.1.2) := by
  have hh := source_eq he (related_root.widen (by decide : 0 ≤ 2))
  exact congrArg (fun z : (D.WithCount a b).obj => fun i => (z.1.2.2.2.1 i).1) hh

theorem flags_eq (s t : I) (v : Site (s.G.V × Cell a) n) (w : Site (t.G.V × Cell a) n)
    (he : ((s.board hb).recenter v).look = ((t.board hb).recenter w).look) :
    (A.grouped s M e cap K).flags (Child.host s.p.post.host n (v.1.1, v.2)) (cellIndex a v.1.2) =
      (A.grouped t M e cap K).flags (Child.host t.p.post.host n (w.1.1, w.2)) (cellIndex a w.1.2) := by
  have hv := (D.child_live a s.p _).mpr ⟨(v.1.1, v.2), rfl⟩
  have hw := (D.child_live a t.p _).mpr ⟨(w.1.1, w.2), rfl⟩
  have hblock : v.1.2 = w.1.2 := (agrees he).2
  have hiv : intervalCode n v.2 = intervalCode n w.2 := (agrees he).1.key
  funext l
  simp only [Relocation.flags, grouped, Template.parent, Child.host_parts, hv, hw]
  rw [tag_eq hb s t v w he, hblock, hiv]

theorem flags_vacant (t : I) (i : B (D.size a)) (j : B a) (hi : D.childLive a t.r i = false) :
    (A.grouped t M e cap K).flags i j = fun _ => A.tag none := by
  funext l
  simp [Relocation.flags, grouped, lookupSeat, hi]

variable {J : Type*} (ts : J → D.Branch P a ha b k cost Δ C z σ hu)
    (rm : ∀ i, ((ts i).state hb).Room e)
local notation "W" => A.Supplement a e

theorem issue (ready : ∀ i, (ts i).Ready hb hc M (rm i) cap) :
    ∃ table : Table F, wd table.1 + wd table.2.1 = D.issueWidth a b Δ C M e cap K W ∧
      ∀ {u v N l : ℕ} {L : Set (Table F)},
      3 ≤ u → table ∈ L → D.issueWidth a b Δ C M e cap K W ≤ u →
      Access F u L (D.scheme.m + D.scheme.d) v N → 2 ^ a * (Walks 8 D.scheme.d (D.WithCount a b)).width ≤ v →
      D.size a ≤ l → 2 ^ (Tile.radius D.scheme.d + ((D.scheme.h - a) + 1)) ≤ l → 2 ^ (D.degree a Δ C) ≤ l →
      Computes F u L (D.Headed a b Δ C) (D.Issued a Δ C M e cap K W)
        (fun i => (ts i).head hb)
        (fun i => ((ts i).output hb hc M (rm i) cap K, A.supplement M cap K hb hc (ts i) (rm i)))
        (fun _ => 1) (D.issueCost a b Δ C M e cap K W v N l) :=
  D.issue_net hb M cap K W hc ts rm ready (fun i => A.supplement M cap K hb hc (ts i) (rm i))
    ((fun _ _ => BatchDescent.Trail.point D.scheme none), fun _ => A.tag none)
    (fun i j v w he => Prod.ext (Template.Branch.commands_eq (ready i) (ready j) he)
      (A.flags_eq M cap K hb _ _ v w he))
    (fun i x y hi => Prod.ext ((ts i).commands_vacant hb hc M (rm i) cap x y hi)
      (A.flags_vacant M cap K (ts i) x y hi))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Preparing a grouped query from the issued labels and predecessors -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Packing Coloring History Window
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D)
    {P : Gadget F} {a : ℕ} {ha : a ≤ D.scheme.h} {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ}
    {hu : 0 < P.b * z} {hz : 0 < z} {e : ℕ}
    (M : Book D.scheme P z hz) (cap : ℕ) (K : Template.Meter)
    (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (hc : Δ ≤ C)

local notation "Y" => D.after a Δ C M e cap K
local notation "I" => D.Branch P a ha b k cost Δ C z σ hu
local notation "W" => A.Supplement a e
local notation "Z" => A.Requests Y (D.scheme.h - a + A.k) (D.scheme.d + 1)

def query (t : I) (rm : (t.state hb).Room e) (labels : A.label.obj) :
    Query A Y (D.scheme.h - a + A.k) (D.scheme.d + 1) where
  R := A.grouped t M e cap K
  M := t.move hb hc M rm cap
  old := (t.r, labels)
  fresh := t.output hb hc M rm cap K
  active i _ := D.childLive a t.r i

def groupedCost (a b Δ C : ℕ) (M : Book D.scheme P z hz) (e cap : ℕ)
    (K : Template.Meter) (v N l : ℕ) :=
  4 * A.format.width + D.issueCost a b Δ C M e cap K (A.Supplement a e) v N l +
    4 * ((A.format.pair (D.Issued a Δ C M e cap K (A.Supplement a e))).width +
      2 * (A.Requests (D.after a Δ C M e cap K) (D.scheme.h - a + A.k) (D.scheme.d + 1)).width)

theorem grouped_net {J : Type*} (ts : J → I) (rm : ∀ i, ((ts i).state hb).Room e) (f : J → A.label.obj)
    (ready : ∀ i, (ts i).Ready hb hc M (rm i) cap) :
    ∃ table : Table F, wd table.1 + wd table.2.1 = D.issueWidth a b Δ C M e cap K W ∧
      ∀ {u v N l : ℕ} {L : Set (Table F)},
      3 ≤ u → table ∈ L → D.issueWidth a b Δ C M e cap K W ≤ u →
      Access F u L (D.scheme.m + D.scheme.d) v N → 2 ^ a * (Walks 8 D.scheme.d (D.WithCount a b)).width ≤ v →
      D.size a ≤ l → 2 ^ (Tile.radius D.scheme.d + ((D.scheme.h - a) + 1)) ≤ l → 2 ^ (D.degree a Δ C) ≤ l →
      Computes F u L (A.format.pair (D.Headed a b Δ C)) Z
        (fun i => (((ts i).r, f i), (ts i).head hb))
        (fun i => (A.query M cap K hb hc (ts i) (rm i) (f i)).requests)
        (fun _ => 1) (A.groupedCost a b Δ C M e cap K v N l) := by
  obtain ⟨t, wt, run⟩ := A.issue M cap K hb hc ts rm ready
  refine ⟨t, wt, ?_⟩
  intro u v N l L h₃ ht hw access hv size radius degree
  have send := run h₃ ht hw access hv size radius degree
  let old (i : J) : A.format.obj := ((ts i).r, f i)
  have keep := Computes.of_map (x := old) (L := L) (Map.circuit h₃ (Circuit.id F A.format))
    (fun _ => rfl)
  let X := A.format.pair (D.Issued a Δ C M e cap K W)
  let wire (x : X.obj) : (Z).obj :=
    (x.1, x.2.1, fun i j => ((Y).live x.2.1 i, (x.2.2 i j).1 0, (x.2.2 i j).2))
  have pack : Circuit F X Z wire (X.width + 2 * (Z).width) := by
    let pin : (Z).pins → X.pins
      | .inl w => .inl w
      | .inr (.inl w) => .inr (.inl w)
      | .inr (.inr (i, _, .inl w)) => .inr (.inl (.inr (i, .inl (.inl w))))
      | .inr (.inr (i, j, .inr (.inl w))) => .inr (.inr (i, j, .inl (0, w)))
      | .inr (.inr (i, j, .inr (.inr w))) => .inr (.inr (i, j, .inr w))
    exact Circuit.project pin (by rintro x (w|w|⟨i, j, w|w|w⟩) <;> rfl)
  have h := (keep.par send).comp (Computes.of_map (Map.circuit h₃ pack)
    (y := fun i => (A.query M cap K hb hc (ts i) (rm i) (f i)).requests) (fun _ => rfl))
  simp only [one_mul] at h
  exact h

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Rounds.Sweep -/

section
/-! # Joining stages with their own arity and table budgets -/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Transforms

universe v
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {X Y Z : Snapshot.{v} F x y}
  {u w m n : ℕ} {L M : Finset (Table F)}

theorem comp_union (f : Transforms F u L X Y m) (g : Transforms F w M Y Z n) :
    Transforms F (max u w) (↑(L ∪ M) : Set (Table F)) X Z (m + n) := by
  classical
  exact (f.widen (Nat.le_max_left _ _) (fun t ht => Finset.mem_union_left _ ht)).comp
    (g.widen (Nat.le_max_right _ _) (fun t ht => Finset.mem_union_right _ ht))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Transforms
end

/-! # Local concentration with arbitrary integral scales and bundles -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Filter

/-- Apply concentration after zero-padding the actual ordered bundles.
The caller supplies a positive loopless diagram and its host, with no
condition on the divisibility of the old bundle widths. -/
theorem LocalLaw.with_padding {k : Type} [Field k] {ℓ : ℕ}
    (law : LocalLaw k (ℓ + 1)) (g : ℕ) (hg : 0 < g) :
    ∃ C : ℕ, ∀ᶠ D : ℕ in atTop,
      ∃ (A : ℕ) (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra k L),
        ∀ᶠ T : ℕ in atTop, ∃ r u : ℕ, 0 < r ∧ r * D ^ 2 ≤ 2 * T ∧ 0 < u ∧ T ≤ u * D ^ (2 * C + 1) ∧
          ∀ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra L K),
            A * (1 + 2 * T) ^ A ≤ Fintype.card K →
            ∀ (x y : Wire) (h R : ℕ) (W : ℝ) (P : Input K x y h D T R g W),
              LocalExpansion P u (202 * (2 * C)) (Nat.clog 2 D) ℓ (2 * A) := by
  obtain ⟨C, hC⟩ := law.arbitrary g hg
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (400 * (g + 1))] with D hD scope
  obtain ⟨A, L, _, _, _, hT⟩ := hD
  refine ⟨A, L, inferInstance, inferInstance, inferInstance, ?_⟩
  have twice : Tendsto (fun T : ℕ => 2 * T) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N] with T ht
    omega
  filter_upwards [twice.eventually hT] with T h
  obtain ⟨r, u, hr, hr', hu, hlo, run⟩ := h
  refine ⟨r, u, hr, hr', hu, (show T ≤ 2 * T by omega).trans hlo, ?_⟩
  intro K _ _ _ field x y h R W P
  exact LocalExpansion.of_packetize P hr scope hr'
    (run K inferInstance inferInstance inferInstance field x y h (101 * W)
      (P.packetize r hr scope hr'))

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # Fitting the charged stations into the terminal evaluator -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {Q : Layer F x y} {D T V t : ℕ} {L θ : ℝ}
  (i : Q.State)

local notation "S" => Q.template.scheme
local notation "r" => Prod.fst (Q.data i)
local notation "G" => Q.graph i
local notation "pr" => Template.Presents.pres (Q.presents i)

private theorem local_size (v : (G).V) :
    Fintype.card ((S).LocalPin r ((pr).vertex v)) = (G).arity v := by
  rw [← Fintype.card_congr ((pr).pin v)]
  simp only [Diagram.Port, Fintype.card_sum, card_slots, Diagram.arity]

private theorem active (v : (G).V) :
    Terminal.Active S r ((pr).vertex v) ↔ 0 < (G).arity v := by
  rw [Terminal.Active, ← Fintype.card_pos_iff, local_size]

private theorem live :
    Fintype.card (Terminal.Live S r) = Fintype.card {v : (G).V // 0 < (G).arity v} := by
  let f : {v : (G).V // 0 < (G).arity v} → Terminal.Live S r :=
    fun v => ⟨(pr).vertex v.val, (active i v.val).mpr v.property⟩
  symm
  refine Fintype.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · exact fun _ _ he => Subtype.ext ((pr).vertex.injective (Subtype.mk.inj he))
  · rintro ⟨v, ⟨j⟩⟩
    obtain ⟨w, hw⟩ := (pr).cover ((S).port r v j)
    change (pr).vertex w = v at hw
    subst v
    exact ⟨⟨w, (active i w).mp ⟨j⟩⟩, rfl⟩

theorem Neutral.terminal (h : Q.Neutral) : Terminal.Neutral S r := by
  intro v hn t
  by_cases hv : v ∈ Set.range (pr).vertex
  · obtain ⟨w, rfl⟩ := hv
    rw [(pr).sample]
    exact h i w (Nat.eq_zero_of_not_pos (mt (active i w).mpr hn)) _
  · exact (pr).vacant v hv t

theorem Ready.live_bound (h : Q.Ready D T L θ) :
    (Fintype.card (Terminal.Live S r) : ℝ) * (θ * T) ≤ L := by
  rw [live]
  let f := (Q.board i).charge
  have nonneg (v : (G).V) : 0 ≤ f v := (by positivity : (0 : ℝ) ≤ (G).arity v) |>.trans ((Q.board i).cover v)
  let s := Finset.univ.filter (fun v : (G).V => 0 < (G).arity v)
  have he : Fintype.card {v : (G).V // 0 < (G).arity v} = s.card := Fintype.card_subtype _
  rw [he, ← nsmul_eq_mul, ← Finset.sum_const]
  calc
    _ ≤ ∑ v ∈ s, f v := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hp := (Finset.mem_filter.mp hv).2
      have hg := (Nat.cast_pos.mpr hp).trans_le ((Q.board i).cover v)
      exact ((h.2.2 i).2.2.2 v).2.resolve_left hg.ne'
    _ ≤ ∑ v, f v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => nonneg v)
    _ ≤ _ := (h.2.2 i).2.1

private theorem Ready.span_bound (h : Q.Ready D T L θ) (w : (S).Span) : (S).width r w ≤ D * T := by
  rcases w with ⟨v, j⟩
  by_cases hw : 0 < (S).width r (v, j)
  swap
  · exact (Nat.eq_zero_of_not_pos hw).le.trans (Nat.zero_le _)
  obtain ⟨a, ha⟩ := (pr).cover ⟨(v, j), ⟨0, hw⟩⟩
  change (pr).vertex a = v at ha
  subst v
  have hcard := local_size i a
  simp only [Scheme.LocalPin, Fintype.card_sigma, Fintype.card_fin] at hcard
  apply le_trans (b := (G).arity a)
  · rw [← hcard]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  · have hp := ((Q.board i).cover a).trans ((h.2.2 i).2.2.2 a).1
    have ht : ((G).arity a : ℝ) ≤ (D : ℝ) * T := hp.trans (div_le_self (by positivity) (by norm_num))
    exact_mod_cast ht

theorem Ready.terminal (h : Q.Ready D T L θ) (hθ : 0 < θ) (hT : 0 < T) (ht : D * T ≤ 2 ^ t)
    (cap : 2 ^ Q.template.scheme.m + ⌊L / (θ * T)⌋₊*2 ^ (Q.template.scheme.e + t) ≤ V)
    (i : Q.State) : Terminal.Fits S (Q.data i).1 V t ∧ Terminal.Neutral S (Q.data i).1 := by
  refine ⟨⟨fun w => (h.span_bound i w).trans ht, ?_⟩, h.2.1.terminal i⟩
  have hc := Nat.le_floor ((le_div_iff₀ (by positivity : 0 < θ * (T : ℝ))).mpr (h.live_bound i))
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans cap

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

/-!
# Accounting for a sequence of encoded rounds

Each round carries its own finite dictionary. Their union suffices for
the entire sequence, and the network cost is the sum of the round costs.
The initialization and terminal contraction are paid separately.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Assembly Finset
open scoped Classical

namespace Assembly.Transforms
universe v
variable {F : Type} [Field F] {x y : Wire}

/-- Compose a nonempty sequence, with one arity ceiling for the whole
sequence. No copy of the intermediate wires is charged at composition. -/
theorem sequence (X : ℕ → Snapshot.{v} F x y) (keys : ℕ → Finset (Table F))
    (cost : ℕ → ℕ) {cap n : ℕ} (hn : 0 < n)
    (step : ∀ i < n, Transforms F cap (keys i) (X i) (X (i + 1)) (cost i)) :
    Transforms F cap (↑((range n).biUnion keys) : Set (Table F))
      (X 0) (X n) (∑ i ∈ range n, cost i) := by
  classical
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ, range_add_one, biUnion_insert]
    have last := (step n (by omega)).widen le_rfl
      (show (↑(keys n) : Set (Table F)) ⊆ ↑(keys n ∪ (range n).biUnion keys) from
        fun t ht => mem_union_left _ ht)
    by_cases hz : n = 0
    · subst n
      simpa using last
    · have first := (ih (Nat.pos_of_ne_zero hz) (fun i hi => step i (by omega))).widen le_rfl
        (show (↑((range n).biUnion keys) : Set (Table F)) ⊆ ↑(keys n ∪ (range n).biUnion keys) from
          fun t ht => mem_union_right _ ht)
      exact first.comp last

end Assembly.Transforms

namespace Rounds
variable {F : Type} [Field F] {x y : Wire}

/-- Install the rounds between initialization and the terminal evaluator,
keeping the original exact tensor power and accounting for every label. -/
theorem Layer.install_sequence {k : Val x → Val y → F} {d cap j m : ℕ}
    (P : ℕ → Layer F (copies x d) (copies y d))
    (keys : ℕ → Finset (Table F)) (endKeys : Finset (Table F))
    (cost : ℕ → ℕ) (hj : 0 < j) (hu : 3 ≤ cap)
    (i : (P 0).State) (scalar : F)
    (exactPower : (fun a b => scalar * ((P 0).graph i).eval a b) = power k d)
    (step : ∀ l < j, Transforms F cap (keys l) (P l).snapshot (P (l + 1)).snapshot (cost l))
    (finish : Finishes F cap endKeys (P j).snapshot m) :
    ∃ I : Installation k d, I.u = cap ∧
      I.labels = (range j).biUnion keys ∪ endKeys ∧
      I.labels.card ≤ (∑ l ∈ range j, (keys l).card) + endKeys.card ∧
      I.cost ≤ 140 * ((P 0).snapshot.port.width + d * (wd x + wd y)) +
        (∑ l ∈ range j, cost l) + m + 1 := by
  classical
  let L := (range j).biUnion keys ∪ endKeys
  have run := (Transforms.sequence (fun l => (P l).snapshot) keys cost hj step).widen le_rfl
    (show (↑((range j).biUnion keys) : Set (Table F)) ⊆ ↑L from fun t ht => mem_union_left _ ht)
  have stop := finish.widen (v := cap) (T := (↑L : Set (Table F))) le_rfl
    (fun t ht => mem_union_right _ ht)
  obtain ⟨I, hL, hU, hcost⟩ := (P 0).installation (P j) i scalar exactPower hu run stop
  refine ⟨I, hU, hL, ?_, hcost⟩
  rw [hL]
  exact (card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _)

end Rounds
end OAI.LinearAlgebra.MatrixExponent
end

/-!
# Iteration of bounded round constructions

Each step may choose the next representation and its tables from the
current representation. This packages those choices into one
installation, with the cost and vocabulary bounded by the given sums.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer

open Assembly Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire}

private theorem choose_rounds {cap j : ℕ} (P : Layer F x y)
    (good : ℕ → Layer F x y → Prop) (start : good 0 P)
    (cost limit : ℕ → ℕ)
    (next : ∀ i < j, ∀ Q : Layer F x y, good i Q →
      ∃ (R : Layer F x y) (L : Finset (Table F)), good (i + 1) R ∧ L.card ≤ limit i ∧
        Transforms F cap L Q.snapshot R.snapshot (cost i)) :
    ∃ (R : ℕ → Layer F x y) (keys : ℕ → Finset (Table F)), R 0 = P ∧
      (∀ i ≤ j, good i (R i)) ∧
      ∀ i < j, (keys i).card ≤ limit i ∧
        Transforms F cap (keys i) (R i).snapshot (R (i + 1)).snapshot (cost i) := by
  induction j with
  | zero =>
    exact ⟨fun _ => P, fun _ => ∅, rfl, fun i hi => (Nat.eq_zero_of_le_zero hi) ▸ start,
      fun i hi => by omega⟩
  | succ j ih =>
    obtain ⟨R, keys, hzero, hgood, hstep⟩ := ih (fun i hi => next i (Nat.lt_succ_of_lt hi))
    obtain ⟨Q, L, hQ, hL, step⟩ := next j (Nat.lt_succ_self _) (R j) (hgood j le_rfl)
    refine ⟨Function.update R (j + 1) Q, Function.update keys j L, ?_, ?_, ?_⟩
    · simpa using hzero
    · intro i hi
      by_cases he : i = j + 1
      · subst i
        simpa using hQ
      · rw [Function.update_of_ne he]
        exact hgood i (by omega)
    · intro i hi
      by_cases he : i = j
      · subst i
        simpa [Function.update_of_ne (show j ≠ j + 1 by omega)] using And.intro hL step
      · rw [Function.update_of_ne he, Function.update_of_ne (show i ≠ j + 1 by omega),
          Function.update_of_ne (show i + 1 ≠ j + 1 by omega)]
        exact hstep i (by omega)

theorem install_rounds {a b : Wire} {k : Val a → Val b → F} {d cap j : ℕ}
    (P : Layer F (copies a d) (copies b d)) (good : ℕ → Layer F (copies a d) (copies b d) → Prop)
    (start : good 0 P) (hj : 0 < j) (hcap : 3 ≤ cap)
    (state : P.State) (z : F)
    (exactPower : (fun x y => z * (P.graph state).eval x y) = power k d)
    (cost limit : ℕ → ℕ)
    (next : ∀ i < j, ∀ Q : Layer F (copies a d) (copies b d), good i Q →
      ∃ (R : Layer F (copies a d) (copies b d)) (L : Finset (Table F)),
        good (i + 1) R ∧ L.card ≤ limit i ∧ Transforms F cap L Q.snapshot R.snapshot (cost i))
    (endCost endLimit : ℕ)
    (terminal : ∀ Q : Layer F (copies a d) (copies b d), good j Q →
      ∃ L : Finset (Table F), L.card ≤ endLimit ∧ Finishes F cap L Q.snapshot endCost) :
    ∃ I : Installation k d, I.u = cap ∧
      I.labels.card ≤ (∑ i ∈ range j, limit i) + endLimit ∧
      I.cost ≤ 140 * (P.snapshot.port.width + d * (wd a + wd b)) +
        (∑ i ∈ range j, cost i) + endCost + 1 := by
  classical
  obtain ⟨R, keys, hzero, hgood, hstep⟩ := choose_rounds P good start cost limit next
  obtain ⟨L, hL, finish⟩ := terminal (R j) (hgood j le_rfl)
  have hin : ∃ state : (R 0).State, (fun x y => z * ((R 0).graph state).eval x y) = power k d := by
    rw [hzero]
    exact ⟨state, exactPower⟩
  obtain ⟨i, hi⟩ := hin
  obtain ⟨I, hu, _, hk, hc⟩ := Layer.install_sequence R keys L cost hj hcap i z hi
    (fun l hl => (hstep l hl).2) finish
  refine ⟨I, hu, hk.trans (Nat.add_le_add ?_ hL), ?_⟩
  · exact sum_le_sum (fun l hl => (hstep l (mem_range.mp hl)).1)
  · simpa only [hzero] using hc

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

/-!
# Separating the cost of addresses, controls and payloads

The long-address cost is charged per host. Retaining enough blocks at
the end pays for this cost from the occurrence budget. Short records
may use a fixed power of the grouping size, with a polylogarithmic
factor. The exponent on the terminal payload and the exterior can be
arbitrarily small.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Filter
variable {δ : ℝ} {p : Design δ} {R : ℕ}

/-- Raw cost before absorbing fixed constants and logarithmic factors. -/
def Levels.expense (v : Levels p R) (h : ℝ) (m e q : ℕ) : ℝ :=
  ((p.overhead ^ v.j * v.allocation m : ℕ) : ℝ) *
    ((2 : ℝ) ^ (q * v.group) + h ^ R / (2 : ℝ) ^ v.remaining) +
    v.finalBudget m + (v.batch * e : ℕ)

theorem Levels.expense_le {v : Levels p R} {n T₀ m e q : ℕ} {a b ξ : ℝ}
    (ha : 0 ≤ a) (ok : v.Suits n T₀ a b ξ) :
    let h : ℝ := Nat.clog 2 n
    v.expense h m e q ≤ ((2 : ℝ) ^ (2 * p.groupRate * q) + 1) * v.work m e h a (p.groupRate * q) := by
  let h : ℝ := Nat.clog 2 n
  let A : ℝ := (2 : ℝ) ^ (2 * p.groupRate * q) + 1
  have hpos : 0 < h := zero_lt_one.trans ok.2.1
  have hh : 1 ≤ h := ok.2.1.le
  have hA : 1 ≤ A := le_add_of_nonneg_left (by positivity : 0 ≤ (2 : ℝ) ^ (2 * p.groupRate * q))
  have hheight : h ≤ (2 : ℝ) ^ v.height := ok.2.2.1
  have hgroup : (2 : ℝ) ^ v.group ≤ 2 ^ (2 * p.groupRate) * h ^ (p.groupRate * a) := by
    rcases ok with ⟨_, _, _, _, _, _, _, _, _, _, _, hg, _⟩
    exact hg
  have long : h ^ R / (2 : ℝ) ^ v.remaining ≤ 1 := by
    apply (div_le_one (by positivity)).2
    unfold Levels.remaining
    rw [mul_comm R, pow_mul]
    exact pow_le_pow_left₀ hpos.le hheight _
  have short : (2 : ℝ) ^ (q * v.group) ≤ (2 : ℝ) ^ (2 * p.groupRate * q) * h ^ ((p.groupRate * q : ℕ) * a) := calc
    _ = ((2 : ℝ) ^ v.group) ^ q := by rw [mul_comm, pow_mul]
    _ ≤ ((2 : ℝ) ^ (2 * p.groupRate) * h ^ (p.groupRate * a)) ^ q :=
      pow_le_pow_left₀ (by positivity) hgroup _
    _ = _ := by
      rw [mul_pow, ← pow_mul, ← Real.rpow_mul_natCast hpos.le]
      congr 1
      push_cast
      ring_nf
  have scale : 1 ≤ h ^ ((p.groupRate * q : ℕ) * a) := Real.one_le_rpow hh (by positivity)
  have controls : (2 : ℝ) ^ (q * v.group) + h ^ R / (2 : ℝ) ^ v.remaining ≤ A * h ^ ((p.groupRate * q : ℕ) * a) := by
    unfold A
    rw [add_mul, one_mul]
    exact add_le_add short (long.trans scale)
  let N : ℝ := ((p.overhead ^ v.j * v.allocation m : ℕ) : ℝ)
  have hctrl :
      N * ((2 : ℝ) ^ (q * v.group) + h ^ R / (2 : ℝ) ^ v.remaining) ≤
        A * (N * h ^ ((p.groupRate * q : ℕ) * a)) :=
    (mul_le_mul_of_nonneg_left controls (by unfold N; positivity)).trans_eq (by ring)
  change N * _ + v.finalBudget m + (v.batch * e : ℕ) ≤
    A * (N * h ^ ((p.groupRate * q : ℕ) * a) + v.finalBudget m + (v.batch * e : ℕ))
  have hfinal : 0 ≤ v.finalBudget m := by unfold Levels.finalBudget; positivity
  calc
    _ ≤ A * (N * h ^ ((p.groupRate * q : ℕ) * a)) + A * v.finalBudget m + A * (v.batch * e : ℕ) :=
      add_le_add (add_le_add hctrl (le_mul_of_one_le_left hfinal hA))
        (le_mul_of_one_le_left (by positivity) hA)
    _ = _ := by ring

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-!
# Absorbing the implementation overhead

The logarithmic slack pays for fixed factors and powers of the logarithm
of the height. The vocabulary budget accommodates any fixed polynomial
in the height.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Filter

theorem dictionary_dominates (C s : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (Nat.clog 2 n) ^ s ≤ Shaving.dictionary n := by
  let S := C + s + 1
  have hS := Shaving.tendsto_height.eventually_ge_atTop ((2 : ℕ) ^ S : ℝ)
  filter_upwards [hS] with n hn
  let h := Nat.clog 2 n
  let t := Nat.clog 2 h
  have hh : h ≤ 2 ^ t := Nat.le_pow_clog (by decide : 1 < 2) _
  have ht : S ≤ t := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (show (2 : ℕ) ^ S ≤ h by exact_mod_cast hn).trans hh
  have hC : C ≤ (2 : ℕ) ^ t := by
    exact (show C ≤ S by unfold S; omega).trans (ht.trans Nat.lt_two_pow_self.le)
  calc
    _ ≤ (2 : ℕ) ^ t * ((2 : ℕ) ^ t) ^ s := Nat.mul_le_mul hC (Nat.pow_le_pow_left hh _)
    _ = (2 : ℕ) ^ (t * (s + 1)) := by rw [pow_mul, pow_succ']
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      change t * (s + 1) ≤ t ^ 2
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (by unfold S at ht; omega)

variable {δ : ℝ} {p : Design δ} {R T₀ : ℕ}
theorem Levels.installed_of_expense {a b ξ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (C : ℝ) (r q B s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Levels p R) (m : ℕ),
      v.Suits n T₀ a b ξ →
      ∀ (K : Type) [Field K] (x y : Wire) (k : Val x → Val y → K),
      let h : ℝ := Nat.clog 2 n
      let σ := a * δ / 12
      ∀ I : Installation k v.batch,
        I.labels.card ≤ B * (Nat.clog 2 n) ^ s →
        (I.cost : ℝ) ≤ |C| *(Real.log h) ^ r * h ^ σ * v.expense h m (wd x + wd y) q →
        (I.u : ℝ) ≤ |C| *(Real.log h) ^ r * h ^ σ * (p.D * (v.finalWidth : ℝ)) →
        v.Installed n m (p.groupRate * q) a k := by
  let A : ℝ := (2 : ℝ) ^ (2 * p.groupRate * q) + 1
  let σ := a * δ / 12
  have hσ : 0 < σ := by unfold σ; positivity
  have ht := Shaving.tendsto_height
  filter_upwards [dictionary_dominates B s,
    ht.eventually (Shaving.polylog_le (|C| *A) r hσ),
    ht.eventually (Shaving.polylog_le |C| r hσ)] with n hd hc hu v m hv K _ x y k
  dsimp only
  intro I hb hcost harity
  let h : ℝ := Nat.clog 2 n
  let e := wd x + wd y
  have hh : 1 < h := hv.2.1
  have hpos : 0 < h := zero_lt_one.trans hh
  have hlog := (Real.log_pos hh).le
  have hwork : 0 ≤ v.work m e h a (p.groupRate * q) := by
    unfold Levels.work Levels.finalBudget
    positivity
  have hw : 0 ≤ (p.D : ℝ) * v.finalWidth := by positivity
  have he := v.expense_le (q:=q) (m:=m) (e:=e) ha.le hv
  change v.expense h m e q ≤ A * _ at he
  have hsc : h ^ σ * h ^ σ = h ^ (a * δ / 6) := by
    rw [← Real.rpow_add hpos]
    congr 1
    unfold σ
    ring
  refine ⟨I, hb.trans hd, ?_, ?_⟩
  · calc
      _ ≤ _ := hcost
      _ ≤ |C| *(Real.log h) ^ r * h ^ σ * (A * v.work m e h a (p.groupRate * q)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = ((|C| *A) * (Real.log h) ^ r) * h ^ σ * v.work m e h a (p.groupRate * q) := by ring
      _ ≤ h ^ σ * h ^ σ * v.work m e h a (p.groupRate * q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hwork
      _ = _ := by rw [hsc]
  · calc
      _ ≤ _ := harity
      _ ≤ h ^ σ * h ^ σ * (p.D * (v.finalWidth : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by positivity)) hw
      _ = _ := by rw [hsc]

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # The overhead of summing the rounds -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Filter
variable {δ : ℝ} {p : Design δ} {R n T₀ : ℕ} {a b ξ : ℝ} {v : Levels p R}

theorem Levels.Suits.rounds_pow (ok : v.Suits n T₀ a b ξ) (ha : a ≤ 1) :
    2 ^ v.j ≤ (Nat.clog 2 n) ^ 2 := by
  let h : ℝ := Nat.clog 2 n
  have hh : 1 ≤ h := ok.2.1.le
  have hD : 1 ≤ (p.D : ℝ) := by have := p.large; exact_mod_cast (show 1 ≤ p.D by omega)
  obtain ⟨_, _, _, _, _, _, _, _, hw, _, _, _, _⟩ := ok
  have hj : (2 : ℝ) ^ v.j ≤ h ^ 2 := calc
    _ ≤ (2 : ℝ) ^ (p.gain * v.j) := pow_le_pow_right₀ (by norm_num)
      (Nat.le_mul_of_pos_left _ p.gain_pos)
    _ ≤ (p.D : ℝ) * (2 : ℝ) ^ (p.gain * v.j) := le_mul_of_one_le_left (by positivity) hD
    _ ≤ h ^ (2 * a) := hw
    _ ≤ h ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh (by linarith)
    _ = _ := Real.rpow_two h
  unfold h at hj
  exact_mod_cast hj

theorem Levels.Suits.rounds_log (ok : v.Suits n T₀ a b ξ) (ha : a ≤ 1) :
    (v.j : ℝ) ≤ 2 / (Real.log 2) * Real.log (Nat.clog 2 n) := by
  have hp : (2 : ℝ) ^ v.j ≤ (Nat.clog 2 n : ℝ) ^ 2 := by exact_mod_cast ok.rounds_pow ha
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hl
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
  exact hl

/-- The total cost allows one estimate per round and two more for the
initial and terminal stages. The vocabulary counts include the terminal
evaluator. All eventual bounds are uniform in the working field. -/
theorem Levels.installed_of_round_budget (ha : 0 < a) (ha' : a ≤ 1) (hδ : 0 < δ)
    (C : ℝ) (r q B s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Levels p R) (m : ℕ),
      v.Suits n T₀ a b ξ →
      ∀ (K : Type) [Field K] (x y : Wire) (k : Val x → Val y → K),
      let h : ℝ := Nat.clog 2 n
      let σ := a * δ / 12
      ∀ I : Installation k v.batch,
        I.labels.card ≤ (v.j + 1) * (B * (Nat.clog 2 n) ^ s) →
        (I.cost : ℝ) ≤ (v.j + 2) * (|C| * (Real.log h) ^ r * h ^ σ * v.expense h m (wd x + wd y) q) →
        (I.u : ℝ) ≤ (v.j + 2) * (|C| * (Real.log h) ^ r * h ^ σ * (p.D * (v.finalWidth : ℝ))) →
        v.Installed n m (p.groupRate * q) a k := by
  let J : ℝ := 2 / (Real.log 2) + 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ : 0 ≤ J := by unfold J; positivity
  have h := (Real.tendsto_log_atTop.comp Shaving.tendsto_height).eventually_ge_atTop 1
  filter_upwards [h, Levels.installed_of_expense (p:=p) (R:=R) (T₀:=T₀)
    (b:=b) (ξ:=ξ) ha hδ (J*|C|) (r + 1) q B (s + 2)] with n hn go v m ok K _ x y k
  dsimp only
  intro I keys size arity
  let h : ℝ := Nat.clog 2 n
  let σ := a * δ / 12
  have hh : 0 < h := zero_lt_one.trans ok.2.1
  change 1 ≤ Real.log h at hn
  have hlogh : 0 ≤ Real.log h := zero_le_one.trans hn
  have hs : (v.j : ℝ) + 2 ≤ J * Real.log h := by
    have ht := ok.rounds_log ha'
    have htwo := mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 2)
    unfold J
    rw [add_mul]
    exact add_le_add ht (by simpa only [mul_one] using htwo)
  have hcard : (v.j + 1) * (B * (Nat.clog 2 n) ^ s) ≤ B * (Nat.clog 2 n) ^ (s + 2) := calc
    _ ≤ (Nat.clog 2 n) ^ 2 * (B * (Nat.clog 2 n) ^ s) := Nat.mul_le_mul_right _
      (Nat.lt_two_pow_self.trans_le (ok.rounds_pow ha'))
    _ = _ := by rw [pow_add]; ring
  refine go v m ok K x y k I (keys.trans hcard) ?_ ?_
  · have hexp : 0 ≤ v.expense h m (wd x + wd y) q := by
      unfold Levels.expense Levels.finalBudget
      positivity
    calc
      _ ≤ _ := size
      _ ≤ J * Real.log h * (|C| * (Real.log h) ^ r * h ^ σ * v.expense h m (wd x + wd y) q) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by rw [abs_of_nonneg (mul_nonneg hJ (abs_nonneg C)), pow_succ]; ring
  · calc
      _ ≤ _ := arity
      _ ≤ J * Real.log h * (|C| * (Real.log h) ^ r * h ^ σ * (p.D * (v.finalWidth : ℝ))) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by rw [abs_of_nonneg (mul_nonneg hJ (abs_nonneg C)), pow_succ]; ring

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # Charging phase operations to the shared compression budget -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

variable {δ : ℝ} {p : Design δ} {R : ℕ} (v : Levels p R)

/-- Keeping at least the prescribed number of blocks pays for long
addresses out of a budget on occurrences. -/
theorem Levels.host_budget {m addr blocks : ℕ}
    (remain : v.remaining ≤ blocks)
    (seats : 2 ^ (addr + blocks) ≤ p.overhead ^ v.j * v.allocation m) :
    (2 : ℝ) ^ addr ≤ ((p.overhead ^ v.j * v.allocation m : ℕ) : ℝ) / (2 : ℝ) ^ v.remaining := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← pow_add]
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.add_le_add_left remain addr)).trans seats

/-- A phase may use a separate layout for long addresses, for short
records at each occurrence, and for the full exposed payload. -/
theorem Levels.phase_expense {h W : ℝ} {m e q addr blocks long short ext cost : ℕ}
    (hh : 0 ≤ h) (hW : 0 ≤ W) (remain : v.remaining ≤ blocks)
    (seats : 2 ^ (addr + blocks) ≤ p.overhead ^ v.j * v.allocation m)
    (size : cost ≤ 2 ^ addr * long + 2 ^ (addr + blocks) * short + v.batch * e * ext)
    (hc₁ : (long : ℝ) ≤ W * h ^ R) (hc₂ : (short : ℝ) ≤ W * (2 : ℝ) ^ (q * v.group))
    (hc₃ : (ext : ℝ) ≤ W) :
    (cost : ℝ) ≤ W * v.expense h m e q := by
  let N : ℝ := ((p.overhead ^ v.j * v.allocation m : ℕ) : ℝ)
  have ht : 0 ≤ h ^ R := by positivity
  have a : (2 : ℝ) ^ addr * (long : ℝ) ≤ W * (N * (h ^ R / (2 : ℝ) ^ v.remaining)) := calc
    _ ≤ (N / (2 : ℝ) ^ v.remaining) * (W * h ^ R) :=
      mul_le_mul (v.host_budget remain seats) hc₁ (by positivity) (by positivity)
    _ = _ := by ring
  have b : (2 : ℝ) ^ (addr + blocks) * (short : ℝ) ≤ W * (N * (2 : ℝ) ^ (q * v.group)) := calc
    _ ≤ N * (W * (2 : ℝ) ^ (q * v.group)) :=
      mul_le_mul (by dsimp only [N]; exact_mod_cast seats) hc₂ (by positivity) (by positivity)
    _ = _ := by ring
  have c : ((v.batch * e : ℕ) : ℝ) * (ext : ℝ) ≤ W * ((v.batch * e : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left hc₃ (by positivity)).trans_eq (mul_comm _ _)
  have hfin : 0 ≤ v.finalBudget m := by unfold Levels.finalBudget; positivity
  calc
    _ ≤ (2 : ℝ) ^ addr * (long : ℝ) + (2 : ℝ) ^ (addr + blocks) * (short : ℝ) + ((v.batch * e : ℕ) : ℝ) * (ext : ℝ) := by
      exact_mod_cast size
    _ ≤ W * (N * (h ^ R / (2 : ℝ) ^ v.remaining)) + W * (N * (2 : ℝ) ^ (q * v.group)) +
        W * ((v.batch * e : ℕ) : ℝ) := add_le_add (add_le_add a b) c
    _ ≤ W * v.expense h m e q := by
      change _ ≤ W * (N * ((2 : ℝ) ^ (q * v.group) + h ^ R / (2 : ℝ) ^ v.remaining) +
        v.finalBudget m + ((v.batch * e : ℕ) : ℝ))
      nlinarith only [mul_nonneg hW hfin]

/-- The terminal evaluator uses the final charge of the live graph and
the exposed bits. Control and wiring costs can also use the phase budget. -/
theorem Levels.terminal_expense {h W : ℝ} {m e q cost : ℕ}
    (hh : 0 ≤ h) (hW : 0 ≤ W)
    (size : (cost : ℝ) ≤ W * (v.finalBudget m + (v.batch * e : ℕ))) :
    (cost : ℝ) ≤ W * v.expense h m e q := by
  apply size.trans
  apply mul_le_mul_of_nonneg_left _ hW
  unfold Levels.expense
  have hp : 0 ≤ ((p.overhead ^ v.j * v.allocation m : ℕ) : ℝ) *
      ((2 : ℝ) ^ (q * v.group) + h ^ R / (2 : ℝ) ^ v.remaining) := by positivity
  linarith only [hp]

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # Installing a sequence with a uniform per-stage cost -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer

open Assembly Finset

variable {F : Type} [Field F] {x y : Wire}

theorem install_with_bounds {k : Val x → Val y → F} {d cap j labelLimit : ℕ}
    (P : Layer F (copies x d) (copies y d))
    (good : ℕ → Layer F (copies x d) (copies y d) → Prop)
    (start : good 0 P) (hj : 0 < j) (hcap : 3 ≤ cap)
    (state : P.State) (z : F)
    (exactPower : (fun a b => z * (P.graph state).eval a b) = power k d)
    (budget : ℝ) (hb : 0 ≤ budget)
    (startCost : ((140 * (P.snapshot.port.width + d * (wd x + wd y)) + 1 : ℕ) : ℝ) ≤ budget)
    (next : ∀ i < j, ∀ Q : Layer F (copies x d) (copies y d), good i Q →
      ∃ (R : Layer F (copies x d) (copies y d)) (L : Finset (Table F)) (u m : ℕ),
        good (i + 1) R ∧ L.card ≤ labelLimit ∧ u ≤ cap ∧ (m : ℝ) ≤ budget ∧
        Transforms F u L Q.snapshot R.snapshot m)
    (terminal : ∀ Q : Layer F (copies x d) (copies y d), good j Q →
      ∃ (L : Finset (Table F)) (u m : ℕ),
        L.card ≤ labelLimit ∧ u ≤ cap ∧ (m : ℝ) ≤ budget ∧ Finishes F u L Q.snapshot m) :
    ∃ I : Installation k d, I.u = cap ∧ I.labels.card ≤ (j + 1) * labelLimit ∧
      (I.cost : ℝ) ≤ (j + 2) * budget := by
  let w := ⌊budget⌋₊
  have next' i (hi : i < j) Q (hQ : good i Q) :
      ∃ (R : Layer F (copies x d) (copies y d)) (L : Finset (Table F)),
        good (i + 1) R ∧ L.card ≤ labelLimit ∧ Transforms F cap L Q.snapshot R.snapshot w := by
    obtain ⟨R, L, u, m, hr, hl, hu, hm, ht⟩ := next i hi Q hQ
    exact ⟨R, L, hr, hl, (ht.mono (Nat.le_floor hm)).widen hu Set.Subset.rfl⟩
  have terminal' Q (hQ : good j Q) :
      ∃ L : Finset (Table F), L.card ≤ labelLimit ∧ Finishes F cap L Q.snapshot w := by
    obtain ⟨L, u, m, hl, hu, hm, ht⟩ := terminal Q hQ
    obtain ⟨f, hf, he⟩ := ht.widen hu Set.Subset.rfl
    exact ⟨L, hl, f, hf.mono (Nat.le_floor hm), he⟩
  obtain ⟨I, hi, hl, hcost⟩ := install_rounds P good start hj hcap state z exactPower
    (fun _ => w) (fun _ => labelLimit) next' w labelLimit terminal'
  simp only [sum_const, card_range, nsmul_eq_mul] at hl hcost
  change I.labels.card ≤ j * labelLimit + labelLimit at hl
  change I.cost ≤ _ + j * w + w + 1 at hcost
  refine ⟨I, hi, hl.trans_eq (by rw [add_mul, one_mul]), ?_⟩
  have hf : (w : ℝ) ≤ budget := Nat.floor_le hb
  have hprod := mul_le_mul_of_nonneg_left hf (show (0 : ℝ) ≤ j by positivity)
  have hc : (I.cost : ℝ) ≤ (140 : ℝ) * (P.snapshot.port.width + d * (wd x + wd y)) +
      (j : ℝ) * w + w + 1 := by exact_mod_cast hcost
  push_cast at startCost
  nlinarith only [hc, startCost, hf, hprod]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

/-! # Removing scalar-only entries from presented boards -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Assembly

variable {F : Type} [Field F] {x y : Wire}

abbrev Rounds.Board.sweep {h : ℕ} (B : Rounds.Board F x y h) : Rounds.Board F x y h :=
  { B with diagram := B.diagram.sweep }

namespace Assembly.Template.Presents
variable {D : Template F} {r : D.format.obj} {B : Rounds.Board F x y D.scheme.h} (p : D.Presents r B)

def sweep : D.sweep.Presents r B.sweep where
  pres := p.pres.sweep
  host := p.host
  vertex := p.vertex
  directed t := by
    change D.scheme.direction r.1 (p.pres.sweepSeats.ends t).1 = t.isRight
    rw [p.pres.sweep_end]
    exact p.directed t
  live := p.live
  closed := p.closed
  reciprocal := p.reciprocal
  edge := p.edge
  core := p.core
  load := p.load

/-- Presentation of a single board, with a separate initial scalar. -/
abbrev singleton {t : ℕ} (bound : ∀ v, B.diagram.arity v ≤ 2 ^ t) : Rounds.Layer F x y where
  template := D.sweep
  volume := 2 ^ D.scheme.m + wd x + wd y
  height := D.scheme.h + t
  State := PUnit.{2}
  board _ := B.sweep
  data _ := r
  presents _ := p.sweep
  fits _ := p.fits bound

end Assembly.Template.Presents
end OAI.LinearAlgebra.MatrixExponent
end

/-! # A terminal circuit for a ready layer -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Coloring Contraction
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} (Q : Layer F a b) (W : Prices F)
  (V t w : ℕ)
local notation "S" => Q.template.scheme
local notation "J" => Terminal.instruction Q.template.scheme V t (Q.template.scheme.d + 1) w Q.template.scheme.spanRows
local notation "Y" => Q.encoding.payload

def finishCost (c : ℕ) :=
  4 * (Q.template.format.width + 2 * (S).format.width) + c + 4 * (Y).width +
    Terminal.price W (S) V t Q.volume Q.height ((S).d + 1) w (S).spanRows

theorem finish {u c : ℕ} {K : Set (Table F)}
    (hu : 3 ≤ u) (hm : 1 ≤ (S).m)
    (ht : 2 ^ ((S).d + 1) * ((max (Terminal.height (S) t) Q.height + 1) * (2 ^ (S).m + 2 ^ (S).m)) < 2 ^ W.w)
    (size : Terminal.Dictionary.arity (S) t ≤ u) (label : Terminal.Dictionary.label (S) t ∈ K)
    (ok : ∀ i, Terminal.Fits (S) (Q.data i).1 V t ∧ Terminal.Neutral (S) (Q.data i).1)
    (hw : Terminal.height (S) t < w) (hk : Q.height < w)
    (generate : Map F u K (S).format J (Terminal.orders (S) V t w) c) :
    Finishes F u K Q.snapshot (Q.finishCost W V t w c) := by
  have read : Circuit F Q.template.format (S).format Prod.fst
      (Q.template.format.width + 2 * (S).format.width) := Circuit.project Sum.inl (fun _ _ => rfl)
  have start := ((Map.circuit (L := K) hu read).comp generate).par
    (Map.circuit (L := K) hu (Circuit.id F Y))
  have stop := Terminal.evaluate (S) V t Q.volume Q.height ((S).d + 1) w (S).spanRows W hu hm ht size label
  let f (z : Q.encoding.port.obj) :=
    Terminal.value (S) V t Q.volume Q.height ((S).d + 1) w (S).spanRows
      (Terminal.orders (S) V t w z.1.1) z.2
  have go : Kernel F u K Q.encoding.port (.wire .unit) (fun z _ => f z) (Q.finishCost W V t w c) :=
    start.then_kernel stop
  refine Q.encoding.finishes go fun i x => ?_
  exact Terminal.value_orders (ok i).1 (Q.fits i) (Q.presents i).pres.proper (Q.presents i).reciprocal
    (ok i).2 hw hk x

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

/-!
# Uniform termination of a layer

One choice of the three labels serves every summand of the layer.
All hidden assignments are summed inside the same network.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Coloring Contraction

theorem terminal : ∃ K : ℕ, ∀ (F : Type) [Field F] (x y : Wire) (Q : Layer F x y)
    (W : Prices F) (V t : ℕ),
    let i := Terminal.Rates.Size.mk F Q.template.scheme W V t Q.volume Q.height
    1 ≤ i.S.m → 2 ^ i.p * (i.w * (2 ^ i.S.m + 2 ^ i.S.m)) < 2 ^ W.w →
    (∀ j, Terminal.Fits i.S (Q.data j).1 V t ∧ Terminal.Neutral i.S (Q.data j).1) →
    ∀ (u : ℕ) (L : Set (Table F)), 3 ≤ u → Terminal.arity i.S t i.w ≤ u →
      (↑(Terminal.labels i.S t i.w) : Set (Table F)) ⊆ L →
      Finishes F u L Q.snapshot (4 * Q.snapshot.port.width + i.bound K) := by
  classical
  obtain ⟨K, hK⟩ := Terminal.Rates.terminal
  refine ⟨K, ?_⟩
  intro F _ x y Q W V t i hm hw ok u L hu ha hl
  have room : i.S.m ≤ W.w := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    refine (Nat.le_add_right _ (2 ^ i.S.m)).trans ?_
    exact ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))).trans hw.le
  have size : Terminal.Dictionary.arity i.S t ≤ u := by unfold Terminal.arity at ha; omega
  have label : Terminal.Dictionary.label i.S t ∈ L := hl (by simp [Terminal.labels])
  have build := Terminal.generate i hm room hu ha hl
  obtain ⟨f, hf, he⟩ := Q.finish W V t i.w hu hm hw size label ok
    (Nat.lt_succ_of_le (le_max_left ..)) (Nat.lt_succ_of_le (le_max_right ..)) build
  refine ⟨f, hf.mono ?_, he⟩
  have b : 8 * i.S.format.width + Terminal.orderCost i + i.price ≤ i.bound K := hK i
  change 4 * (Q.template.format.width + 2 * i.S.format.width) + Terminal.orderCost i+
    4 * Q.encoding.payload.width + i.price ≤ 4 * (Q.template.format.pair Q.encoding.payload).width + i.bound K
  rw [Format.width_pair Q.template.format Q.encoding.payload]
  omega

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end


