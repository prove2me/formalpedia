-- Prove2me | Definitions.hex_1f.hex_b4.Def_SQChunk060b
-- name    : SQChunk060b
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T03:00:32.239081+00:00
-- url     : https://prove2.me/theorems/1fb4e46c-4be5-5d1e-b99c-1227bd0331b6
-- title:
--   SQChunk060b
-- statement:
--   SQChunk060b is the next chunk in the square-exponent development, following the published chunk 060c1. It contains the same statements and proofs as the staged 060b development importing only the published 060c1 predecessor.

import Definitions.hex_17.hex_28.Def_SQChunk060c1

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.BatchDescent.Header -/

/-!
# Splitting posted diagrams into ordered pieces

A positive internal span is one entire unit. Exterior spans may
contain several units. Their ordering is supplied independently.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent

namespace BatchDescent
open Assembly

variable {F : Type} {S : Scheme F} {r : S.format.obj} {z : ℕ}

def unitSpan (t : units S r z) : S.Span := ((t.1, t.2.1, t.2.2.1.1), t.2.2.1.2)

abbrev outer (S : Scheme F) (r : S.format.obj) (z : ℕ) :=
  {t : units S r z // S.peer r (unitSpan t) = none}

theorem unit_ext {a b : units S r z} (h : unitSpan a = unitSpan b)
    (hk : a.2.2.2.val = b.2.2.2.val) : a = b := by
  obtain ⟨i, j, ⟨k, s⟩, t⟩ := a
  obtain ⟨i', j', ⟨k', s'⟩, t'⟩ := b
  simp only [unitSpan, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
  have he : t = t' := Fin.ext hk
  rw [he]

end BatchDescent

namespace Assembly.Scheme.Posting
open BatchDescent BatchDescent.PackRows Packing Coloring
open scoped Classical

variable {F T : Type} [Field F] {x y : Wire} {L : Fringe x y T} {h z : ℕ}
    {S : Scheme F} {r : S.format.obj} {G : HostNet F L h z} (p : S.Posting r G) (hz : 0 < z)

def unitOf (i : G.E) (b : Bool) : units S r z :=
  ⟨p.host (side G i b), p.block (G.ix i), (0, p.stub i b), ⟨0, by
    change 0 < S.width r (p.span i b) / z
    rw [p.length, Nat.div_self hz]
    decide⟩⟩

@[simp] theorem unitSpan_unitOf (i : G.E) (b : Bool) :
    unitSpan (p.unitOf hz i b) = p.span i b := rfl

include hz in
theorem span_peer (i : G.E) (b : Bool) :
    S.peer r (p.span i b) = some (p.span i (!b)) := by
  rw [peer, p.link]
  simp only [Option.map_some, span, spanAt, p.neighbor hz]

private theorem unitOf_eq {u : units S r z} (i : G.E) (b : Bool) (hs : unitSpan u = p.span i b) :
    u = p.unitOf hz i b := by
  refine unit_ext hs ?_
  have hl : u.2.2.2.val < S.width r (unitSpan u) / z := u.2.2.2.isLt
  rw [hs, p.length, Nat.div_self hz] at hl
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hl)

theorem unit_cases (u : units S r z) :
    S.peer r (unitSpan u) = none ∨ ∃ i b, u = p.unitOf hz i b := by
  cases hs : S.peer r (unitSpan u) with
  | none => exact .inl rfl
  | some t =>
    have hl : 0 < S.width r (unitSpan u) :=
      (show 0 < S.width r (unitSpan u) / z from u.2.2.2.pos).trans_le (Nat.div_le_self _ _)
    obtain ⟨⟨i, b⟩, he⟩ := p.found _ hl (by simp [hs])
    exact .inr ⟨i, b, p.unitOf_eq hz i b he.symm⟩

theorem joined (uniform : ∀ i j, Parts.Uniform (BatchDescent.pattern S r i j) z)
    {s t : units S r z} {i j : Fin z}
    (he : S.Joins r (BatchDescent.join S r z uniform (s, i)) (BatchDescent.join S r z uniform (t, j))) :
    i = j ∧ ∃ e b, s = p.unitOf hz e b ∧ t = p.unitOf hz e (!b) := by
  have hs : S.peer r (unitSpan s) = some (unitSpan t) := he.1
  rcases p.unit_cases hz s with hn | ⟨e, b, rfl⟩
  · rw [hn] at hs; cases hs
  rw [unitSpan_unitOf, p.span_peer hz] at hs
  have ht := p.unitOf_eq hz e (!b) (Option.some.inj hs).symm
  subst t
  exact ⟨Fin.ext he.2, e, b, rfl, rfl⟩

private theorem unitOf_inj : Function.Injective (Function.uncurry (p.unitOf hz)) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ hh
  have he : p.span i b = p.span j c := congrArg unitSpan hh
  have ho := congrArg (S.direction r) he
  rw [p.dir, p.dir] at ho
  subst c
  have eq : i = j := by
    apply p.distinct hz
    cases b
    · exact he
    · have h' := congrArg (S.peer r) he
      rw [p.span_peer hz, p.span_peer hz] at h'
      exact Option.some.inj h'
  rw [eq]

def unitLayout : (G.E × Bool) ⊕ outer S r z ≃ units S r z :=
  Equiv.ofBijective (Sum.elim (Function.uncurry (p.unitOf hz)) Subtype.val) (by
    have ne (i : G.E × Bool) (j : outer S r z) : p.unitOf hz i.1 i.2 ≠ j.val := by
      intro eq
      have h := j.property
      rw [← eq, unitSpan_unitOf, p.span_peer hz] at h
      cases h
    constructor
    · rintro (i|i) (j|j) he
      · exact congrArg Sum.inl (p.unitOf_inj hz he)
      · exact (ne i j he).elim
      · exact (ne j i he.symm).elim
      · exact congrArg Sum.inr (Subtype.ext he)
    · intro i
      rcases p.unit_cases hz i with he | ⟨e, b, rfl⟩
      · exact ⟨.inr ⟨i, he⟩, rfl⟩
      · exact ⟨.inl (e, b), rfl⟩)

include p in
theorem all_uniform (hm : ∀ a, S.peer r a = none → z ∣ S.width r a) (i j) :
    Parts.Uniform (BatchDescent.pattern S r i j) z := by
  intro k t
  let a : S.Span := ((i, j, k), t)
  change z ∣ S.width r a
  by_cases he : S.width r a = 0
  · rw [he]; exact dvd_zero _
  cases hp : S.peer r a with
  | none => exact hm _ hp
  | some v =>
    obtain ⟨⟨e, b⟩, h⟩ := p.found a (Nat.pos_of_ne_zero he) (by simp [hp])
    rw [← h, p.length]

private theorem localize {I J : Type} {U V : I → J → Type}
    (f : (Σ i, Σ j, U i j) ≃ Σ i, Σ j, V i j)
    (hf : ∀ x, (f x).1 = x.1 ∧ (f x).2.1 = x.2.1) (i : I) (j : J) :
    ∃ e : U i j ≃ V i j, ∀ x, f ⟨i, j, x⟩ = ⟨i, j, e x⟩ := by
  have hit (x : U i j) : ∃ y : V i j, f ⟨i, j, x⟩ = ⟨i, j, y⟩ := by
    have he := hf ⟨i, j, x⟩
    generalize f ⟨i, j, x⟩ = v at *
    obtain ⟨a, b, t⟩ := v
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨t, rfl⟩
  choose g hg using hit
  have bij : Function.Bijective g := by
    constructor
    · intro a b he
      have ht : f ⟨i, j, a⟩ = f ⟨i, j, b⟩ := by rw [hg, hg, he]
      simpa using f.injective ht
    · intro y
      obtain ⟨⟨a, b, x⟩, he⟩ := f.surjective ⟨i, j, y⟩
      have ht := hf ⟨a, b, x⟩
      rw [he] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨x, by simpa [hg] using he⟩
  exact ⟨Equiv.ofBijective g bij, hg⟩

variable {v q d : ℕ} {G' : HostNet F L h (bundleSize v q)}
  (p : S.Posting r G') (hz : 0 < bundleSize v q)
  (hm : ∀ a, S.peer r a = none → bundleSize v q ∣ S.width r a)
  {l : Inventory (2 ^ S.m) (2 ^ S.h) d}
  (ex : outer S r (bundleSize v q) ≃ Endpoints l)
  (hx : ∀ j, (ex j).1 = j.val.1 ∧ (ex j).2.1 = j.val.2.1)

include hm hx in
private theorem exists_pieces :
    ∃ b : Pieces S r (append (p.channels hz).inventory l) v q,
      (∀ i t, b.equiv (p.unitOf hz i t) = extendL _ l ((p.channels hz).point (i, t))) ∧
      ∀ j, b.equiv j.val = extendR (p.channels hz).inventory l (ex j) := by
  let A := p.channels hz
  let e := p.unitLayout hz
  let f := e.symm.trans ((A.point.sumCongr ex).trans (combined A.inventory l))
  have inner (i : G'.E × Bool) : f (p.unitOf hz i.1 i.2) = extendL A.inventory l (A.point i) := by
    change f (e (.inl i)) = _
    simp only [f, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have out (i : outer S r (bundleSize v q)) : f i.val = extendR A.inventory l (ex i) := by
    change f (e (.inr i)) = _
    simp only [f, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have hf (i) : (f i).1 = i.1 ∧ (f i).2.1 = i.2.1 := by
    rcases p.unit_cases hz i with he | ⟨j, b, rfl⟩
    · rw [out ⟨i, he⟩]
      exact hx _
    · rw [inner (j, b)]
      exact ⟨rfl, rfl⟩
  choose g hg using localize f hf
  let b : Pieces S r (append A.inventory l) v q := ⟨p.all_uniform hm, g⟩
  have he (i) : b.equiv i = f i := by obtain ⟨s, t, i⟩ := i; exact (hg s t i).symm
  exact ⟨b, fun i t => (he _).trans (inner (i, t)), fun j => (he _).trans (out j)⟩

def pieces : Pieces S r (append (p.channels hz).inventory l) v q :=
  (p.exists_pieces hz hm ex hx).choose

theorem pieces_inner (i : G'.E) (b : Bool) :
    (p.pieces hz hm ex hx).equiv (p.unitOf hz i b) = extendL _ l ((p.channels hz).point (i, b)) :=
  (p.exists_pieces hz hm ex hx).choose_spec.1 i b

theorem pieces_outer (j : outer S r (bundleSize v q)) :
    (p.pieces hz hm ex hx).equiv j.val = extendR (p.channels hz).inventory l (ex j) :=
  (p.exists_pieces hz hm ex hx).choose_spec.2 j

end Assembly.Scheme.Posting
end OAI.LinearAlgebra.MatrixExponent
end

/-!
# Checking an injective scatter

A source presents its variable destination address. At each named
destination, a flag activates the opposite packet. Pairing checks
the flags as well as the transmitted payloads.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

open Transcript Messages Install
open scoped Classical

variable {F X I J D : Type} {A j z w u : ℕ}

private theorem pairing (name : J ↪ Val (word A)) (e : I ↪ J) (r : I ⊕ J ↪ Fin (2 ^ j))
    (v : Fin (2 ^ j) → Val (row A z)) (active : J → Bool)
    (src : I → Val (word z)) (dst : J → Val (word z))
    (left : ∀ i, v (r (.inl i)) = assemble (true, false, name (e i)) (src i))
    (right : ∀ k, v (r (.inr k)) = assemble (active k, true, name k) (dst k))
    (pad : ∀ k, k ∉ Set.range r → v k = Lookup.zero _) :
    paired (List.ofFn v) ↔ (∀ k, active k = true ↔ k ∈ Set.range e) ∧ ∀ i, dst (e i) = src i := by
  constructor
  · intro h
    have mate (k) (hk : (v k).1 = true) : ∃ l, v (r l) = reverse A z (v k) := by
      have hs : reverse A z (v k) ∈ List.ofFn v :=
        h.subset (List.mem_map_of_mem (List.mem_ofFn.mpr ⟨k, rfl⟩))
      obtain ⟨l, hl⟩ := List.mem_ofFn.mp hs
      by_cases h' : l ∈ Set.range r
      · obtain ⟨i, rfl⟩ := h'
        exact ⟨i, hl⟩
      rw [pad _ h'] at hl
      have he := congrArg Prod.fst hl
      change false = (v k).1 at he
      rw [hk] at he
      contradiction
    have send (i) : active (e i) = true ∧ dst (e i) = src i := by
      obtain ⟨k, hk⟩ := mate (r (.inl i)) (by rw [left]; rfl)
      rw [left, reverse_assemble] at hk
      cases k with
      | inl l =>
        rw [left] at hk
        have h' := congrArg (header A z) hk
        simp [header_assemble, opposite] at h'
      | inr l =>
        rw [right] at hk
        have h' := congrArg (header A z) hk
        simp [header_assemble, opposite] at h'
        obtain ⟨hflag, rfl⟩ := h'
        rw [hflag] at hk
        exact ⟨hflag, assemble_injective _ hk⟩
    refine ⟨fun k => ⟨fun hk => ?_, by rintro ⟨i, rfl⟩; exact (send i).1⟩, fun i => (send i).2⟩
    obtain ⟨l, hl⟩ := mate (r (.inr k)) (by rw [right]; exact hk)
    rw [right, hk, reverse_assemble] at hl
    cases l with
    | inl i =>
      rw [left] at hl
      have h' := congrArg (header A z) hl
      simp [header_assemble, opposite] at h'
      exact ⟨i, h'⟩
    | inr i =>
      rw [right] at hl
      have h' := congrArg (header A z) hl
      simp [header_assemble, opposite] at h'
  · rintro ⟨flags, payload⟩
    let g := ((Function.Embedding.refl I).sumMap e).trans r
    let s : Equiv.Perm (I ⊕ I) := Equiv.sumComm I I
    have on (i) := (flags (e i)).mpr ⟨i, rfl⟩
    have he : reverse A z ∘ v = v ∘ s.viaEmbedding g := by
      funext k
      simp only [Function.comp_apply]
      by_cases hk : k ∈ Set.range g
      · obtain ⟨p, rfl⟩ := hk
        rw [Equiv.Perm.viaEmbedding_apply]
        cases p with
        | inl i =>
          change reverse A z (v (r (.inl i))) = v (r (.inr (e i)))
          rw [left, right, on, payload, reverse_assemble]
          rfl
        | inr i =>
          change reverse A z (v (r (.inr (e i)))) = v (r (.inl i))
          rw [left, right, on, payload, reverse_assemble]
          rfl
      rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hk]
      by_cases hp : k ∈ Set.range r
      · obtain ⟨i | l, rfl⟩ := hp
        · exact (hk ⟨.inl i, rfl⟩).elim
        · have hoff : active l = false := Bool.eq_false_iff.mpr fun h => by
            obtain ⟨i, rfl⟩ := (flags l).mp h
            exact hk ⟨.inr i, rfl⟩
          rw [right, hoff, reverse_assemble]
          rfl
      rw [pad _ hp]
      rfl
    unfold paired
    rw [List.map_ofFn, he]
    exact Equiv.Perm.ofFn_comp_perm _ _

variable [Field F] [Fintype X] [Fintype J] [Fintype D]

private def blank (used : J → X ⊕ Bool) (dst : J → D → X ⊕ Bool) (x : X → Bool) :=
  ∀ v k, Sum.elim x id (used v) ≠ true → Sum.elim x id (dst v k) = false

private theorem blank_net (used : J → X ⊕ Bool) (dst : J → D → X ⊕ Bool) :
    Weight F (fun x => if blank used dst x then 1 else 0)
      (Fintype.card X + 70 * (Fintype.card J * Fintype.card D) + 17) := by
  let bad (x : X → Bool) (p : J × D) :=
    decide (Sum.elim x id (used p.1) ≠ true ∧ Sum.elim x id (dst p.1 p.2) ≠ false)
  have h : Depends bad 2 := by
    rintro ⟨v, k⟩
    obtain ⟨S, hS, hs⟩ := tap_depends used v
    obtain ⟨T, hT, ht⟩ := tap_depends (dst v) k
    refine ⟨S ∪ T, (Finset.card_union_le S T).trans (by omega), fun x y he => ?_⟩
    have h₁ := hs x y (fun i hi => he i (Finset.mem_union_left _ hi))
    have h₂ := ht x y (fun i hi => he i (Finset.mem_union_right _ hi))
    simp only [Function.comp_apply] at h₁ h₂
    simp only [bad, h₁, h₂]
  have net := ((h.bnet F).comp (BNet.any F (J × D))).weight
    (Weight.dense F Unit (fun v => if v () then 0 else 1))
  convert net using 1
  · funext x
    have e : (∃ p, bad x p = true) ↔ ¬ blank used dst x := by
      simp [bad, blank]
    simp only [Function.comp_apply, decide_eq_true_eq, e, ite_not]
  · simp [localCost]
    omega

theorem wide_mul {G : Set (Table F)} (hu : 3 ≤ u)
    {f g : (X → Bool) → F} {m n : ℕ} (hf : WideWeight F u G f m) (hg : WideWeight F u G g n) :
    WideWeight F u G (fun x => f x * g x) (4 * Fintype.card X + m + n) := by
  intro a i
  obtain ⟨v, hv, hf⟩ := hf a i
  obtain ⟨r, hr, hg⟩ := hg a i
  obtain ⟨d, hd, dup⟩ := DWide.of_dnet (L := G) hu (DNet.dup F a)
  rw [Fintype.card_congr i, card_slots]
  refine ⟨d + (v + r), by omega, ?_⟩
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    using dup.comp ((hf.par hg).post (.unit' _))

/-- A fixed checker works for every injective address assignment. It
forces values outside the image to zero and determines the use flags. -/
theorem scatter (F : Type) [Field F] [Fintype I] (name : J ↪ Val (word A))
    (addr : I → slots (word A) → X ⊕ Bool) (src : I → D → X ⊕ Bool)
    (dst : J → D → X ⊕ Bool) (used : J → X ⊕ Bool)
    (hj : w ≤ j) (hj' : j ≤ 2 * w) (hu : 3 ≤ u) (ha : 2 * 2 ^ j * (4 * w) ≤ u)
    (hh : A + Fintype.card D + 2 ≤ 4 * w) (hi : Fintype.card I + Fintype.card J ≤ 2 ^ j) :
    ∃ f : (X → Bool) → F, WideWeight F u (SortTables F w) f (10000 * (Fintype.card X + 2 ^ j * w)) ∧
      ∀ (x : X → Bool) (e : I ↪ J),
        (∀ i, bits (word A) (name (e i)) = Sum.elim x id ∘ addr i) →
        f x = if (∀ v, Sum.elim x id (used v) = true ↔ v ∈ Set.range e) ∧
          ∀ v k, Sum.elim x id (dst v k) =
            Function.extend e (fun i => Sum.elim x id (src i k)) (fun _ => false) v
          then 1 else 0 := by
  let z := 4 * w - (A + 2)
  have hz : A + z + 2 = 4 * w := by unfold z; omega
  let r : I ⊕ J ↪ Fin (2 ^ j) := (Function.Embedding.nonempty_of_card_le (by simpa using hi)).some
  let p : D ↪ slots (word z) := (Function.Embedding.nonempty_of_card_le (by
    rw [card_slots, wd_word]; omega)).some
  let body (k : D → X ⊕ Bool) := Function.extend p k (fun _ => Sum.inr false)
  let head : I ⊕ J → slots (word (A + 2)) → X ⊕ Bool := Sum.elim
    (fun i => Sum.elim (fun _ => .inr true) (Sum.elim (fun _ => .inr false) (addr i)))
    (fun v => Sum.elim (fun _ => used v) (Sum.elim (fun _ => .inr true) (Sum.inr ∘ bits (word A) (name v))))
  let tap := Function.extend r (fun k => joinTap (head k) (body (Sum.elim src dst k)))
    (fun _ => Sum.inr ∘ bits (row A z) (Lookup.zero _))
  have net := wide_mul hu (packet F hj hj' hu (by rw [hz]; exact ha) (by omega) hz.le tap)
    (of_weight hu (blank_net (F := F) used dst))
  refine ⟨fun x => (if paired (packetRows tap x) then 1 else 0) *
    (if blank used dst x then 1 else 0), ?_, fun x e he => ?_⟩
  · intro a ix
    obtain ⟨n, hn, hnet⟩ := net a ix
    refine ⟨n, ?_, hnet⟩
    have hJD := Nat.mul_le_mul (show Fintype.card J ≤ 2 ^ j by omega)
      (show Fintype.card D ≤ 4 * w by omega)
    have hp := Nat.le_mul_of_pos_right (2 ^ j) (by omega : 0 < w)
    have hp' := Nat.two_pow_pos j
    ring_nf at hn hJD hp ⊢
    omega
  let val := Sum.elim x id
  let data (k : D → X ⊕ Bool) := (bits (word z)).symm (val ∘ body k)
  let v (k : Fin (2 ^ j)) := (bits (row A z)).symm (val ∘ tap k)
  have left (i) : v (r (.inl i)) = assemble (true, false, name (e i)) (data (src i)) := by
    unfold v tap
    rw [r.injective.extend_apply, decode_join]
    have hh : bits (word (A + 2)) (true, false, name (e i)) = val ∘ head (.inl i) := by
      funext k
      rcases k with _ | _ | k
      · rfl
      · rfl
      · exact congrFun (he i) k
    rw [← hh, Equiv.symm_apply_apply]
    rfl
  have right (k) : v (r (.inr k)) = assemble (val (used k), true, name k) (data (dst k)) := by
    unfold v tap
    rw [r.injective.extend_apply, decode_join]
    have hh : bits (word (A + 2)) (val (used k), true, name k) = val ∘ head (.inr k) := by
      funext l
      rcases l with _ | _ | l <;> rfl
    rw [← hh, Equiv.symm_apply_apply]
    rfl
  have pad (k) (hk : k ∉ Set.range r) : v k = Lookup.zero _ := by
    unfold v tap
    rw [Function.extend_apply' _ _ _ hk]
    exact (bits _).symm_apply_apply _
  have same (k l : D → X ⊕ Bool) : data k = data l ↔ ∀ i, val (k i) = val (l i) := by
    unfold data
    rw [(bits _).symm.injective.eq_iff]
    constructor
    · intro h i
      simpa [body, p.injective.extend_apply] using congrFun h (p i)
    · intro h
      funext j
      by_cases hj : j ∈ Set.range p
      · obtain ⟨i, rfl⟩ := hj
        simp [body, p.injective.extend_apply, h]
      · simp [body, Function.extend_apply' _ _ _ hj]
  have iff' : paired (packetRows tap x) ∧ blank used dst x ↔
      (∀ v, val (used v) = true ↔ v ∈ Set.range e) ∧
      ∀ v k, val (dst v k) = Function.extend e (fun i => val (src i k)) (fun _ => false) v := by
    change paired (List.ofFn v) ∧ _ ↔ _
    rw [pairing name e r v (val ∘ used) (data ∘ src) (data ∘ dst) left right pad]
    simp only [Function.comp_apply, same]
    constructor
    · rintro ⟨⟨flags, payload⟩, blank⟩
      refine ⟨flags, fun j k => ?_⟩
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj
        rw [e.injective.extend_apply, payload]
      · rw [Function.extend_apply' _ _ _ hj]
        exact blank j k (fun h => hj ((flags j).mp h))
    · rintro ⟨flags, payload⟩
      refine ⟨⟨flags, fun i k => ?_⟩, fun j k hj => ?_⟩
      · rw [payload, e.injective.extend_apply]
      · have h : j ∉ Set.range e := fun he => hj ((flags j).mpr he)
        exact (payload j k).trans (Function.extend_apply' _ _ _ h)
  simp only [ite_mul, one_mul, zero_mul, ← ite_and, iff']
  rfl

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-!
# Pairing internal port rows

A key contains the two ordered hosts and a row ordinal shared by
both ends. Exterior slots use other lanes and never participate in
this test. Padding makes comparison of entire rows exact.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent

namespace BatchDescent.PackRows.Channels

variable {E : Type} [Fintype E] {H m d d' u v K n : ℕ}
    (A : Channels E H m d) {r : Inventory H m d'}
    (L : Layout (append A.inventory r) u v K) (hs : ∀ i, size (append A.inventory r i) u ≤ v)

include hs in
private theorem number_lt (i : E) : rank A.inventory (A.point (i, false)) / (2 * u) < v := by
  let a := append A.inventory r
  let t := extendL A.inventory r (A.point (i, false))
  have hl : rank a t / (2 * u) < ports (a t.1) u t.2.2.1 := (portRow a u t).2.2.isLt
  have hp : ports (a t.1) u t.2.2.1 ≤ size (a t.1) u := by
    have he := Finset.single_le_sum (f := ports (a t.1) u) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ t.2.2.1)
    unfold size
    omega
  have hn := hl.trans_le (hp.trans (hs t.1))
  simpa only [a, t, rank_extendL] using hn

def label (_L : Layout (append A.inventory r) u v K) (hs : ∀ i, size (append A.inventory r i) u ≤ v)
    (x : E × Bool) : Bool × (Fin H × Fin H × Fin v) :=
  (x.2, A.host false x.1, A.host true x.1,
    ⟨rank A.inventory (A.point (x.1, false)) / (2 * u), A.number_lt hs _⟩)

private theorem same (x y : E × Bool) :
    A.label L hs x = A.label L hs y ↔ (A.loc L x.1 x.2).1 = (A.loc L y.1 y.2).1 := by
  rw [A.row_eq]
  simp [label, Prod.ext_iff, Fin.ext_iff]

variable (code : (Fin H × Fin H × Fin v) ↪ Val (word n))

def header (i : Address v K) :=
  Links.header (fun x : E × Bool => (A.loc L x.1 x.2).1) (A.label L hs) code i

theorem header_at (i : E) (b : Bool) :
    A.header L hs code (A.loc L i b).1 = (true, b, code (A.label L hs (i, b)).2) :=
  Links.header_at _ _ _ (A.same L hs) (i, b)

theorem header_other (j : Address v K) (hj : ∀ i b, (A.loc L i b).1 ≠ j) :
    A.header L hs code j = (false, false, Lookup.zero n) := by
  apply Links.header_other
  rintro ⟨⟨i, b⟩, he⟩
  exact hj i b he

theorem header_outer (t : Endpoints r) :
    A.header L hs code (L.portSlots (extendR A.inventory r t)).1 = (false, false, Lookup.zero n) := by
  apply header_other
  intro i b he
  exact channels_disjoint _ _ _ _ ((L.row_eq _ _).mp he).1.2

private theorem plan :
    ∃ plan : PacketPlan (Address v K) n, plan.head = A.header L hs code ∧
      ∀ i b, plan.peer (A.loc L i b).1 = (A.loc L i (!b)).1 := by
  obtain ⟨plan, hp, hr⟩ := Links.build_packet (fun x : E × Bool => (A.loc L x.1 x.2).1)
    (A.label L hs) code (A.same L hs) (fun x => ⟨(x.1, !x.2), rfl⟩)
  exact ⟨plan, hp, fun i b => hr (i, b) (i, !b) rfl⟩

end BatchDescent.PackRows.Channels
namespace Assembly.Scheme.Posting
open BatchDescent BatchDescent.PackRows Packing Coloring

variable {F T : Type} [Field F] {x y : Wire} {e : Fringe x y T} {h q v u K d n : ℕ}
    {S : Scheme F} {r : S.format.obj} {G : HostNet F e h (bundleSize v q)}
    (p : S.Posting r G) (hz : 0 < bundleSize v q)
    (hm : ∀ a, S.peer r a = none → bundleSize v q ∣ S.width r a)
    {l : Inventory (2 ^ S.m) (2 ^ S.h) d}
    (ex : outer S r (bundleSize v q) ≃ Endpoints l)
    (hx : ∀ j, (ex j).1 = j.val.1 ∧ (ex j).2.1 = j.val.2.1)
    (L : PackRows.Layout (append (p.channels hz).inventory l) u v K)
    (hs : ∀ i, size (append (p.channels hz).inventory l i) u ≤ v)
    (code : (Fin (2 ^ S.m) × Fin (2 ^ S.m) × Fin v) ↪ Val (word n))

theorem core_plan :
    let B := p.pieces hz hm ex hx
    ∃ plan : PacketPlan (Address v K) n, plan.head = (p.channels hz).header L hs code ∧
      ∀ y : Address v K × Row (Fin (2 * v)) (Fin (2 * u)) (Fin q) → Bool,
        Links.pad (B.inside L) y →
        ((∀ i, (plan.head i).1 = true → Function.curry y (plan.peer i) = Function.curry y i) ↔
          ∀ a b, S.Joins r a b → y (B.inside L a) = y (B.inside L b)) := by
  let B := p.pieces hz hm ex hx
  let A := p.channels hz
  let join := BatchDescent.join S r _ B.uniform
  let pin (i : G.E) (b : Bool) (t : Fin (bundleSize v q)) := join (p.unitOf hz i b, t)
  have loc (i b t) : B.inside L (pin i b t) =
      ((A.loc L i b).1, (A.loc L i b).2, finProdFinEquiv.symm t) := by
    unfold pin join
    rw [B.inside_join, p.pieces_inner]
    rfl
  have pair (i b t) : S.Joins r (pin i b t) (pin i (!b) t) := ⟨p.span_peer hz _ _, rfl⟩
  obtain ⟨plan, he, peer⟩ := A.plan L hs code
  refine ⟨plan, he, fun y hy => ?_⟩
  constructor
  · intro check s t hst
    obtain ⟨⟨s, i⟩, rfl⟩ := join.surjective s
    obtain ⟨⟨t, j⟩, rfl⟩ := join.surjective t
    obtain ⟨rfl, k, b, rfl, rfl⟩ := p.joined hz B.uniform hst
    have hh := check (A.loc L k b).1 (by rw [he, A.header_at])
    change y (B.inside L (pin k b i)) = y (B.inside L (pin k (!b) i))
    rw [loc, loc, ← A.col_eq L k b, ← peer]
    exact (congrFun hh _).symm
  · intro links
    have present (i : Address v K) (hi : (plan.head i).1 = true)
        (t : Row (Fin (2 * v)) (Fin (2 * u)) (Fin q)) (ht : y (i, t) = true) :
        y (plan.peer i, t) = true := by
      obtain ⟨a, ha⟩ : (i, t) ∈ Set.range (B.inside L) := by
        by_contra hh
        exact Bool.false_ne_true ((hy _ hh).symm.trans ht)
      obtain ⟨⟨a, j⟩, rfl⟩ := join.surjective a
      rcases p.unit_cases hz a with ha' | ⟨k, b, rfl⟩
      · have hf := show B.equiv a = _ from p.pieces_outer hz hm ex hx ⟨a, ha'⟩
        unfold join at ha
        rw [B.inside_join, hf] at ha
        rw [he, ← (Prod.mk.inj ha).1, A.header_outer] at hi
        cases hi
      · have hval := links _ _ (pair k b j)
        change B.inside L (pin k b j) = (i, t) at ha
        rw [loc] at ha
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha
        rw [loc, loc, ← A.col_eq L k b, ← peer] at hval
        exact hval.symm.trans ht
    intro i hi
    have hp : (plan.head (plan.peer i)).1 = true := by rw [plan.pairs]; exact hi
    funext t
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => by simpa [plan.square] using present _ hp t h, present i hi t⟩

end Assembly.Scheme.Posting
end OAI.LinearAlgebra.MatrixExponent
end

/-!
# Generating the internal packet headers

The group of rows at a port shares a pair of host names. Local
lengths suffice to determine whether a row is active and to produce
its direction and ordinal. No payload bits enter these decisions.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows.Channels

variable {E : Type} [Fintype E] {H m d e u v K n : ℕ}

def decodeLane (j : Fin (2 * d)) : Bool × Fin d :=
  Prod.map finTwoEquiv id (finProdFinEquiv.symm j)

def source (d e u v : ℕ) (l : Lengths m (2 * d + e)) (j : Fin (2 * d + e)) (k : ℕ) :
    Option (Bool × Fin v) :=
  if h : j.val < 2 * d ∧ k < v ∧ k * (2 * u) < ∑ i, l i j then
    some ((decodeLane ⟨j.val, h.1⟩).1, ⟨k, h.2.1⟩)
  else none

def names (neighbor : Fin H → Fin d → Fin H) (i : Fin H) (j : Fin (2 * d + e)) : Fin H × Fin H :=
  if h : j.val < 2 * d then
    let lane := decodeLane ⟨j.val, h⟩
    let other := neighbor i lane.2
    if lane.1 then (other, i) else (i, other)
  else (i, i)

def fill (code : (Fin H × Fin H × Fin v) ↪ Val (word n)) (names : Fin H × Fin H) :
    Option (Bool × Fin v) → Val (word (n + 2))
  | some (b, k) => (true, b, code (names.1, names.2, k))
  | none => (false, false, Lookup.zero n)

variable (A : Channels E H m (2 * d)) {x : Inventory H m e}
    (L : Layout (append A.inventory x) u v K) (hs : ∀ i, size (append A.inventory x i) u ≤ v)
    (code : (Fin H × Fin H × Fin v) ↪ Val (word n))

def Names (neighbor : Fin H → Fin d → Fin H) : Prop :=
  ∀ i b, (decodeLane (A.lane b i)).1 = b ∧
    neighbor (A.host b i) (decodeLane (A.lane b i)).2 = A.host (!b) i

omit [Fintype E] in
private theorem names_at (neighbor : Fin H → Fin d → Fin H) (hn : A.Names neighbor)
    (i : E) (b : Bool) :
    names neighbor (A.host b i) (Fin.castAdd e (A.lane b i)) = (A.host false i, A.host true i) := by
  unfold names
  rw [dif_pos (show (Fin.castAdd e (A.lane b i)).val < 2 * d from (A.lane b i).isLt)]
  change (if (decodeLane (A.lane b i)).1 then _ else _) = _
  rw [(hn i b).1]
  cases b
  · exact Prod.ext rfl (hn i false).2
  · exact Prod.ext (hn i true).2 rfl

private theorem rank_lt {d' : ℕ} (l : Inventory H m d') (t : Endpoints l) :
    rank l t < ∑ i, l t.1 i t.2.2.1 :=
  (order (port (l t.1) t.2.2.1) ⟨t.2.1, t.2.2.2⟩).isLt

private theorem live (i : Fin H) (j : Fin (2 * d + e)) (k : Fin (ports (append A.inventory x i) u j))
    (hu : 0 < u) (hj : j.val < 2 * d) (hk : k.val * (2 * u) < ∑ t, append A.inventory x i t j) :
    ∃ t b, (A.loc L t b).1 = L.portLoc ⟨i, j, k⟩ := by
  let l : Fin (2 * d) := ⟨j.val, hj⟩
  have he : Fin.castAdd e l = j := rfl
  have hv : k.val * (2 * u) < ∑ t, port (A.inventory i) l t := by
    simpa only [← he, append_left, port] using hk
  let o := order (port (A.inventory i) l)
  let p := o.symm ⟨_, hv⟩
  let q : Endpoints A.inventory := ⟨i, p.1, l, p.2⟩
  have hr : rank A.inventory q = k.val * (2 * u) := congrArg Fin.val (o.apply_symm_apply ⟨_, hv⟩)
  obtain ⟨⟨t, b⟩, hb⟩ := A.point.surjective q
  refine ⟨t, b, ?_⟩
  unfold loc
  rw [hb, L.locate]
  apply congrArg L.portLoc
  change (⟨i, j, _⟩ : PortRows (append A.inventory x) u) = _
  apply congrArg (fun q => (⟨i, j, q⟩ : PortRows (append A.inventory x) u))
  apply Fin.ext
  change rank _ (extendL A.inventory x q) / (2 * u) = k.val
  rw [rank_extendL, hr, Nat.mul_div_cancel _ (by omega)]

theorem header_eq_fill (hu : 0 < u) (neighbor : Fin H → Fin d → Fin H) (hn : A.Names neighbor)
    (i : Fin H) (j : Fin (2 * d + e)) (k : Fin (ports (append A.inventory x i) u j)) :
    A.header L hs code (L.portLoc ⟨i, j, k⟩) = fill code (names neighbor i j)
      (source d e u v (append A.inventory x i) j k.val) := by
  classical
  by_cases occurs : ∃ t b, (A.loc L t b).1 = L.portLoc ⟨i, j, k⟩
  · obtain ⟨t, b, he⟩ := occurs
    let s := extendL A.inventory x (A.point (t, b))
    have hp : portRow _ u s = ⟨i, j, k⟩ := L.portLoc.injective ((L.locate s).symm.trans he)
    have hi : A.host b t = i := congrArg Sigma.fst hp
    have hj : Fin.castAdd e (A.lane b t) = j := congrArg (·.2.1) hp
    have hk : rank _ s / (2 * u) = k.val := congrArg (·.2.2.val) hp
    have hl : (A.label L hs (t, b)).2.2.2.val = k.val := by
      simpa only [label, s, rank_extendL, A.rank_eq t b] using hk
    have hok : j.val < 2 * d ∧ k.val < v ∧ k.val * (2 * u) < ∑ a, append A.inventory x i a j := by
      refine ⟨hj ▸ (A.lane b t).isLt, hl ▸ (A.label L hs (t, b)).2.2.2.isLt, ?_⟩
      have h := (Nat.div_mul_le_self (rank _ s) (2 * u)).trans_lt (rank_lt _ s)
      rw [hk, show s.2.2.1 = j from hj, show s.1 = i from hi] at h
      exact h
    rw [← he, header_at, source, dif_pos hok, fill]
    have eq : (⟨j.val, hok.1⟩ : Fin (2 * d)) = A.lane b t :=
      Fin.ext (congrArg (fun z : Fin (2 * d + e) => z.val) hj.symm)
    have names_eq : names neighbor i j = (A.host false t, A.host true t) := by
      rw [← hi, ← hj, A.names_at neighbor hn]
    rw [names_eq, eq, (hn t b).1, show (⟨k.val, hok.2.1⟩ : Fin v) = _ from Fin.ext hl.symm]
    rfl
  · have he : ∀ t b, (A.loc L t b).1 ≠ L.portLoc ⟨i, j, k⟩ := fun t b hh => occurs ⟨t, b, hh⟩
    have no : ¬ (j.val < 2 * d ∧ k.val < v ∧ k.val * (2 * u) < ∑ t, append A.inventory x i t j) :=
      fun h => occurs (A.live L i j k hu h.1 h.2.2)
    rw [source, dif_neg no, fill, A.header_other L hs code _ he]

theorem header_absent (i : Address v K) (h : i ∉ Set.range L.portLoc) :
    A.header L hs code i = (false, false, Lookup.zero n) := by
  apply header_other
  intro e b he
  exact h ⟨_, (L.locate _).symm.trans he⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows.Channels

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting
open BatchDescent BatchDescent.PackRows Packing Coloring

variable {F T : Type} [Field F] {x y : Wire} {f : Fringe x y T} {h z : ℕ}
    {S : Scheme F} {r : S.format.obj} {G : HostNet F f h z} (p : S.Posting r G) (hz : 0 < z)

theorem names : (p.channels hz).Names (fun i => (r i).1) := by
  intro i b
  simp only [channels, lane, Channels.decodeLane, Equiv.symm_apply_apply,
    Prod.map, Equiv.apply_symm_apply, id_eq, true_and]
  exact p.neighbor hz i b

theorem header_eq_fill {d u v K n : ℕ} {l : Inventory (2 ^ S.m) (2 ^ S.h) d}
    (L : PackRows.Layout (append (p.channels hz).inventory l) u v K)
    (hs : ∀ i, size (append (p.channels hz).inventory l i) u ≤ v)
    (code : (Fin (2 ^ S.m) × Fin (2 ^ S.m) × Fin v) ↪ Val (word n)) (hu : 0 < u)
    (i : B S.m) (j : Fin (2 * 2 ^ S.d + d)) (k : Fin (ports (append (p.channels hz).inventory l i) u j)) :
    (p.channels hz).header L hs code (L.portLoc ⟨i, j, k⟩) =
      Channels.fill code (Channels.names (fun i => (r i).1) i j)
        (Channels.source (2 ^ S.d) d u v (append (p.channels hz).inventory l i) j k.val) :=
  (p.channels hz).header_eq_fill L hs code hu _ (p.names hz) i j k

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting
end

/-!
# Evaluating all terminal tables and checking the internal links

Port rows, including padding, are actual bits on the common tape.
A single tensor works for every layout described on that tape.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
open Assembly Coloring Transcript Classical

abbrev Body (u v p : ℕ) := Row (Fin (2 * v)) (Fin (2 * u)) (Fin p)
abbrev Tape (u v K p : ℕ) := Address v K × Body u v p

variable {F X : Type} {S : Scheme F} {r : S.format.obj}
    {u v K p d a : ℕ} {l : Inventory (2 ^ S.m) (2 ^ S.h) d}

theorem pad_iff (A : Pieces S r l v p) (L : PackRows.Layout l u v K)
    (y : Tape u v K p → Bool) :
    Links.pad (A.inside L) y ↔ L.Padded (fun i t => y (i.1, i.2, t)) := by
  have eq (i : Address v K × Fin (2 * u)) (t : Payload v (Fin p)) :
      (i.1, i.2, t) ∈ Set.range (A.inside L) ↔ i ∈ Set.range L.portSlots := by
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨(A.slots q).1, congrArg (fun j => (j.1, j.2.1)) hq⟩
    · rintro ⟨q, rfl⟩
      refine ⟨A.slots.symm (q, t), ?_⟩
      unfold Pieces.inside
      simp
  constructor
  · exact fun h i hi t => h (i.1, i.2, t) (mt (eq _ _).mp hi)
  · rintro h ⟨j, k, t⟩ he
    exact h (j, k) (mt (eq _ _).mpr he) t

structure Wires (S : Scheme F) (u v K p a : ℕ) (X : Type) where
  control : Fin K → Route v u → X ⊕ Bool
  format : Address v K → Tag (2 ^ S.h) S.ℓ u → X ⊕ Bool
  head : Address v K → slots (word (a + 2)) → X ⊕ Bool
  body : Tape u v K p → X ⊕ Bool

namespace Wires
variable (t : Wires S u v K p a X)

def port (i : Fin K) (s : Socket v u) (b : Payload v (Fin p)) :=
  t.body ((i, s.1), s.2, b)

def read (x : X → Bool) : Tape u v K p → Bool := Sum.elim x id ∘ t.body

def Supplied (A : Pieces S r l v p) (ha : Pieces.Room (l := l) (u := u))
    (L : PackRows.Layout l u v K) (heads : Address v K → Val (word (a + 2))) (x : X → Bool) : Prop :=
  (∀ g, Sum.elim x id ∘ t.control g = L.moves g) ∧
  (∀ i, Sum.elim x id ∘ t.format i = L.format (A.index ha) (labels S r) i) ∧
  ∀ i, bits (word (a + 2)) (heads i) = Sum.elim x id ∘ t.head i

variable [Field F]

def test (A : Pieces S r l v p) (L : PackRows.Layout l u v K)
    (π : PacketPlan (Address v K) a) (x : X → Bool) : F :=
  let y := t.read x
  if Links.pad (A.inside L) y ∧
      (∀ i, (π.head i).1 = true → Function.curry y (π.peer i) = Function.curry y i)
    then ∏ j, S.table r j (y ∘ A.inside L ∘ S.port r j) else 0

structure Fits (S : Scheme F) (u v K p a w j cap : ℕ) : Prop where
  lower : w ≤ j
  upper : j + 1 ≤ 2 * w
  gates : 3 ≤ cap
  large : 2 * 2 ^ (2 * w) * (4 * w) ≤ cap
  slots : K * (2 * v) ≤ 2 ^ j
  move : (4 * v * u) ^ 2 + 2 * (2 * u * bundleSize v p) < j
  table : 2 ^ S.h * (1 + S.ℓ + 2 * u ^ 2) + 2 * u * bundleSize v p < j
  wide : w ≤ a + 2 * u * bundleSize v p + 2
  narrow : a + 2 * u * bundleSize v p + 2 ≤ 4 * w

theorem service [Fintype X] {w j cap : ℕ} (ok : Fits S u v K p a w j cap) :
    ∃ f : (X → Bool) → F, WideWeight F cap (SortTables F w) f
        (500000 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (r : S.format.obj) (d : ℕ) (l : Inventory (2 ^ S.m) (2 ^ S.h) d)
        (A : Pieces S r l v p) (ha : Pieces.Room (l := l) (u := u))
        (L : PackRows.Layout l u v K) (π : PacketPlan (Address v K) a) x,
        t.Supplied A ha L π.head x → f x = t.test A L π x := by
  have ar : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ cap := by
    apply le_trans _ ok.large
    have := ok.upper
    gcongr <;> omega
  have ht : Fintype.card (Body u v p) = 2 * u * bundleSize v p := by simp [Body, bundleSize]
  have rows : Fintype.card (Address v K) ≤ 2 ^ j := by simpa using ok.slots
  have move : Fintype.card (Route v u) + 2 * Fintype.card (Body u v p) < j := by
    rw [width_route, ht]; exact ok.move
  have ev : Fintype.card (Tag (2 ^ S.h) S.ℓ u) + Fintype.card (Body u v p) < j := by
    rw [width_tag, ht]; exact ok.table
  have h₁ := (packTables (entry S u v p) t.control t.format t.port).reassemble
    ok.lower ok.upper ok.gates ar move ev rows
  have h₂ := packed_zero (F := F) t.control t.port ok.lower ok.upper ok.gates ar
    (show Fintype.card (Route v u) + Fintype.card (Body u v p) < j by omega) rows
  let e : slots (word (2 * u * bundleSize v p)) ≃ Body u v p :=
    Fintype.equivOfCardEq (by rw [card_slots, wd_word, ht])
  obtain ⟨g, h₃, hg⟩ := packet_plan F ok.lower (by have := ok.upper; omega) ok.gates
    (show 2 * 2 ^ j * (a + 2 * u * bundleSize v p + 2) ≤ cap by
      apply le_trans _ ok.large
      have := ok.upper
      have := ok.narrow
      gcongr <;> omega) ok.wide ok.narrow rows t.head (fun i k => t.body (i, e k))
  have H := wide_mul ok.gates h₂ (wide_mul ok.gates h₃ h₁)
  refine ⟨fun x => zeroTest F t.control t.port x *
    (g x * (packTables (entry S u v p) t.control t.format t.port).value x), ?_, ?_⟩
  · intro b i
    obtain ⟨m, hm, hm'⟩ := H b i
    refine ⟨m, ?_, hm'⟩
    have := Nat.mul_le_mul_left (2 ^ j) ok.upper
    linarith
  · rintro r d l A ha L π x ⟨hc, hf, hh⟩
    let y := t.read x
    have check (i k : Address v K) :
        (Sum.elim x id ∘ (fun b => t.body (i, e b))) =
          (Sum.elim x id ∘ (fun b => t.body (k, e b))) ↔
        Function.curry y i = Function.curry y k := by
      constructor
      · intro h
        funext b
        obtain ⟨b, rfl⟩ := e.surjective b
        exact congrFun h b
      · exact fun h => congrArg (· ∘ e) h
    have padded : L.Padded (readPort t.port x) ↔ Links.pad (A.inside L) y :=
      (pad_iff A L y).symm
    have value : (packTables (entry S u v p) t.control t.format t.port).value x =
        ∏ i, S.table r i (y ∘ A.inside L ∘ S.port r i) :=
      (packed_value L (A.index ha) _ x hc hf).trans (A.product ha L y)
    dsimp only
    rw [zeroTest_eq (F := F) L x hc, hg x π hh, value]
    simp only [check, padded, test, y, ite_mul, one_mul, zero_mul, ite_and]

end Wires
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.BatchDescent.PortRelay -/

section
/-! # Exclusive prefix sums of modular addresses -/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

open Coloring Control

private def step (a : ℕ) (x : Val (.pair (word a) (word a))) :=
  (index a).symm (index a x.1 + index a x.2)

private theorem step_net (F : Type) [Field F] (a : ℕ) :
    DNet F (.pair (word a) (word a)) (word a) (step a) (10000 * (1 + a)) := by
  have k := numeric_add F a (.pair (word a) (word a)) (word a) (.refl _) (.refl _)
  convert k using 1
  funext x
  change step a x = (bits (word a)).symm ((Format.addr a).code
    (let p := (Format.pair (.addr a) (.addr a)).code.symm (bits (.pair (word a) (word a)) x); p.1 + p.2))
  rw [decode_pair]
  apply (bits _).injective
  rw [Equiv.apply_symm_apply, ← code_addr]
  simp [step]

private def scan (a : ℕ) :
    (n : ℕ) → Val (.pair (word a) (copies (word a) n)) → Val (copies (word a) n)
  | 0, _ => ()
  | n + 1, x => (x.1, scan a n (step a (x.1, x.2.1), x.2.2))

private theorem scan_net (F : Type) [Field F] (a n : ℕ) :
    DNet F (.pair (word a) (copies (word a) n)) (copies (word a) n)
      (scan a n) (a + 20000 * n * (1 + a)) := by
  induction n with
  | zero =>
    exact (DNet.discard F _).mono (by simp [wd])
  | succ n ih =>
    have k := (DNet.fst F (word a) (word a)).pair (step_net F a)
    refine ((k.plug ih).pre (.assoc' _ _ _)).mono ?_
    simp only [wd, wd_word]
    ring_nf
    omega

private theorem layout_scan (a n : ℕ) :
    ∃ L : Layout (word a) (copies (word a) n) (Fin n), ∀ u x j,
      index a (L.read (scan a n (u, x)) j) =
        index a u + ∑ i ∈ Finset.univ.filter (· < j), index a (L.read x i) := by
  induction n with
  | zero => exact ⟨⟨Equiv.equivEmpty _⟩, fun _ _ j => j.elim0⟩
  | succ n ih =>
    obtain ⟨L, hL⟩ := ih
    let M : Layout (word a) (copies (word a) (n + 1)) (Fin (n + 1)) :=
      ⟨((finSuccEquiv n).prodCongr (.refl _)).trans
        (optionProdEquiv.trans ((Equiv.refl _).sumCongr L.positions))⟩
    have h0 (x : Val (copies (word a) (n + 1))) : M.read x 0 = x.1 := by
      unfold Layout.read
      simp [M, bits]
    have hs (x : Val (copies (word a) (n + 1))) (i : Fin n) :
        M.read x i.succ = L.read x.2 i := by
      unfold Layout.read
      simp [M, bits]
    refine ⟨M, fun u x j => ?_⟩
    induction j using Fin.cases with
    | zero => simp [scan, h0]
    | succ i =>
      rw [Finset.sum_filter, Fin.sum_univ_succ]
      simp [scan, h0, hs, hL, step, Finset.sum_filter, add_assoc]

/-- Output the incoming accumulator at every position, then add the
current record modulo the address-space size. -/
theorem prefix_sum (F : Type) [Field F] (h a : ℕ) :
    Circuit F (.vec h (.addr a)) (.vec h (.addr a))
      (fun x j => ∑ i ∈ Finset.univ.filter (· < j), x i) (100000 * 2 ^ h * (1 + a)) := by
  let n := 2 ^ h
  let z := (index a).symm 0
  obtain ⟨L, hL⟩ := layout_scan a n
  have init := ((Lookup.const_net F (word a) z).par (DNet.id F (copies (word a) n))).pre
    ((Rewire.unit' _).comp (.swap _ _))
  have net := init.comp (scan_net F a n)
  refine Circuit.of_dnet L.positions L.positions (net.mono ?_) ?_
  · simp only [wd_word, wd_copies]
    have hn : 1 ≤ n := Nat.one_le_pow _ _ (by decide)
    change _ ≤ 100000 * n * (1 + a)
    nlinarith only [Nat.mul_le_mul_right a hn]
  · intro x
    funext ⟨i, k⟩
    have he := hL z x i
    rw [show index a z = 0 from (index a).apply_symm_apply _, zero_add] at he
    let y := scan a n (z, x)
    have hb := congrFun (code_addr a (L.read y i)) k
    rw [he] at hb
    unfold Layout.read at hb
    rw [Equiv.apply_symm_apply] at hb
    exact hb.symm

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section
/-! # The exterior bits of each stack stay together in ordered units -/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

variable {F A : Type} {S : Assembly.Scheme F} {r : S.format.obj} {z : ℕ}

/-- Each unit is one aligned interval of an exterior span. -/
def Strips (e : A × Fin z ≃ S.exposed r) : Prop :=
  ∀ i, ∃ (a : S.Span) (k : ℕ), ∀ t,
    (e (i, t)).val.1 = a ∧ (e (i, t)).val.2.val = t.val + z * k

theorem Strips.uniform {e : A × Fin z ≃ S.exposed r} (h : Strips e) (hz : 0 < z)
    (a : S.Span) (ha : S.peer r a = none) : z ∣ S.width r a := by
  by_cases hzero : S.width r a = 0
  · simp [hzero]
  let j : S.exposed r := ⟨⟨a, ⟨S.width r a - 1, by omega⟩⟩, ha⟩
  obtain ⟨⟨i, t⟩, he⟩ := e.surjective j
  obtain ⟨b, k, hk⟩ := h i
  have hb : a = b := by simpa only [he] using (hk t).1
  subst b
  have hl : S.width r a - 1 = t.val + z * k :=
    (congrArg (fun q : S.exposed r => q.val.2.val) he).symm.trans (hk t).2
  let u : Fin z := ⟨z - 1, by omega⟩
  have hr := (e (i, u)).val.2.isLt
  rw [(hk u).2, (hk u).1] at hr
  change z - 1 + z * k < S.width r a at hr
  exact ⟨k + 1, by rw [Nat.mul_succ]; have := t.isLt; omega⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-! # Exclusive address sums from short length fields -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

open Coloring Control Transcript Install

private def extend (a : ℕ) : (b : ℕ) → Val (word b) → Val (word (a + b))
  | 0, _ => Lookup.bits a 0
  | b + 1, x => (x.1, extend a b x.2)

private theorem value_extend (a b : ℕ) (x : Val (word b)) :
    Lookup.value (a + b) (extend a b x) = Lookup.value b x := by
  induction b with
  | zero => exact Lookup.value_bits (by positivity)
  | succ b ih =>
    change x.1.toNat + 2 * Lookup.value (a + b) (extend a b x.2) = _
    rw [ih]
    rfl

variable (F : Type) [Field F]

private theorem extend_net (a b : ℕ) : DNet F (word b) (word (a + b)) (extend a b) (a + b) := by
  induction b with
  | zero => exact (Lookup.const_net F (word a) _).mono (by simp)
  | succ b ih => exact ((DNet.id F .bit).par ih).mono (by simp [wd]; omega)

theorem widen {r j : ℕ} (hr : r ≤ j) :
    Circuit F (.addr r) (.addr j) (Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) hr)) j := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hr
  apply Circuit.of_dnet (.refl _) (.refl _) (extend_net F a r)
  intro x
  simp only [Equiv.coe_refl, Function.comp_id]
  rw [decode_addr, ← code_addr]
  congr 1
  exact Fin.ext (value_extend a r x)

def offsets {r j : ℕ} (hr : r ≤ j) (h : ℕ) (x : B h → B r) (i : B h) : B j :=
  ∑ k ∈ Finset.univ.filter (· < i), Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) hr) (x k)

theorem offsets_net {r j : ℕ} (hr : r ≤ j) (h : ℕ) :
    Circuit F (.vec h (.addr r)) (.vec h (.addr j)) (offsets hr h) (100001 * 2 ^ h * (1 + j)) := by
  have H := (Circuit.map (h := h) _ (fun _ => widen F hr)).comp (prefix_sum F h j)
  exact H.mono (by ring_nf; omega)

private theorem val_sum {I : Type} {j : ℕ} (s : Finset I) (f : I → B j)
    (h : ∑ i ∈ s, (f i).val < 2 ^ j) : (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi] at h ⊢
    rw [Fin.val_add, ih (by omega), Nat.mod_eq_of_lt h]

theorem offsets_val {r j : ℕ} (hr : r ≤ j) (h : ℕ) (x : B h → B r) (i : B h)
    (hi : ∑ k ∈ Finset.univ.filter (· < i), (x k).val < 2 ^ j) :
    (offsets hr h x i).val = ∑ k ∈ Finset.univ.filter (· < i), (x k).val :=
  val_sum _ (fun k => Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) hr) (x k)) hi

variable {F} {X Y : Type} [Fintype Y] {u m n : ℕ} {L : Set (Table F)}

theorem precompute (hu : 3 ≤ u) {f : (X → Bool) → Y → Bool} {k : (Y → Bool) → F}
    (hf : BNet F f m) (hk : WideWeight F u L k n) : WideWeight F u L (k ∘ f) (4 * m + n) := by
  intro a ix
  let iy : Y ≃ slots (word (Fintype.card Y)) := Fintype.equivOfCardEq (by simp)
  obtain ⟨v, hv, net⟩ := DWide.of_dnet (L := L) hu (hf a _ ix iy)
  obtain ⟨t, ht, h⟩ := hk _ iy
  refine ⟨v + t, Nat.add_le_add hv ht, ?_⟩
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Function.comp_def, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using net.comp h

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-!
# Relaying long headers inside bins

A short description selects the source header for each target row;
sources may be reused. Work on narrow vertical slices of the entire
bin. Lengths need not be divisible by the slice count.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Transcript Classical

variable {F G R L D X T P : Type} [Field F] [Fintype G] [Fintype R] [Fintype L]
    [Fintype D] [Fintype X] [Fintype T] [Fintype P]

def relay (read : (D → Bool) → R → Option R) (ctrl : G → D → X ⊕ Bool)
    (src : G → R → L → X ⊕ Bool) (x : X → Bool) (g : G) (i : R) (k : L) : Bool :=
  (read (Sum.elim x id ∘ ctrl g) i).elim false (fun t => Sum.elim x id (src g t k))

theorem relay_net {w j u : ℕ} (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hu : 3 ≤ u)
    (ha : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u)
    (read : (D → Bool) → R → Option R) (ctrl : G → D → X ⊕ Bool)
    (src dst : G → R → L → X ⊕ Bool) (layout : L ↪ T × P)
    (hk : Fintype.card D + 2 * (Fintype.card R * Fintype.card P) < j)
    (hn : Fintype.card G * Fintype.card T ≤ 2 ^ j) :
    WideWeight F u (SortTables F w)
      (fun x => if ∀ g i k, Sum.elim x id (dst g i k) = relay read ctrl src x g i k then 1 else 0)
      (4 * Fintype.card X + 11000 * 2 ^ j * (1 + j)) := by
  let tape (tap : G → R → L → X ⊕ Bool) (a : G × T) (z : R × P) :=
    Function.extend layout (tap a.1 z.1) (fun _ => Sum.inr false) (a.2, z.2)
  let calls (a : G × T) := Sum.elim (ctrl a.1) (Sum.elim (tape src a) (tape dst a))
  let eqn (x : D ⊕ (R × P) ⊕ (R × P) → Bool) :=
    ∀ i k, x (.inr (.inr (i, k))) =
      (read (x ∘ Sum.inl) i).elim false (fun t => x (.inr (.inl (t, k))))
  let test x : F := if eqn x then 1 else 0
  have H := dictionary hj hj' hu ha
    (by simp only [Fintype.card_sum, Fintype.card_prod]; omega)
    (by simpa using hn) test calls
  convert H using 1
  funext x
  have arg (a : G × T) : eqn (Sum.elim x id ∘ calls a) ↔ ∀ i k,
      Sum.elim x id (tape dst a (i, k)) =
        (read (Sum.elim x id ∘ ctrl a.1) i).elim false (fun t => Sum.elim x id (tape src a (t, k))) :=
    Iff.rfl
  have valid : (∀ a, eqn (Sum.elim x id ∘ calls a)) ↔
      ∀ g i k, Sum.elim x id (dst g i k) = relay read ctrl src x g i k := by
    simp only [arg, relay]
    constructor
    · intro h g i k
      simpa only [tape, Prod.mk.eta, layout.injective.extend_apply] using
        h (g, (layout k).1) i (layout k).2
    · rintro h ⟨g, t⟩ i k
      by_cases he : (t, k) ∈ Set.range layout
      · obtain ⟨l, hl⟩ := he
        simpa only [tape, ← hl, layout.injective.extend_apply] using h g i l
      · have ht (f) (r) : tape f (g, t) (r, k) = .inr false :=
          Function.extend_apply' _ _ _ he
        simp only [ht, Sum.elim_inr, id_eq]
        cases read _ i <;> rfl
  simp only [← valid, test]
  by_cases h : ∀ a, eqn (Sum.elim x id ∘ calls a)
  · simp [h]
  · rw [if_neg h, eq_comm]
    obtain ⟨a, ha⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-!
# Recovering the ordered exterior units

An aligned equivalence on bits descends to an equivalence on units
without changing the within-unit index.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

variable {F A : Type} {S : Assembly.Scheme F} {r : S.format.obj} {z : ℕ}
    (hu : ∀ i j, Parts.Uniform (pattern S r i j) z)

def toOuter (x : outer S r z) (t : Fin z) : S.exposed r :=
  ⟨join S r z hu (x.val, t), x.property⟩

namespace Strips
variable {e : A × Fin z ≃ S.exposed r}

private theorem one (h : Strips e) (hz : 0 < z) (i : A) :
    ∃ a : outer S r z, ∀ t, e (i, t) = toOuter hu a t := by
  obtain ⟨s, k, hk⟩ := h i
  let last : Fin z := ⟨z - 1, by omega⟩
  have hl := (e (i, last)).val.2.isLt
  rw [(hk last).2, (hk last).1] at hl
  change z - 1 + z * k < S.width r s at hl
  have hd : k + 1 ≤ S.width r s / z := by
    apply (Nat.le_div_iff_mul_le hz).mpr
    rw [mul_comm, Nat.mul_add, Nat.mul_one]
    omega
  let w : units S r z := ⟨s.1.1, s.1.2.1, (s.1.2.2, s.2), ⟨k, hd⟩⟩
  have hv : S.peer r (unitSpan w) = none := by
    change S.peer r s = none
    rw [← (hk last).1]
    exact (e (i, last)).property
  refine ⟨⟨w, hv⟩, fun t => Subtype.ext ?_⟩
  refine Sigma.ext (hk t).1 ((Fin.heq_ext_iff (congrArg (S.width r) (hk t).1)).mpr ?_)
  exact (hk t).2

theorem segments (h : Strips e) (hz : 0 < z) :
    ∃ f : A ≃ outer S r z, ∀ i t, e (i, t) = toOuter hu (f i) t := by
  choose f hf using one hu h hz
  let t : Fin z := ⟨0, hz⟩
  have hi : Function.Injective f := by
    intro i j he
    have hh : e (i, t) = e (j, t) := by rw [hf, he, hf]
    exact congrArg Prod.fst (e.injective hh)
  have hs : Function.Surjective f := by
    intro b
    obtain ⟨⟨i, j⟩, he⟩ := e.surjective (toOuter hu b t)
    rw [hf] at he
    have hh := (join S r z hu).injective (congrArg Subtype.val he)
    exact ⟨i, Subtype.ext (congrArg Prod.fst hh)⟩
  exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, hf⟩

end Strips
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-!
# Placing host descriptors at their start offsets

A shared dictionary computes lengths. Exclusive prefix sums give
destinations; scattering checks the entire proposed output including
the blank positions. Arithmetic cannot wrap at a valid destination.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Coloring Control Transcript Install Classical

variable {F X D T : Type} [Field F] [Fintype X] [Fintype D] [Fintype T] {w j h u r : ℕ}

/-- A named array of binary addresses of width `j` bits. -/
abbrev Addresses (I : Type) [Fintype I] (j : ℕ) : Format :=
  ⟨I → B j, I × slots (word j),
    (Equiv.piCongrRight (fun _ => (Format.addr j).code)).trans (Equiv.curry _ _ _).symm⟩

private theorem cost_bound {M H I J w j r : ℕ} (hh : H ≤ J) (hi : I ≤ J)
    (hr : r ≤ j) (hj : j ≤ 2 * w) :
    8 * (M + H * r) + 9 * (4 * (M + H * r) + 11000 * J * (1 + j) +
      (4 * (M + (100001 * H * (1 + j) + 100000 * J * (1 + j))) + 10000 * (M + I * j + J * w))) ≤ 10 ^ 9 * (M + J * (1 + w)) := by
  have h₁ := Nat.mul_le_mul hh (hr.trans hj)
  have h₂ := Nat.mul_le_mul hh hj
  have h₃ := Nat.mul_le_mul_left J hj
  have h₄ := Nat.mul_le_mul hi hj
  ring_nf at *
  omega

/-- Compute destinations from the exclusive count offsets before
scattering a possibly different collection of records. -/
theorem scatter_with {I L : Type} [Fintype I] [Fintype L]
    (len : (D → Bool) → ℕ) (src : Fin (2 ^ h) → D → X ⊕ Bool) (data : I → L → X ⊕ Bool)
    (dst : T → L → X ⊕ Bool) (used : T → X ⊕ Bool) (name : T ↪ Fin (2 ^ j))
    (post : (B h → B j) → I → B j)
    (net : Circuit F (.vec h (.addr j)) (Addresses I j) post (100000 * 2 ^ j * (1 + j)))
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hu : 3 ≤ u) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ u)
    (hd : Fintype.card D + r < j) (hH : 2 ^ h ≤ 2 ^ j)
    (hL : j + Fintype.card L + 2 ≤ 4 * w) (hsize : Fintype.card I + Fintype.card T ≤ 2 ^ j) :
    ∃ f : (X → Bool) → F, WideWeight F u (SortTables F w) f (10 ^ 9 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (e : I ↪ T) (p : B h → B j),
        (∀ i, len (Sum.elim x id ∘ src i) < 2 ^ r) →
        (∀ i, (p i).val = ∑ v ∈ Finset.univ.filter (· < i), len (Sum.elim x id ∘ src v)) →
        (∀ i, post p i = name (e i)) →
        f x = if (∀ v, Sum.elim x id (used v) = true ↔ v ∈ Set.range e) ∧
          ∀ v k, Sum.elim x id (dst v k) =
            Function.extend e (fun i => Sum.elim x id (data i k)) (fun _ => false) v
          then 1 else 0 := by
  have hr : r ≤ j := by omega
  let A := Format.vec h (.addr r)
  let Z := Addresses I j
  let ask (y : D → Bool) := bits (word r) (Lookup.bits r (len y))
  let lengths := applyRows ask src (Equiv.refl A.pins)
  have hu' : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u := by
    refine le_trans ?_ ha
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj')) (by omega)
  have grab := transform (F := F) ask src (Equiv.refl A.pins) hj hj' hu hu'
    (by simpa using hd) (by simp; omega)
  let expand : X ⊕ Bool → (X ⊕ Z.pins) ⊕ Bool := Sum.map Sum.inl id
  let adr (i : I) (k : slots (word j)) : (X ⊕ Z.pins) ⊕ Bool := .inl (.inr (i, k))
  have hu'' : 2 * 2 ^ j * (4 * w) ≤ u := by
    refine le_trans ?_ ha
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨f, hf, he⟩ := scatter F (name.trans (index j).symm.toEmbedding) adr
    (fun i => expand ∘ data i) (fun i => expand ∘ dst i) (expand ∘ used) hj (by omega) hu hu''
    hL hsize
  let next := Z.code ∘ (post ∘ offsets hr h) ∘ A.code.symm
  let join (y : X ⊕ A.pins → Bool) := Sum.elim (y ∘ Sum.inl) (next (y ∘ Sum.inr))
  have step : BNet F join (Fintype.card X + (100001 * 2 ^ h * (1 + j) + 100000 * 2 ^ j * (1 + j))) :=
    (BNet.id F X).parallel ((offsets_net F hr h).comp net)
  have check := bind hu grab (precompute hu step hf)
  let run (x : X → Bool) := Sum.elim x (next (lengths x))
  refine ⟨f ∘ run, ?_, fun x e p hl hn hp => ?_⟩
  · intro a ix
    obtain ⟨q, hq, hnet⟩ := check a ix
    refine ⟨q, hq.trans ?_, hnet⟩
    simp only [Fintype.card_sum, A, Z, Fintype.card_prod, Fintype.card_fin, card_slots, wd_word]
    exact cost_bound hH (by omega) hr (by omega)
  · have hv (i) : (A.code.symm (lengths x) i).val = len (Sum.elim x id ∘ src i) := by
      change (index r ((bits (word r)).symm (ask (Sum.elim x id ∘ src i)))).val = _
      unfold ask
      rw [Equiv.symm_apply_apply]
      exact Lookup.value_bits (hl i)
    have hpos : offsets hr h (A.code.symm (lengths x)) = p := by
      funext i
      apply Fin.ext
      rw [offsets_val, hn]
      · simp only [hv]
      · simp only [hv, ← hn i]
        exact (p i).isLt
    have hok (i) : bits (word j) ((name.trans (index j).symm.toEmbedding) (e i)) =
        Sum.elim (run x) id ∘ adr i := by
      change bits (word j) ((index j).symm (name (e i))) =
        (Format.addr j).code (post (offsets hr h (A.code.symm (lengths x))) i)
      rw [hpos, hp]
      rfl
    have tap (i : X ⊕ Bool) : Sum.elim (run x) id (expand i) = Sum.elim x id i := by cases i <;> rfl
    simpa only [Function.comp_apply, tap] using he (run x) e hok

theorem short_scatter (len : (D → Bool) → ℕ) (src : Fin (2 ^ h) → D → X ⊕ Bool)
    (dst : T → D → X ⊕ Bool) (used : T → X ⊕ Bool) (name : T ↪ Fin (2 ^ j))
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hu : 3 ≤ u) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ u)
    (hd : Fintype.card D + r < j) (hsize : 2 ^ h + Fintype.card T ≤ 2 ^ j) :
    ∃ f : (X → Bool) → F, WideWeight F u (SortTables F w) f (10 ^ 9 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (e : Fin (2 ^ h) ↪ T),
        (∀ i, len (Sum.elim x id ∘ src i) < 2 ^ r) →
        (∀ i, (name (e i)).val = ∑ v ∈ Finset.univ.filter (· < i), len (Sum.elim x id ∘ src v)) →
        f x = if (∀ v, Sum.elim x id (used v) = true ↔ v ∈ Set.range e) ∧
          ∀ v k, Sum.elim x id (dst v k) =
            Function.extend e (fun i => Sum.elim x id (src i k)) (fun _ => false) v
          then 1 else 0 := by
  have hH : 2 ^ h ≤ 2 ^ j := by omega
  have net : Circuit F (.vec h (.addr j)) (Addresses (B h) j) id (100000 * 2 ^ j * (1 + j)) := by
    refine (Circuit.id F (.vec h (.addr j))).mono ?_
    rw [Format.width_vec, Format.width_addr]
    have := Nat.mul_le_mul_right j hH
    ring_nf at this ⊢
    omega
  obtain ⟨f, hf, he⟩ := scatter_with len src src dst used name id net hj hj' hu ha hd hH
    (by omega) (by simpa using hsize)
  exact ⟨f, hf, fun x e hl hp => he x e (name ∘ e) hl hp (fun _ => rfl)⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section
/-! # Binary addresses of consecutive port headers -/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
open Coloring Install Control

private def clearLow (a : ℕ) : (r : ℕ) → Val (word (a + r)) → Val (word (a + r))
  | 0, x => x
  | r + 1, x => (false, clearLow a r x.2)

private theorem clear_val (a r : ℕ) (x : Val (word (a + r))) :
    Lookup.value (a + r) (clearLow a r x) = Lookup.value (a + r) x / 2 ^ r * 2 ^ r := by
  induction r with
  | zero => simp [clearLow]
  | succ r ih =>
    have hx : Lookup.value (a + (r + 1)) x / 2 = Lookup.value (a + r) x.2 := by
      change (x.1.toNat + 2 * Lookup.value (a + r) x.2) / 2 = _
      cases x.1 <;> simp
      omega
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hx]
    change 0 + 2 * Lookup.value (a + r) (clearLow a r x.2) = _
    rw [ih]
    ring

variable (F : Type) [Field F]

private theorem clear_net (a r : ℕ) :
    DNet F (word (a + r)) (word (a + r)) (clearLow a r) (a + r) := by
  induction r with
  | zero => exact (DNet.id F (word a)).mono (by simp)
  | succ r ih =>
    exact ((DNet.table F .bit .bit (fun _ => false) (by decide)).par ih).mono (by omega)

private def high (r j : ℕ) (i : B j) : B j :=
  ⟨i.val / 2 ^ r * 2 ^ r, (Nat.div_mul_le_self ..).trans_lt i.isLt⟩

private theorem high_net {r j : ℕ} (hr : r ≤ j) :
    Circuit F (.addr j) (.addr j) (high r j) j := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hr
  apply Circuit.of_dnet (.refl _) (.refl _) (clear_net F a r)
  intro x
  simp only [Equiv.coe_refl, Function.comp_id]
  rw [decode_addr, ← code_addr]
  congr 1
  exact Fin.ext (clear_val a r x)

/-- Double the bin stride, preserving the offset and adding the port number. -/
def portOffset {j : ℕ} (r k : ℕ) (i : B j) : B j :=
  i + high r j i + Fin.ofNat _ k

theorem portOffset_val {j : ℕ} (r k : ℕ) (i : B j) :
    (portOffset r k i).val = (i.val / 2 ^ r * (2 * 2 ^ r) + i.val % 2 ^ r + k) % 2 ^ j := by
  unfold portOffset
  simp only [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, Nat.mod_add_mod, high]
  have := Nat.div_add_mod i.val (2 ^ r)
  congr 1
  nlinarith

private theorem port_net {r j : ℕ} (hr : r ≤ j) (k : ℕ) :
    Circuit F (.addr j) (.addr j) (portOffset r k) (30000 * (1 + j)) := by
  have fixed : Circuit F (.addr j) (.addr j) (fun _ => Fin.ofNat _ k) (2 * j) := by
    let c := (index j).symm (Fin.ofNat (2 ^ j) k)
    have h := (DNet.discard F (word j)).comp (Lookup.const_net F (word j) c)
    apply Circuit.of_dnet (.refl _) (.refl _) (h.mono (n := 2 * j) (by simp; omega))
    intro x
    rfl
  have h := ((Circuit.id F (.addr j)).pair (high_net F hr)).comp (numeric_add F j)
  exact ((h.pair fixed).comp (numeric_add F j)).mono (by simp; omega)

theorem portOffsets {r j h d : ℕ} (hr : r ≤ j) (hh : 2 ^ h ≤ 2 ^ j) (hd : 2 ^ h * d ≤ 2 ^ j) :
    Circuit F (.vec h (.addr j)) (Addresses (B h × Fin d) j)
      (fun x p => portOffset r p.2.val (x p.1)) (100000 * 2 ^ j * (1 + j)) := by
  let A := Format.vec h (.addr j)
  have one (i : Fin d) :
      Circuit F A A (fun x k => portOffset r i.val (x k)) (2 ^ h * (30000 * (1 + j))) :=
    Circuit.map _ (fun _ => port_net F hr i.val)
  let e : Fin d × A.pins ≃ (B h × Fin d) × slots (word j) :=
    (Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodComm _ _).prodCongr (.refl _))
  have net := (BNet.finite_share _ one).rename (.refl _) e
  refine net.mono ?_
  change A.width + Fintype.card (Fin d) * (5 * A.width + 2 ^ h * (30000 * (1 + j))) ≤ _
  rw [Fintype.card_fin, Format.width_vec, Format.width_addr]
  have h₁ := Nat.mul_le_mul_right j hh
  have h₂ := Nat.mul_le_mul_right j hd
  ring_nf at h₁ h₂ hd ⊢
  omega

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

/-!
# Scattering short and long headers into bins

Short headers use a bin stride of one half-bin. Long headers use the
full stride and one row per port. The packing inequalities exclude
modular wraparound in both address calculations.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows

open Coloring Transcript Classical

variable {X D L : Type} {h j w u r K m d cap : ℕ}

private def addressName {v : ℕ} (hk : K * v ≤ 2 ^ j) : Fin K × Fin v ↪ B j :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hk)

private theorem name_anchor (l : Inventory (2 ^ h) m d) (hs : ∀ i, size (l i) u ≤ 2 ^ r)
    (hk : bins l u (2 ^ r) ≤ K) (hab : K * 2 ^ r ≤ 2 ^ j) (i : B h) :
    (addressName hab (anchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk i)).val = start (counts l u) i :=
  Nat.mod_add_div _ _

private theorem length_bounds (l : Inventory (2 ^ h) m d) (hs : ∀ i, size (l i) u ≤ 2 ^ r)
    (v : B h → ℕ) (he : ∀ i, v i = counts l u i) :
    (∀ i, v i < 2 ^ (r + 1)) ∧ ∀ i, start (counts l u) i = ∑ k ∈ Finset.univ.filter (· < i), v k := by
  constructor
  · intro i
    rw [he]
    exact (hs i).trans_lt (pow_lt_pow_right₀ (by decide) (by omega))
  · intro i
    simp only [he]
    rfl

variable (F : Type) [Field F] [Fintype X] [Fintype D]

theorem anchor_scatter (len : (D → Bool) → ℕ) (src : B h → D → X ⊕ Bool)
    (dst : Anchor (2 ^ r) K → D → X ⊕ Bool) (used : Anchor (2 ^ r) K → X ⊕ Bool)
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hc : 3 ≤ cap) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ cap)
    (hd : Fintype.card D + (r + 1) < j) (hsize : 2 ^ h + K * 2 ^ r ≤ 2 ^ j) :
    ∃ f : (X → Bool) → F, WideWeight F cap (SortTables F w) f (10 ^ 9 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (l : Inventory (2 ^ h) m d) (hs : ∀ i, size (l i) u ≤ 2 ^ r)
        (hk : bins l u (2 ^ r) ≤ K),
        (∀ i, len (Sum.elim x id ∘ src i) = counts l u i) →
        let e := anchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk
        f x = if (∀ v, Sum.elim x id (used v) = true ↔ v ∈ Set.range e) ∧
          ∀ v k, Sum.elim x id (dst v k) =
            Function.extend e (fun i => Sum.elim x id (src i k)) (fun _ => false) v
          then 1 else 0 := by
  have hab : K * 2 ^ r ≤ 2 ^ j := (Nat.le_add_left _ _).trans hsize
  obtain ⟨f, hf, he⟩ := short_scatter (F := F) len src dst used (addressName hab) hj hj' hc ha hd
    (by simpa only [Anchor, Address, B, Fintype.card_prod, Fintype.card_fin] using hsize)
  refine ⟨f, hf, fun x l hs hk hl => ?_⟩
  obtain ⟨small, offset⟩ := length_bounds l hs _ hl
  let e := anchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk
  have out := he x e small (fun i => (name_anchor l hs hk hab i).trans (offset i))
  refine out.trans ?_
  split <;> rfl

theorem port_scatter [Fintype L] (len : (D → Bool) → ℕ) (src : B h → D → X ⊕ Bool)
    (srcLong : B h × Fin d → L → X ⊕ Bool)
    (dst : Address (2 ^ r) K → L → X ⊕ Bool) (used : Address (2 ^ r) K → X ⊕ Bool)
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hc : 3 ≤ cap) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ cap)
    (hd : Fintype.card D + (r + 1) < j) (hL : j + Fintype.card L + 2 ≤ 4 * w)
    (hsize : 2 ^ h * d + K * (2 * 2 ^ r) ≤ 2 ^ j) (hdpos : 0 < d) :
    ∃ f : (X → Bool) → F, WideWeight F cap (SortTables F w) f (10 ^ 9 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (l : Inventory (2 ^ h) m d) (hs : ∀ i, size (l i) u ≤ 2 ^ r)
        (hk : bins l u (2 ^ r) ≤ K),
        (∀ i, len (Sum.elim x id ∘ src i) = counts l u i) →
        let e := portAnchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk
        f x = if (∀ v, Sum.elim x id (used v) = true ↔ v ∈ Set.range e) ∧
          ∀ v k, Sum.elim x id (dst v k) =
            Function.extend e (fun i => Sum.elim x id (srcLong i k)) (fun _ => false) v
          then 1 else 0 := by
  have hrow : 2 ^ h * d ≤ 2 ^ j := (Nat.le_add_right _ _).trans hsize
  have hH : 2 ^ h ≤ 2 ^ j := (Nat.le_mul_of_pos_right _ hdpos).trans hrow
  have hab : K * (2 * 2 ^ r) ≤ 2 ^ j := (Nat.le_add_left _ _).trans hsize
  have hab' : K * 2 ^ r ≤ 2 ^ j := (Nat.mul_le_mul_left K (by omega)).trans hab
  have hp := portOffsets F (show r ≤ j by omega) hH hrow
  obtain ⟨f, hf, he⟩ := scatter_with len src srcLong dst used (addressName hab) _ hp hj hj' hc ha hd hH hL
    (by simpa only [Anchor, Address, B, Fintype.card_prod, Fintype.card_fin] using hsize)
  refine ⟨f, hf, fun x l hs hk hl => ?_⟩
  obtain ⟨small, offset⟩ := length_bounds l hs _ hl
  let pos (i : B h) := addressName hab' (anchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk i)
  let e := portAnchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk
  suffices ha : ∀ i, portOffset r i.2.val (pos i.1) = addressName hab (e i) by
    have out := he x e pos small (fun i => (name_anchor l hs hk hab' i).trans (offset i)) ha
    refine out.trans ?_
    split <;> rfl
  intro i
  apply Fin.ext
  rw [portOffset_val, show (pos i.1).val = _ from name_anchor l hs hk hab' i.1]
  have hv : (addressName hab (e i)).val =
      start (counts l u) i.1 / 2 ^ r * (2 * 2 ^ r) + start (counts l u) i.1 % 2 ^ r + i.2.val := by
    change (e i).2.val + (2 * 2 ^ r) * (e i).1.val = _
    obtain ⟨h₁, h₂⟩ := portAnchor_val l u (2 ^ r) K (Nat.two_pow_pos r) hs hk i
    rw [h₁, h₂]
    ring
  rw [← hv, Nat.mod_eq_of_lt (addressName hab (e i)).isLt]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

/-!
# Long port descriptors with private anchor tapes

Scatter one descriptor per port to its anchor and relay it within
the bin. The activity bits and contents of every anchor are forced,
so summing over this intermediate tape has multiplicity one.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
open Classical Transcript Coloring

variable {F X Y : Type} [Field F] [Fintype X] [Fintype Y] {m n cap : ℕ}

/-- Hide a witness tape that is uniquely determined on valid inputs. -/
theorem hide_unique {G : Set (Table F)} (hu : 3 ≤ cap) {f k : (X ⊕ Y → Bool) → F}
    (hf : WideWeight F cap G f m) (hk : WideWeight F cap G k n) :
    ∃ h, WideWeight F cap G h (8 * (Fintype.card X + Fintype.card Y) + 9 * (m + n)) ∧
      ∀ x y, (∀ z, f (Sum.elim x z) = if y = z then 1 else 0) → h x = k (Sum.elim x y) := by
  let jobs (b : Bool) := if b then f else k
  let costs (b : Bool) := if b then m else n
  have ready (b : Bool) : WideWeight F cap G (jobs b) (costs b) := by
    cases b
    · exact hk
    · exact hf
  have H := wide_sum jobs (fun _ => id) costs hu ready
  refine ⟨weightedSum jobs (fun _ => id), by simpa [costs] using H, ?_⟩
  intro x y h
  simp [weightedSum, jobs, h, ite_mul]

variable {Z D L T P : Type} {h r K d u j w : ℕ}
abbrev RelayRead (L : Type) (r : ℕ) := (L → Bool) → Fin (2 * 2 ^ r) → Option (Fin (2 * 2 ^ r))

def delivered (e : B h × Fin d ↪ Address (2 ^ r) K)
    (srcLong : B h × Fin d → Z → X ⊕ Bool) (read : RelayRead L r) (ctrl : Fin K → L → X ⊕ Bool)
    (x : X → Bool) (a : Address (2 ^ r) K) (k : Z) : Bool :=
  (read (Sum.elim x id ∘ ctrl a.1) a.2).elim false fun t =>
    Function.extend e (fun i => Sum.elim x id (srcLong i k)) (fun _ => false) (a.1, t)

def liftTap (t : X ⊕ Bool) : (X ⊕ Y) ⊕ Bool := Sum.map Sum.inl id t

omit [Fintype X] [Fintype Y] in
@[simp] theorem read_lift (x : X → Bool) (y : Y → Bool) (t : X ⊕ Bool) :
    Sum.elim (Sum.elim x y) id (liftTap t) = Sum.elim x id t := by cases t <;> rfl

omit [Fintype X] [Fintype Y] in
@[simp] theorem read_lift_fun (x : X → Bool) (y : Y → Bool) (f : T → X ⊕ Bool) :
    Sum.elim (Sum.elim x y) id ∘ liftTap ∘ f = Sum.elim x id ∘ f :=
  funext (fun _ => read_lift _ _ _)

private theorem bound {X Y w j : ℕ} (hj : j ≤ 2 * w) (hy : Y ≤ 2 ^ j * (4 * w + 1)) :
    8 * (X + Y) + 9 * (10 ^ 9 * (X + Y + 2 ^ j * (1 + w)) + (4 * (X + Y) + 11000 * 2 ^ j * (1 + j))) ≤
      10 ^ 12 * (X + 2 ^ j * (1 + w)) := by
  have := Nat.mul_le_mul_left (2 ^ j) hj
  ring_nf at *
  omega

theorem port_relay (F : Type) [Field F] [Fintype D] [Fintype Z] [Fintype L] [Fintype T] [Fintype P]
    (len : (D → Bool) → ℕ) (src : B h → D → X ⊕ Bool) (srcLong : B h × Fin d → Z → X ⊕ Bool)
    (read : RelayRead L r) (ctrl : Fin K → L → X ⊕ Bool)
    (dst : Address (2 ^ r) K → Z → X ⊕ Bool) (layout : Z ↪ T × P)
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hc : 3 ≤ cap) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ cap)
    (hd : Fintype.card D + (r + 1) < j) (hL : j + Fintype.card Z + 2 ≤ 4 * w)
    (hsize : 2 ^ h * d + K * (2 * 2 ^ r) ≤ 2 ^ j) (hdpos : 0 < d)
    (hz : Fintype.card L + 2 * ((2 * 2 ^ r) * Fintype.card P) < j) (ht : K * Fintype.card T ≤ 2 ^ j) :
    ∃ f : (X → Bool) → F, WideWeight F cap (SortTables F w) f (10 ^ 12 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (l : Inventory (2 ^ h) m d) (hs : ∀ i, size (l i) u ≤ 2 ^ r)
        (hk : bins l u (2 ^ r) ≤ K),
        (∀ i, len (Sum.elim x id ∘ src i) = counts l u i) →
        f x = if ∀ v, Sum.elim x id ∘ dst v =
          delivered (portAnchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk) srcLong read ctrl x v
          then 1 else 0 := by
  let Y := Address (2 ^ r) K × Option Z
  let get (v : Address (2 ^ r) K) (k : Z) : (X ⊕ Y) ⊕ Bool := .inl (.inr (v, some k))
  let used (v : Address (2 ^ r) K) : (X ⊕ Y) ⊕ Bool := .inl (.inr (v, none))
  obtain ⟨t, ht₁, ht₂⟩ := port_scatter (m := m) (u := u) F len (fun i => liftTap ∘ src i)
    (fun i => liftTap ∘ srcLong i) get used hj hj' hc ha hd hL hsize hdpos
  have ha' : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ cap := le_trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hj')) (by omega)) ha
  have hnet := relay_net (F := F) hj hj' hc ha' read (fun i => liftTap ∘ ctrl i)
    (Function.curry get) (fun i j => liftTap ∘ dst (i, j)) layout (by simpa using hz) (by simpa using ht)
  obtain ⟨f, hf, he⟩ := hide_unique hc ht₁ hnet
  refine ⟨f, ?_, fun x l hs hk hl => ?_⟩
  · have hY : Fintype.card Y ≤ 2 ^ j * (4 * w + 1) := by
      simp only [Y, Address, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
      exact Nat.mul_le_mul (by omega) (by omega)
    intro a i
    obtain ⟨v, hv, he⟩ := hf a i
    refine ⟨v, hv.trans ?_, he⟩
    rw [Fintype.card_sum]
    exact bound (by omega) hY
  let e := portAnchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk
  let data (i : Address (2 ^ r) K) (k : Z) :=
    Function.extend e (fun j => Sum.elim x id (srcLong j k)) (fun _ => false) i
  let values : Y → Bool := fun p => p.2.elim (decide (p.1 ∈ Set.range e)) (data p.1)
  have unique (y : Y → Bool) : t (Sum.elim x y) = if values = y then 1 else 0 := by
    rw [ht₂ _ l hs hk (by simpa only [read_lift_fun] using hl)]
    simp only [used, get, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, read_lift]
    congr 1
    apply propext
    constructor
    · rintro ⟨h₁, h₂⟩
      funext ⟨i, q⟩
      rcases q with _|k
      · exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (h₁ i).symm)
      · exact (h₂ i k).symm
    · rintro rfl
      exact ⟨fun _ => decide_eq_true_iff, fun _ _ => rfl⟩
  rw [he x values unique]
  simp only [relay, read_lift_fun, Function.comp_apply, read_lift, Function.curry_apply, get,
    Sum.elim_inl, Sum.elim_inr]
  congr 1
  exact propext ⟨fun h i => funext (h i.1 i.2), fun h i j => congrFun (h (i, j))⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.PackRows
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Assembly.Volumes -/

/-!
# Joining a controller to its data path

The controller may have a weighted sum of possible outputs. Contract
only its command block against the transfer operation. New metadata
and transferred payload remain available for the next stage.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Kernel

open Coloring
open scoped Classical
variable {F : Type} [Field F] {u m n : ℕ} {L : Set (Table F)}
  {X Y C A B : Format}

/-- Feed the command block across, without copying either payload. -/
theorem with_channels [Fintype C.obj] {f : X.obj → (Y.pair C).obj → F}
    {g : (C.pair A).obj → B.obj → F} (hf : Kernel F u L X (.pair Y C) f n)
    (hg : Kernel F u L (.pair C A) B g m) :
    Kernel F u L (.pair X A) (.pair Y B)
      (fun x y => ∑ t, f x.1 (y.1, t) * g (t, x.2) y.2) (n + m) := by
  let a := word A.width
  let b := word B.width
  let c := word C.width
  let x := word X.width
  let y := word Y.width
  obtain ⟨s, hs, hf⟩ := hf x (.pair y c) (names X) ((names Y).sumCongr (names C))
  obtain ⟨t, ht, hg⟩ := hg (.pair c a) b ((names C).sumCongr (names A)) (names B)
  let pre := (Rewire.assoc x a c).comp ((Rewire.id x).par (Rewire.swap a c))
  let post := ((Rewire.assoc y b c).comp ((Rewire.id y).par (Rewire.swap b c))).comp
    (Rewire.assoc' y c b)
  have h := (((hf.par hg).pre pre).post post).trace
  apply of_layout (a := .pair x a) (b := .pair y b) ((names X).sumCongr (names A))
    ((names Y).sumCongr (names B))
  refine ⟨s + t, Nat.add_le_add hs ht, ?_⟩
  convert h using 1
  funext i j
  exact ((view C (names C)).sum_comp (fun w =>
    f (view X (names X) i.1) (view Y (names Y) j.1, w) *
      g (w, view A (names A) i.2) (view B (names B) j.2))).symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.Kernel
end

/-!
# Computing loads from local span widths

No exterior bit identifier or global neighbor name enters a count.
The two ends of a loop both contribute to the internal degree.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing
open scoped Classical

variable {F T : Type} {m d k e : ℕ}

def Pattern.volume (P : Pattern F d k e) (inside : Bool) :=
  ∑ i, if (P.peer 0 i).isSome = inside then P.width 0 i else 0

namespace Scheme
variable (S : Scheme F) (r : S.format.obj)

private theorem by_span (v : B S.m) (c : B S.h) (inside : Bool) :
    ∑ q : S.Pin r, (if q.1.1 = (v, c, 0) ∧ (S.peer r q.1).isSome = inside then 1 else 0) =
      (S.decode ((r v).2 c)).volume inside := by
  change (∑ q : Σ p : S.Span, Fin (S.width r p), _) = _
  rw [Fintype.sum_sigma]
  change (∑ p : S.Span, ∑ _ : Fin (S.width r p),
    if p.1 = (v, c, 0) ∧ (S.peer r p).isSome = inside then (1 : ℕ) else 0) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single ((v, c, 0) : S.Vtx)]
  · unfold Pattern.volume
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [peer, Option.isSome_map, true_and]
    rfl
  · intro i hi
    simp [hi]

namespace Posting
variable [Field F] {S r} {x y : Wire} {L : Fringe x y T} {u h : ℕ}
  {G : HostNet F L h u} (p : S.Posting r G) (v : G.V × Cell h)

def atBlock := S.decode ((r (p.host v.1)).2 (p.block v.2))

private theorem end_at (t : G.diagram.End) :
    (p.toSeating.ends t).1.1 = (p.host v.1, p.block v.2, 0) ↔ G.units.place (G.diagram.station t) = v := by
  obtain ⟨⟨w, i⟩, rfl⟩ := G.diagram.portEquiv.surjective t
  rw [p.toSeating.ends_at, Diagram.station_port]
  change p.vertex w = _ ↔ _
  rw [p.vertex_eq]
  simp only [Prod.mk.injEq, p.host.injective.eq_iff, p.block.injective.eq_iff, and_true]
  exact Prod.ext_iff.symm

private theorem tabs (i : G.diagram.E) :
    (S.peer r (p.toSeating.ends (.inl (.inr i))).1).isSome = true ∧
    (S.peer r (p.toSeating.ends (.inr (.inr i))).1).isSome = true := by
  rw [(p.internal i).1, (p.proper _ _ (p.internal i).1).1]
  exact ⟨rfl, rfl⟩

theorem internal_volume : (p.atBlock v).volume true = degree G.pair v * u := by
  unfold atBlock
  rw [← S.by_span r, ← p.toSeating.ends.sum_comp]
  simp only [Fintype.sum_sum_type, p.input, p.output, (p.tabs _).1, (p.tabs _).2, Option.isSome_none,
    Bool.false_eq_true, and_false, ite_false, Finset.sum_const_zero, zero_add, and_true, p.end_at]
  rw [← degree_bundle G.pair u v, degree_sum, ← Finset.sum_add_distrib]
  refine Fintype.sum_equiv G.units.bits _ _ fun i => ?_
  change (if G.units.place (G.diagram.source i) = v then 1 else 0) +
    (if G.units.place (G.diagram.target i) = v then 1 else 0) = _
  rw [G.units.left, G.units.right]
  unfold arityCost HostNet.pair
  congr

theorem exterior_volume : (p.atBlock v).volume false = G.tetherLoad v := by
  unfold atBlock
  rw [← S.by_span r, ← p.toSeating.ends.sum_comp]
  simp only [Fintype.sum_sum_type, p.input, p.output, (p.tabs _).1, (p.tabs _).2, Option.isSome_none,
    Bool.true_eq_false, and_false, ite_false, Finset.sum_const_zero, add_zero, and_true, p.end_at]
  unfold HostNet.tetherLoad Packing.exterior
  simp only [Fintype.card_subtype, Finset.card_filter]
  congr

end Posting
end Scheme
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# A weighted stage controller and an independent payload transfer

The controller never reads exterior bits. It writes the new state
and commands, charges the scalar factors, and rejects spare selector
words. Only legal commands need to specify a transfer.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Encoding
open Coloring Transcript
open scoped Classical

universe v
variable {F : Type} [Field F] {x y : Wire} {I J : Type v}
  {G : I → Diagram F x y} {H : J → Diagram F x y}
  (E : Encoding G) (D : Encoding H) {C T : Format} {u m n : ℕ} {L : Set (Table F)}

abbrev info (i : I) : E.control.obj := (E.rows i, E.data i)

def body (i : I) (a : Val x) (b : Val y) : E.payload.obj := (E.frame i a b).2

variable (R : Selected E.snapshot D.snapshot C)

/-- A shared port between the controller and payload check carries
exactly one command record per branch. -/
theorem transfer (hu : 3 ≤ u) (cmd : ∀ i, R.choice i → T.obj)
    {f : (E.control.pair C).obj → (D.control.pair T).obj → F}
    (hk : Kernel F u L (.pair E.control C) (.pair D.control T) f m)
    (he : ∀ i c y, f (E.info i, c) y = ((R.index i).read c).elim 0 fun j =>
      if (D.info (R.next i j), cmd i j) = y then R.scalar i j else 0)
    {g : (T.pair E.payload).obj → D.payload.obj → F}
    (hg : Kernel F u L (.pair T E.payload) D.payload g n)
    (hv : ∀ i j a b y, g (cmd i j, E.body i a b) y =
      if D.body (R.next i j) a b = y then 1 else 0) :
    Transforms F u L E.snapshot D.snapshot (m + 4 * C.width + n) := by
  let _ := Fintype.ofFinite C.obj
  let _ := Fintype.ofFinite T.obj
  have h := (Kernel.sum_hidden hu hk).with_channels hg
  refine ⟨_, h, fun i => ⟨R.choice i, inferInstance, R.next i, R.scalar i, R.expands i, ?_⟩⟩
  rintro a b ⟨z, w⟩
  change I at i
  let _ := R.finite i
  change (∑ t, (∑ c, f (E.info i, c) (z, t)) * g (t, E.body i a b) w) = _
  have hs (t : T.obj) : (∑ c, f (E.info i, c) (z, t)) =
      ∑ j, if (D.info (R.next i j), cmd i j) = (z, t) then R.scalar i j else 0 :=
    (Finset.sum_congr rfl fun c _ => he i c (z, t)).trans ((R.index i).sum _)
  simp only [hs, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = @ite F ((D.info (R.next i j), D.body (R.next i j) a b) = (z, w))
    (Classical.propDecidable _) (R.scalar i j) 0
  by_cases e : D.info (R.next i j) = z
  · simp only [Prod.mk.injEq, e, true_and, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    rw [hv i j a b w, mul_ite, mul_one, mul_zero]
  · simp only [Prod.mk.injEq, e, false_and, ite_false, zero_mul, Finset.sum_const_zero]

/-- A partially specified computation is enough. On a rejected selector
there is no constraint on its output, since its weight is zero. -/
theorem transfer_of_computes (hu : 3 ≤ u) (cmd : ∀ i, R.choice i → T.obj)
    (out : I × C.obj → (D.control.pair T).obj)
    (ho : ∀ i j, out (i, (R.index i).write j) = (D.info (R.next i j), cmd i j))
    (h : Computes F u L (.pair E.control C) (.pair D.control T)
      (fun z => (E.info z.1, z.2)) out (fun z => ((R.index z.1).read z.2).elim 0 (R.scalar z.1)) m)
    {g : (T.pair E.payload).obj → D.payload.obj → F}
    (hg : Kernel F u L (.pair T E.payload) D.payload g n)
    (hv : ∀ i j a b y, g (cmd i j, E.body i a b) y =
      if D.body (R.next i j) a b = y then 1 else 0) :
    Transforms F u L E.snapshot D.snapshot (m + 4 * C.width + n) := by
  obtain ⟨f, hf, he⟩ := h
  refine E.transfer D R hu cmd hf ?_ hg hv
  intro i c y
  have h := he (i, c) y
  cases e : (R.index i).read c with
  | none => simp only [e, Option.elim_none, ite_self] at h ⊢; exact h
  | some j =>
    have ho' := ho i j
    rw [← ((R.index i).valid _ _).mp e] at ho'
    simp only [ho', e, Option.elim_some] at h
    exact h

end OAI.LinearAlgebra.MatrixExponent.Assembly.Encoding
end

/-!
# A weighted scalar-withdrawal stage

One common short table is used at every occurrence. Physical labels,
the supplemental record, and all external bits pass through unchanged.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

universe v
variable {F : Type} [Field F] {x y : Wire} {I : Type v} {u n : ℕ} {L : Set (Table F)}

theorem Transforms.of_action {X Y : Snapshot.{v} F x y} (q : X.state → Y.state)
    (c : X.state → F) (f : X.port.obj → Y.port.obj) (w : X.port.obj → F)
    (h : Action F u L X.port Y.port f w n)
    (he : ∀ i a b, X.eval i a b = c i * Y.eval (q i) a b)
    (hf : ∀ i a b, f (X.encode i a b) = Y.encode (q i) a b)
    (hw : ∀ i a b, w (X.encode i a b) = c i) : Transforms F u L X Y n := by
  refine ⟨_, h, fun i => ⟨Unit, inferInstance, fun _ => q i, fun _ => c i, ?_, ?_⟩⟩
  · intro a b
    simp only [he, Fintype.sum_unique]
  · intro a b t
    simp only [hf, hw, Fintype.sum_unique]

namespace Encoding
variable {G : I → Diagram F x y} (E : Encoding G)

abbrev sweep : Encoding (fun i => (G i).sweep) :=
  { E with scheme := E.scheme.sweep, presents := fun i => (E.presents i).sweep }

def sweepTable := weightTable (A := .addr E.scheme.ℓ) (D := .addr E.scheme.ℓ) id E.scheme.scalar

def sweepCost := updateCost E.scheme.m E.scheme.d E.scheme.h (.addr E.scheme.ℓ) (.addr E.scheme.ℓ) +
  4 * E.extra.width + 4 * E.payload.width

theorem sweep_stage (hu : 3 ≤ u) (hw : 2 * E.scheme.ℓ ≤ u) (hl : E.sweepTable ∈ L) :
    Transforms F u L E.snapshot E.sweep.snapshot E.sweepCost := by
  let A := Format.addr E.scheme.ℓ
  have h := update (m := E.scheme.m) (d := E.scheme.d) (h := E.scheme.h)
    (A := A) (D := A) id E.scheme.scalar hu (by simpa [A, two_mul] using hw) hl
  have keep (X : Format) := Action.of_map (Map.circuit (L := L) hu (Circuit.id F X))
  have k := (h.par (keep E.extra)).par (keep E.payload)
  simp only [mul_one] at k
  refine Transforms.of_action (X := E.snapshot) (Y := E.sweep.snapshot) (fun i => i)
    (fun i => Fmt.weight E.scheme.scalar (E.rows i)) _ _ k ?_ ?_ ?_
  · exact fun i a b => (E.presents i).sweep_eval a b
  · intro i a b
    rfl
  · exact fun _ _ _ => rfl

end Encoding
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # A cut through a bundle exposes its full width -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj} {x y : Wire}
  {G : Diagram F x y} (p : S.Presentation r G) (Z : Freeze G) (live : B S.m → Bool)
  (hl : ∀ v, live (p.vertex v).1 = true ↔ ¬Z.frozen v)

theorem freeze_borderWidth {u : ℕ} (hw : p.Uniform u) (j : (p.freeze Z live hl).BorderSpan) :
    (p.freeze Z live hl).borderWidth j = u := by
  let q := p.freeze Z live hl
  let b : q.BorderBit := ⟨j, ⟨0, j.property.1⟩⟩
  let i := q.exteriorBits b
  have ht : S.width r (p.toSeating.ends (fullEnd Z (boundaryEnd Z.core i))).1 = u := by
    cases i with
    | inl t => exact p.wirePin_width hw (Z.input t).val false
    | inr t => exact p.wirePin_width hw (Z.output t).val true
  have he : (p.toSeating.ends (fullEnd Z (boundaryEnd Z.core i))).1 = (q.vertex j.val.1, j.val.2) :=
    (p.span_full Z live hl _).symm.trans (congrArg Sigma.fst (q.border_pin b))
  rw [he] at ht
  unfold borderWidth
  have ha : live ((p.freeze Z live hl).vertex j.val.1).1 = true := (hl _).mpr j.val.1.property
  rw [S.width_cut, if_pos ha]
  exact ht

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

/-!
# Payload and header costs

The field extension is used for station weights. A tagged permutation
over the ground field already gives the required graph over the extension.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring Transcript
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem tag_map {j v m : ℕ} (ht : Radix.Tag F j v m) : Radix.Tag K j v m := by
  unfold Radix.Tag Tagged.tag Tagged.permuted at ht ⊢
  simpa only [apply_ite (algebraMap F K), map_one, map_zero] using ht.map (algebraMap F K)

theorem wide_cost (h : Radix.WideTag F) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n j v : ℕ, 1 ≤ j → j ≤ n → n ^ A ≤ v →
      ∃ m ≤ ⌈C * (n : ℝ) ^ ζ⌉₊*(2 ^ j * v), Radix.Tag F j v m := by
  obtain ⟨A, _, C, ht⟩ := h ζ hζ
  refine ⟨A, max C 0, le_max_right _ _, fun n j v hj hle hv => ?_⟩
  obtain ⟨m, hm, hb⟩ := ht j v hj ((Nat.pow_le_pow_left hle _).trans hv)
  refine ⟨m, ?_, hm⟩
  have h' : (m : ℝ) ≤ ⌈max C 0 * (n : ℝ) ^ ζ⌉₊ * ((2 : ℝ) ^ j * v) := by
    calc
      _ ≤ (C * (j : ℝ) ^ ζ) * ((2 : ℝ) ^ j * v) := by linarith only [hb]
      _ ≤ (max C 0 * (n : ℝ) ^ ζ) * ((2 : ℝ) ^ j * v) := by gcongr; exact le_max_left _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  exact_mod_cast h'

variable (m V k m' V' k' d : ℕ)

abbrev payloadChannels := (payloadBank m V k m' V' k').channels (max k k') d

theorem bank_capacity : (payloadBank m V k m' V' k').capacity =
    (Fmt.payload m V k).width + (Fmt.payload m' V' k').width := by
  unfold Bank.capacity payloadBank
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Fmt.payload, Format.width, Fintype.card_sigma, Fintype.card_fin]
  rfl

theorem bank_slots : Fintype.card (payloadBank m V k m' V' k').Slot ≤
    (max k k' + 1) * (2 ^ m + 2 ^ m') := by
  change Fintype.card (Slot (2 ^ m) V k ⊕ Slot (2 ^ m') V' k') ≤ _
  rw [Fintype.card_sum, mul_add]
  refine Nat.add_le_add ((Transcript.card_slots ..).trans ?_) ((Transcript.card_slots ..).trans ?_)
  · exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (le_max_left _ _) _)
  · exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (le_max_right _ _) _)

private theorem budget {q a b H V d T v : ℕ} (ha : a ≤ 2 * (q + 1) * V) (hb : b ≤ (q + 1) * H) :
    20000 * T * (1 + a + (q + 1) * (10 * a + 4 * d * b * v)) ≤ 500000 * T * (q + 1) ^ 2 * (1 + V + d * H * v) := by
  calc
    _ ≤ 20000 * T * (1 + 2 * (q + 1) * V + (q + 1) * (10 * (2 * (q + 1) * V) + 4 * d * ((q + 1) * H) * v)) := by gcongr
    _ ≤ _ := by ring_nf; omega

theorem payload_kernel {L : Set (Table K)} {u H W A : ℕ}
    (hu : 3 ≤ u) (hn : d * ((max k k' + 1) * (2 ^ m + 2 ^ m')) < 2 ^ H)
    (ht : ∀ j v, 1 ≤ j → j ≤ H → H ^ A ≤ v → ∃ s ≤ W * (2 ^ j * v), Radix.Tag F j v s) :
    let S := payloadChannels m V k m' V' k' d
    let ℓ := max k k'
    Kernel K u L (S.control.pair (Fmt.payload m V k)) (Fmt.payload m' V' k') (S.kernel K)
      (500000 * ((102 + ℓ) ^ 8 + W) * (ℓ + 1) ^ 2 * (1 + (V + V') + d * (2 ^ m + 2 ^ m') * (H ^ A + H + 1))) := by
  intro S ℓ
  let P := payloadBank m V k m' V' k'
  let T := (102 + ℓ) ^ 8 + W
  let v := H ^ A + H + 1
  have hdepth (i : P.Slot) : P.depth i ≤ ℓ := by
    rcases i with i | i
    · exact (Nat.lt_succ_iff.mp i.1.isLt).trans (le_max_left _ _)
    · exact (Nat.lt_succ_iff.mp i.1.isLt).trans (le_max_right _ _)
  have hs := bank_slots m V k m' V' k'
  have hw := P.realize (F := K) (L := L) ℓ d H T v hu hdepth
    ((Nat.mul_le_mul_left d hs).trans_lt hn)
    (Nat.le_add_right _ _) (by unfold v; omega) (by
      intro a b ha hb hbig
      obtain ⟨t, he, ht⟩ := ht a b ha hb (le_trans (by unfold v; omega) hbig)
      exact ⟨t, he.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), tag_map ht⟩)
  have hcap : P.capacity ≤ 2 * (ℓ + 1) * (V + V') := by
    rw [bank_capacity]
    calc
      _ ≤ (k + 1) * (2 * V) + (k' + 1) * (2 * V') := Nat.add_le_add (Fmt.width_payload ..) (Fmt.width_payload ..)
      _ ≤ (ℓ + 1) * (2 * V) + (ℓ + 1) * (2 * V') := by gcongr <;> unfold ℓ <;> omega
      _ = _ := by ring
  intro a b i j
  obtain ⟨s, hs', hnet⟩ := hw a b i j
  refine ⟨s, hs'.trans ?_, hnet⟩
  rw [add_assoc 1, ← bank_capacity]
  exact budget (q := ℓ) (T := T) (v := v) (d := d) hcap hs

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Exterior transfer between snapshots

An exterior position has a name independent of the snapshot. The
two boundary bijections therefore determine a permutation between
the occupied prefixes of the banks.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring
open scoped Classical

namespace Payload
variable {a b c a' b' c' d : ℕ} {x : Payload a b c} {y : Payload a' b' c'}

/-- The two host lists may repeat entries. Use the first matching
slot for each contact. -/
def contacts (f : y.Bit ↪ x.Bit) (left : B a → Fin d → B a') (right : B a' → Fin d → B a)
    (hl : ∀ i, ∃ k, left (f i).1 k = i.1) (hr : ∀ i, ∃ k, right i.1 k = (f i).1) :
    Contacts f d := by
  let E := {e : B a × B a' // ∃ i, ((f i).1, i.1) = e}
  have hs (e : E) : ∃ k, left e.val.1 k = e.val.2 := by
    obtain ⟨i, h⟩ := e.property
    rw [← h]; exact hl i
  have ht (e : E) : ∃ k, right e.val.2 k = e.val.1 := by
    obtain ⟨i, h⟩ := e.property
    rw [← h]; exact hr i
  let l (e : E) := (Finset.univ.filter (fun k => left e.val.1 k = e.val.2)).min'
    (Finset.filter_nonempty_iff.mpr (by simpa using hs e))
  let r (e : E) := (Finset.univ.filter (fun k => right e.val.2 k = e.val.1)).min'
    (Finset.filter_nonempty_iff.mpr (by simpa using ht e))
  have h₁ (e : E) : left e.val.1 (l e) = e.val.2 :=
    (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun k => left e.val.1 k = e.val.2)) _)).2
  have h₂ (e : E) : right e.val.2 (r e) = e.val.1 :=
    (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun k => right e.val.2 k = e.val.1)) _)).2
  refine { E := E
           src := ⟨fun e => (e.val.1, l e), ?_⟩
           dst := ⟨fun e => (e.val.2, r e), ?_⟩
           edge := fun i => ⟨((f i).1, i.1), i, rfl⟩
           from_host := fun _ => rfl
           to_host := fun _ => rfl
           no_repeat := f.injective }
  · intro u v he
    obtain ⟨ha, hb⟩ := Prod.mk.inj he
    exact Subtype.ext (Prod.ext ha ((h₁ u).symm.trans ((congrArg₂ left ha hb).trans (h₁ v))))
  · intro u v he
    obtain ⟨ha, hb⟩ := Prod.mk.inj he
    exact Subtype.ext (Prod.ext ((h₂ u).symm.trans ((congrArg₂ right ha hb).trans (h₂ v))) ha)

end Payload

namespace Encoding

universe v
variable {F : Type} [Field F] {x y : Wire} {I J : Type v}
  {G : I → Diagram F x y} {H : J → Diagram F x y}
  (E : Encoding G) (D : Encoding H)

def relabel (i : I) (j : J) : D.scheme.exposed (D.rows j) ≃ E.scheme.exposed (E.rows i) :=
  (D.presents j).boundary.symm.trans (E.presents i).boundary

def sources (i : I) (j : J) : (D.scheme.payload (D.rows j) (D.fits j)).Bit ≃
    (E.scheme.payload (E.rows i) (E.fits i)).Bit :=
  (D.scheme.index _ _).symm.trans ((E.relabel D i j).trans (E.scheme.index _ _))

abbrev channels (d : ℕ) :=
  payloadChannels E.scheme.m E.volume E.height D.scheme.m D.volume D.height d

/-- Check the payload independently of the controller's branch weights. -/
theorem routed {d : ℕ} (i : I) (j : J) (M : Payload.Contacts (E.sources D i j) d)
    (a : Val x) (b : Val y) (z : D.payload.obj) :
    (E.channels D d).kernel F (M.traffic.links.plan.control, E.body i a b) z =
      if D.body j a b = z then 1 else 0 := by
  let f := E.relabel D i j
  have he : (E.presents i).exterior a b ∘ f = (D.presents j).exterior a b := by
    funext p
    obtain ⟨u, rfl⟩ := (D.presents j).boundary.surjective p
    simp only [Function.comp_apply, f, relabel, Equiv.trans_apply, Equiv.symm_apply_apply,
      Scheme.Presentation.exterior_boundary]
  have hc := Scheme.transfer_kernel E.scheme D.scheme (E.fits i) (D.fits j) f M
    ((E.presents i).exterior a b) z
  rw [he] at hc
  change _ = if D.scheme.store _ _ _ = z then 1 else 0
  refine hc.trans ?_
  exact if_congr eq_comm rfl rfl

end Encoding
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Contiguous spans in one channel bank

The weighted prefix includes exactly the earlier order indices in the
same contact. Equal order indices are never counted against one
another, so inactive rows can safely duplicate any index.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring Finset

variable {w p n : ℕ}

/-- Fields are contact, length, order and bank start. -/
abbrev Entry (w p n : ℕ) := Format.pair (.addr p) (.pair (.addr w) (.pair (.addr n) (.addr w)))
abbrev Input (w p n : ℕ) := Format.vec n (Entry w p n)

def pack (x : (Input w p n).obj) : (Fragments.Input w p n).obj :=
  (fun c => ∑ j with (x j).1 = c, (x j).2.1,
   fun i => ((x i).1, (∑ j with (x j).1 = (x i).1 ∧ (x j).2.2.1 < (x i).2.2.1, (x j).2.1),
      (x i).2.1, (x i).2.2.2))

def Fits (x : (Input w p n).obj) : Prop :=
  ∀ c, (∑ i with (x i).1 = c, (x i).2.1.val) < 2 ^ w

theorem val_sum {I : Type} (S : Finset I) (y : I → B w)
    (h : (∑ i ∈ S, (y i).val) < 2 ^ w) :
    (∑ i ∈ S, y i).val = ∑ i ∈ S, (y i).val := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi] at h
    rw [sum_insert hi, sum_insert hi, Fin.val_add, ih (by omega), Nat.mod_eq_of_lt h]

theorem lengths (x : (Input w p n).obj) (h : Fits x) (c : B p) :
    ((pack x).1 c).val = ∑ j with (x j).1 = c, (x j).2.1.val := val_sum _ _ (h c)

theorem starts (x : (Input w p n).obj) (h : Fits x) (i : B n) :
    ((pack x).2 i).2.1.val = ∑ j with (x j).1 = (x i).1 ∧ (x j).2.2.1 < (x i).2.2.1,
      (x j).2.1.val := by
  apply val_sum
  exact (sum_le_sum_of_subset (by intro j hj; simpa using (mem_filter.mp hj).2.1)).trans_lt (h (x i).1)

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! Compute strict weighted prefixes by looking up the start of the sorted run. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring Finset
variable {w k n : ℕ}

def earlier (f : B n → B k) (x : B n → B w) (i : B n) := ∑ j with f j < f i, x j

private theorem earlier_sorted (f : B n → B k) (x : B n → B w) (i : B n) :
    earlier f x i = ∑ j with j < leader (f ∘ order f) ((order f).symm i), x (order f j) := by
  have hm := order_mono f
  let j := leader (f ∘ order f) ((order f).symm i)
  obtain ⟨he, hl⟩ := leader_spec _ hm ((order f).symm i)
  have hj : f (order f j) = f i := by simpa using he
  have key (t : B n) : f (order f t) < f i ↔ t < j := by
    constructor
    · exact fun h => lt_of_not_ge fun hu => h.not_ge (hj ▸ hm hu)
    · intro h
      refine lt_of_le_of_ne ((hm h.le).trans_eq hj) (fun eq => h.not_ge (hl t ?_))
      simpa using eq
  unfold earlier
  simp only [sum_filter]
  rw [← Equiv.sum_comp (order f) (fun t => if f t < f i then x t else 0)]
  simp only [key, j]

variable (F : Type) [Field F] {t : ℕ}

theorem cheap_prefix (hw : w ≤ t) :
    Cheap F n t (Column n w) (Column n w) (fun x j => ∑ i with i < j, x i) 5 := by
  refine ⟨_, BatchDescent.prefix_sum F n w, ?_⟩
  have he : 2 * w + 100000 * (1 + w) ≤ (100 + t) ^ 5 := by ring_nf; omega
  simp only [Column, Format.width_vec, Format.width_addr]
  linarith only [Nat.mul_le_mul_left (2 ^ n) he]

private abbrev Columns (n k w : ℕ) := Format.pair (Column n k) (Column n w)

theorem cheap_earlier (h : n + k + w ≤ t) :
    Cheap F n t (Columns n k w) (Column n w) (fun z => earlier z.1 z.2) 110 := by
  have hk : n + k ≤ t := by omega
  have hn : n ≤ t := by omega
  have hw : w ≤ t := by omega
  have hi : (Columns n k w).width ≤ 2 ^ n * (100 + t) ^ 1 := by
    simp only [Columns, Column, Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have z := Cheap.id F hi
  have σ := z.fst.comp ((cheap_order F n k).widen hk)
  have read := Cheap.lookup F n t (.addr w) hn (by simpa using hw)
  have weights := (z.snd.pair σ).comp read
  have scan := weights.comp (cheap_prefix F hw)
  have l := z.fst.comp ((cheap_sorted_leader F n k).widen hk)
  have inv := z.fst.comp ((cheap_inverse_order F n k).widen hk)
  have key := (l.pair inv).comp (Cheap.lookup F n t (.addr n) hn (by simpa using hn))
  have net := ((scan.pair key).comp read).mono (d := 110) (by decide)
  convert net using 1
  funext z i
  exact earlier_sorted z.1 z.2 i

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-!
# Channel starts

Subtract the prefix in contact order from the prefix in lexicographic
(contact, position) order. Modular arithmetic suffices even if the sum
across different channels overflows.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan

open Coloring Finset
variable {w p n t : ℕ}

private def joint (x : (Entry w p n).obj) : B (p + n) :=
  (Match.rowIndex p n).symm (x.1, x.2.2.1)

private theorem joint_lt (x y : (Entry w p n).obj) :
    joint x < joint y ↔ x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.2.1 < y.2.2.1) := by
  have h (x y : (Entry w p n).obj) (h : x.1 < y.1) : joint x < joint y := by
    change x.2.2.1.val + 2 ^ n * x.1.val < y.2.2.1.val + 2 ^ n * y.1.val
    have he := Nat.mul_le_mul_left (2 ^ n) (show x.1.val + 1 ≤ y.1.val from h)
    rw [mul_add, mul_one] at he
    have hx := x.2.2.1.isLt
    omega
  rcases lt_trichotomy x.1 y.1 with he | he | he
  · simp [he, h x y he]
  · change (x.2.2.1.val + 2 ^ n * x.1.val < y.2.2.1.val + 2 ^ n * y.1.val) ↔ _
    rw [he]
    simp
  · simp [he.not_gt, he.ne', (h y x he).not_gt]

private theorem start_eq (x : (Input w p n).obj) (i : B n) :
    ((pack x).2 i).2.1 =
      earlier (joint ∘ x) (fun j => (x j).2.1) i -
        earlier (fun j => (x j).1) (fun j => (x j).2.1) i := by
  simp only [pack, earlier, sum_filter, Function.comp_apply, ← sum_sub_distrib, joint_lt]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : (x j).1 < (x i).1
  · simp [h, h.ne]
  · simp [h]

variable (F : Type) [Field F]

theorem entry_width (h : 2 * n + p + w ≤ t) : (Entry w p n).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by
  simp [Entry]; ring_nf; omega

private theorem cheap_joint (h : 2 * n + p + w ≤ t) :
    Cheap F 0 t (Entry w p n) (.addr (p + n)) joint 10 := by
  have x := Cheap.id F (entry_width h)
  have a : Cheap F 0 t (.pair (.addr p) (.addr n)) (.addr (p + n)) (Match.rowIndex p n).symm 2 := by
    refine ⟨_, Match.append_address F p n, ?_⟩
    simp; ring_nf; omega
  exact ((x.fst.pair x.snd.snd.fst).comp a).mono (by decide)

private theorem cheap_sub (h : w ≤ t) :
    Cheap F 0 t (.pair (.addr w) (.addr w)) (.addr w) (fun y => y.1 - y.2) 20 := by
  have x := Cheap.id F (show (Format.pair (.addr w) (.addr w)).width ≤ 2 ^ 0 * (100 + t) ^ 2 by
    simp; ring_nf; omega)
  have neg := x.snd.comp ((Intervals.cheap_neg F w).widen h)
  convert ((x.fst.pair neg).comp (Intervals.cheap_add F h)).mono (d := 20) (by decide) using 1
  funext y
  exact sub_eq_add_neg _ _

theorem cheap_fragments (h : 2 * n + p + w ≤ t) :
    Cheap F n t (Input w p n) (.vec n (Fragments.Entry w p)) (fun x => (pack x).2) 130 := by
  have x := Cheap.id F (entry_width h)
  have keys := Cheap.map _ (fun _ : B n => cheap_joint F h)
  have contacts := Cheap.map _ (fun _ : B n => x.fst)
  have weights := Cheap.map _ (fun _ : B n => x.snd.fst)
  have banks := Cheap.map _ (fun _ : B n => x.snd.snd.snd)
  have before := (keys.pair weights).comp (cheap_earlier F (show n + (p + n) + w ≤ t by omega))
  have base := (contacts.pair weights).comp (cheap_earlier F (show n + p + w ≤ t by omega))
  have sub := Cheap.map _ (fun _ : B n => cheap_sub F (show w ≤ t by omega))
  have start := (before.pair base).zip.comp sub
  have lenPtr := (weights.pair banks).zip
  have record := (contacts.pair (start.pair lenPtr).zip).zip
  convert record.mono (d := 130) (by decide) using 1
  funext x i
  exact Prod.ext rfl (Prod.ext (start_eq x i) rfl)

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! Generate the channel totals and contiguous fragment runs. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring Finset
variable (F : Type) [Field F] {w p n t : ℕ}

theorem cheap_sum (h : w ≤ t) :
    Cheap F n t (Column n w) (.addr w) (fun y => ∑ i, y i) 10 := by
  have ha : (Format.addr w).width ≤ 2 ^ n * (100 + t) ^ 1 := by
    rw [Format.width_addr, pow_one]
    exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
  have get := Cheap.project F (A := Column n w) (D := .addr w) (f := fun y => y ⊤)
    (column_width n h) ha (fun j => (⊤, j)) (fun _ _ => rfl)
  have add := Peers.lift F (Intervals.cheap_add F h) (Nat.zero_le n)
  have total := (((cheap_prefix F h).comp get).pair get).comp add
  convert total.mono (d := 10) (by decide) using 1
  funext y
  change (∑ i, y i) = (∑ i with i < ⊤, y i) + y ⊤
  rw [show ({i : B n | i < ⊤} : Finset _) = univ.erase ⊤ by ext; simp [lt_top_iff_ne_top]]
  exact (sum_erase_add _ _ (mem_univ _)).symm

private theorem cheap_amount (h : 2 * n + p + w ≤ t) (a : B p) :
    Cheap F 0 t (Entry w p n) (.addr w) (fun x => if x.1 = a then x.2.1 else 0) 12 := by
  have hi := entry_width h
  have hp : (Format.addr p).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp; ring_nf; omega
  have hw : (Format.addr w).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp; ring_nf; omega
  have x := Cheap.id F hi
  have eq := (x.fst.pair (Cheap.const F hi hp a)).comp (cheap_eq F (show p ≤ t by omega))
  have args := (x.snd.fst.pair (Cheap.const F hi hw 0)).pair eq
  have net := args.comp ((cheap_select F w).widen (show w ≤ t by omega))
  convert net.mono (d := 12) (by decide) using 1
  funext z
  simp

private theorem cheap_lengths (h : 2 * n + p + w ≤ t) :
    Cheap F (n + p) t (Input w p n) (Column p w) (fun x => (pack x).1) 15 := by
  let A := Input w p n
  have one (a : B p) : Cheap F n t A (.addr w) (fun x => (pack x).1 a) 13 := by
    have f := (Cheap.map _ (fun _ : B n => cheap_amount F h a)).comp
      (cheap_sum F (show w ≤ t by omega))
    convert f.mono (d := 13) (by decide) using 1
    funext x
    simp only [pack, Function.comp_apply, sum_filter]
  let C := 2 ^ n * (100 + t) ^ 13
  have each (a : B p) : Circuit F A (.addr w) (fun x => (pack x).1 a) C := by
    obtain ⟨m, hm, hb⟩ := one a
    exact hm.mono (by unfold C; omega)
  let D := Format.vec p A
  have copy : Circuit F A D (fun x _ => x) (A.width + 2 * D.width) :=
    Circuit.project (fun i => i.2) (fun _ _ => rfl)
  have k := copy.comp (Circuit.map _ each)
  refine ⟨_, k, ?_⟩
  obtain ⟨m, _, hb⟩ := one 0
  change A.width + (Format.addr w).width + m ≤ C at hb
  have he := Nat.mul_le_mul_left (2 ^ p) hb
  have hc := Nat.le_mul_of_pos_left C (Nat.two_pow_pos p)
  have hu : 10 * (2 ^ p * C) ≤ 2 ^ (n + p) * (100 + t) ^ 15 := by
    rw [show 2 ^ (n + p) * (100 + t) ^ 15 = (2 ^ p * C) * (100 + t) ^ 2 by
      unfold C; rw [pow_add, show 15 = 13 + 2 from rfl, pow_add]; ac_rfl, mul_comm 10]
    exact Nat.mul_le_mul_left _ (by ring_nf; omega)
  change A.width + (Column p w).width + (A.width + 2 * D.width + 2 ^ p * C) ≤ _
  simp only [Column, D, Format.width_vec]
  linarith only [hu, hb, he, hc, Nat.zero_le (2 ^ p * m), Nat.zero_le (2 ^ p * (Format.addr w).width)]

theorem cheap (w p n : ℕ) :
    Cheap F (n + p) (2 * n + p + w) (Input w p n) (Fragments.Input w p n) pack 131 := by
  have h₁ := cheap_lengths F (le_rfl : 2 * n + p + w ≤ 2 * n + p + w)
  have h₂ := Peers.lift F (cheap_fragments F (le_rfl : 2 * n + p + w ≤ 2 * n + p + w)) (Nat.le_add_right n p)
  exact h₁.pair h₂

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! # Computing bank offsets and lengths from the ordered spans -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring Finset

abbrev header (w p n : ℕ) := Format.pair (.addr p) (.pair (.addr w) (.addr n))
abbrev entries (w p n : ℕ) := Format.vec n (header w p n)

variable {w p n : ℕ} (x : (entries w p n).obj)

def total := ∑ i, (x i).2.1

def offsets : (Input w p n).obj := fun i =>
  ((x i).1, (x i).2.1, (x i).2.2, ∑ j with j < i, (x j).2.1)

theorem total_val (hx : (∑ i, (x i).2.1.val) < 2 ^ w) :
    (total x).val = ∑ i, (x i).2.1.val := val_sum _ _ hx

theorem offset_val (hx : (∑ i, (x i).2.1.val) < 2 ^ w) (i : B n) :
    ((offsets x i).2.2.2).val = ∑ j with j < i, (x j).2.1.val :=
  val_sum _ _ ((sum_le_sum_of_subset (subset_univ _)).trans_lt hx)

abbrev Row (w p n : ℕ) := Format.pair (.addr w) (Fragments.Input w p n)

def compile : (Row w p n).obj := (total x, pack (offsets x))

variable (F : Type) [Field F]

theorem cheap_entries (w p n : ℕ) :
    Cheap F (n + p) (2 * n + p + w) (entries w p n) (Row w p n) compile 140 := by
  let t := 2 * n + p + w
  have ht : w ≤ t := Nat.le_add_left _ _
  have h₁ : (header w p n).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by
    simp only [header, Format.width_pair, Format.width_addr, pow_zero, one_mul]
    ring_nf
    omega
  have h₂ : (Format.pair (header w p n) (.addr w)).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by
    simp only [header, Format.width_pair, Format.width_addr, pow_zero, one_mul]
    ring_nf
    omega
  have h₃ : (entries w p n).width ≤ 2 ^ n * (100 + t) ^ 2 := by
    rw [entries, Format.width_vec]
    exact Nat.mul_le_mul_left _ (by simpa using h₁)
  have strip := Cheap.map _ (fun _ : B n => (Cheap.id F h₁).snd.fst)
  have size := strip.comp (cheap_sum F ht)
  have offsets' := strip.comp (cheap_prefix F ht)
  have rekey : Cheap F 0 t (.pair (header w p n) (.addr w)) (Entry w p n)
      (fun x => (x.1.1, x.1.2.1, x.1.2.2, x.2)) 3 := by
    let key : (Entry w p n).pins → (Format.pair (header w p n) (.addr w)).pins
      | .inl i => .inl (.inl i)
      | .inr (.inl i) => .inl (.inr (.inl i))
      | .inr (.inr (.inl i)) => .inl (.inr (.inr i))
      | .inr (.inr (.inr i)) => .inr i
    exact Cheap.project F h₂ (entry_width le_rfl) key (by rintro _ (i|i|i|i) <;> rfl)
  have h := (((Cheap.id F h₃).pair offsets').zip.comp (Cheap.map _ (fun _ => rekey)))
  have h' := (Peers.lift F h (Nat.le_add_right n p)).comp (cheap F w p n)
  exact ((Peers.lift F size (Nat.le_add_right n p)).pair h').mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! # Recording coincidences among paths from one host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
open Coloring
variable (F : Type) [Field F] {m q t : ℕ}

theorem cheap_equal (hm : m ≤ t) (hq : 2 ^ q ≤ t) :
    Cheap F m t (Rows m q) (.vec m (Format.vec q (.vec q .bit)))
      (fun a x i j => decide (a x i = a x j)) 25 := by
  have cols (i j : B q) := ((column F hm hq i).pair (column F hm hq j)).zip
  have test (i j : B q) := (cols i j).comp (Cheap.map _ (fun _ => cheap_eq F hm))
  have all := Cheap.share _ (fun i => Cheap.share _ (test i) hq) hq
  let X := Format.vec q (.vec q (.vec m .bit))
  let Y := Format.vec m (Format.vec q (.vec q .bit))
  have hb : Y.width ≤ 2 ^ m * (100 + t) ^ 2 := by
    simp only [Y, Format.width_vec]
    rw [Format.width_bit, mul_one]
    apply Nat.mul_le_mul_left
    nlinarith only [Nat.mul_le_mul hq hq]
  have hc : X.width = Y.width := by simp only [X, Y, Format.width_vec]; ring
  have copy : Cheap F m t X Y (fun a x i j => a i j x) 3 :=
    Cheap.project F (hc.le.trans hb) hb (fun z => (z.2.1, z.2.2.1, z.1, z.2.2.2)) fun _ _ => rfl
  exact (all.comp copy).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
end


