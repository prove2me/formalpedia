-- Prove2me | Definitions.hex_f2.hex_f9.Def_SidRank
-- name    : SidRank
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T16:07:05.654707+00:00
-- url     : https://prove2.me/theorems/f2f9c34e-2492-5446-a055-4d11f0d2a050
-- title:
--   Sidorenko residual module Rank
-- statement:
--   Module `Rank` of the Sidorenko residual certificate (35-vertex example, rank budget and ordering), published as supporting definitions for the placed-residual theorems. Source mvp593/math sidorenko, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math sidorenko/Sidorenko/Rank.lean (Apache-2.0).

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Definitions.hex_27.hex_9c.Def_SidGraph
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Sidorenko

open Module Submodule

section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A tagged prefix, stored in reverse chronological order. -/
abbrev Entry (V : Type*) := Pair × V

/-- Subspace spanned by the selected entries of a prefix. -/
def spanPrefix (K : Type*) [Field K] [Module K V] (p : Pair → Bool) :
    List (Entry V) → Submodule K V
  | [] => ⊥
  | (e,x) :: xs => if p e then (K ∙ x) ⊔ spanPrefix K p xs else spanPrefix K p xs

def allPairs : Pair → Bool := fun _ => true

omit [FiniteDimensional K V] in
theorem prefix_mono {p q : Pair → Bool} (hpq : ∀ e, p e = true → q e = true)
    (xs : List (Entry V)) : spanPrefix K p xs ≤ spanPrefix K q xs := by
  induction xs with
  | nil => exact le_rfl
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    cases hp : p e with
    | true => simpa [spanPrefix, hp, hpq e hp] using sup_le_sup_left ih (K ∙ x)
    | false =>
      cases hq : q e with
      | true => simpa [spanPrefix, hp, hq] using ih.trans (le_sup_right (a := K ∙ x))
      | false => simpa [spanPrefix, hp, hq] using ih

omit [FiniteDimensional K V] in
theorem spanPrefix_append (p : Pair → Bool) (xs ys : List (Entry V)) :
    spanPrefix K p (xs ++ ys) = spanPrefix K p xs ⊔ spanPrefix K p ys := by
  induction xs with
  | nil => simp [spanPrefix]
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    cases hp : p e <;> simp [spanPrefix, hp, ih, sup_assoc, sup_left_comm]

theorem prefix_union (p q : Pair → Bool) (xs : List (Entry V)) :
    spanPrefix K (fun e => p e || q e) xs = spanPrefix K p xs ⊔ spanPrefix K q xs := by
  induction xs with
  | nil => simp [spanPrefix]
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    cases hp : p e <;> cases hq : q e <;> simp [spanPrefix, hp, hq, ih, sup_assoc, sup_left_comm]

noncomputable def indicator (S : Submodule K V) (x : V) : Nat :=
  open Classical in if x ∈ S then 0 else 1

omit [FiniteDimensional K V] in
theorem indicator_anti {S T : Submodule K V} (h : S ≤ T) (x : V) :
    indicator T x ≤ indicator S x := by
  classical
  by_cases hx : x ∈ S
  · simp [indicator, hx, h hx]
  · simp [indicator, hx]; split <;> omega

theorem finrank_insert (S : Submodule K V) (x : V) :
    finrank K (((K ∙ x) ⊔ S : Submodule K V)) = finrank K S + indicator S x := by
  classical
  by_cases hx : x ∈ S
  · rw [sup_eq_right.mpr ((span_singleton_le_iff_mem x S).mpr hx)]
    simp [indicator, hx]
  · have hx0 : x ≠ 0 := fun h => hx (h ▸ S.zero_mem)
    have hh : (K ∙ x) ⊓ S = ⊥ := (disjoint_span_singleton_of_notMem hx).symm.eq_bot
    have hid := finrank_sup_add_finrank_inf_eq (K ∙ x) S
    rw [hh, finrank_bot, add_zero, finrank_span_singleton hx0] at hid
    simpa [add_comm, indicator, hx] using hid

/-- Count the growth of selection `q` only at entries selected by `p`. -/
noncomputable def growth (K : Type*) [Field K] [Module K V]
    (p q : Pair → Bool) : List (Entry V) → Nat
  | [] => 0
  | (e,x) :: xs => growth K p q xs + (if p e then indicator (spanPrefix K q xs) x else 0)

/-- Rank increments in a later block, measured relative to an already present
base block. The vector for each entry is tested against the rest of the later
block and the base. -/
noncomputable def growthAfter (K : Type*) [Field K] [Module K V]
    (p q : Pair → Bool) (base : List (Entry V)) : List (Entry V) → Nat
  | [] => 0
  | (e,x) :: xs => growthAfter K p q base xs +
      (if p e then indicator (spanPrefix K q (xs ++ base)) x else 0)

theorem growth_eq_growthAfter_nil (p q : Pair → Bool) (xs : List (Entry V)) :
    growth K p q xs = growthAfter K p q [] xs := by
  induction xs with
  | nil => rfl
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    simp [growth, growthAfter, ih]

theorem finrank_prefix_after (p : Pair → Bool) (base xs : List (Entry V)) :
    finrank K (spanPrefix K p (xs ++ base)) =
      finrank K (spanPrefix K p base) + growthAfter K p p base xs := by
  induction xs with
  | nil => simp [growthAfter]
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    cases hp : p e with
    | false =>
      have hs : spanPrefix K p ((e,x) :: xs ++ base) = spanPrefix K p (xs ++ base) := by
        simp [spanPrefix, hp]
      rw [hs, ih]
      simp [growthAfter, hp]
    | true =>
      have hs : spanPrefix K p ((e,x) :: xs ++ base) =
          (K ∙ x) ⊔ spanPrefix K p (xs ++ base) := by
        simp [spanPrefix, hp]
      rw [hs, finrank_insert, ih]
      simp [growthAfter, hp]
      omega

theorem finrank_prefix (p : Pair → Bool) (xs : List (Entry V)) :
    finrank K (spanPrefix K p xs) = growth K p p xs := by
  induction xs with
  | nil => exact finrank_bot K V
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    cases h : p e with
    | false =>
      have hs : spanPrefix K p ((e,x) :: xs) = spanPrefix K p xs := by simp [spanPrefix, h]
      rw [hs]
      simpa [growth, h] using ih
    | true =>
      have hs : spanPrefix K p ((e,x) :: xs) = (K ∙ x) ⊔ spanPrefix K p xs := by
        simp [spanPrefix, h]
      rw [hs, finrank_insert, ih]
      simp [growth, h]

omit [FiniteDimensional K V] in
theorem growth_global_le (p : Pair → Bool) (xs : List (Entry V)) :
    growth K p allPairs xs ≤ growth K p p xs := by
  induction xs with
  | nil => simp [growth]
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    have h := indicator_anti (prefix_mono (K := K) (p := p) (q := allPairs)
      (fun _ _ => rfl) xs) x
    cases he : p e <;> simp [growth, he] <;> omega

/-- The record's rank inequality; the right hand side is the sum of the
endpoint increments minus the global increments on the union of the two stars. -/
theorem rank_bound (a b : Point) (xs : List (Entry V)) :
    finrank K (spanPrefix K (touches a) xs ⊓ spanPrefix K (touches b) xs : Submodule K V) +
      growth K (fun e => touches a e || touches b e) allPairs xs ≤
        growth K (touches a) (touches a) xs + growth K (touches b) (touches b) xs := by
  have hid := finrank_sup_add_finrank_inf_eq (spanPrefix K (touches a) xs) (spanPrefix K (touches b) xs)
  rw [← prefix_union, finrank_prefix, finrank_prefix (touches a), finrank_prefix (touches b)] at hid
  have hle := growth_global_le (K := K) (fun e => touches a e || touches b e) xs
  omega

structure TypeStep where
  g : Nat
  l₁ : Nat
  l₂ : Nat

noncomputable def typeOf (K : Type*) [Field K] [Module K V] (xs : List (Entry V))
    (e : Pair) (x : V) : TypeStep :=
  open Classical in
  ⟨indicator (spanPrefix K allPairs xs) x,
    indicator (spanPrefix K (touches e.1) xs) x,
    indicator (spanPrefix K (touches e.2) xs) x⟩

omit [FiniteDimensional K V] in
theorem global_le_local (xs : List (Entry V)) (e : Pair) (x : V) :
    (typeOf K xs e x).g ≤ (typeOf K xs e x).l₁ ∧
      (typeOf K xs e x).g ≤ (typeOf K xs e x).l₂ :=
  ⟨indicator_anti (prefix_mono (fun _ _ => rfl) xs) x,
   indicator_anti (prefix_mono (fun _ _ => rfl) xs) x⟩

/-- The at-most-two slots contributed by one pair. -/
def pairSlots (basis : Pair → Option (V × V)) (e : Pair) : List (Entry V) :=
  match basis e with
  | none => []
  | some (u,w) => [(e,u),(e,w)]

/-- Active pairs in the fixed enumeration, each with u followed by w in
chronological order. `placed` reverses this for the prefix recursion. -/
def placed (basis : Pair → Option (V × V)) : List (Entry V) :=
  (allowed.flatMap (pairSlots basis)).reverse

theorem flatMap_pairSlots_length (basis : Pair → Option (V × V))
    (es : List Pair)
    (hcomplete : ∀ e ∈ es, ∃ u w, basis e = some (u,w)) :
    (es.flatMap (pairSlots basis)).length = 2 * es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := hcomplete e (by simp)
    have htail : ∀ f ∈ es, ∃ u w, basis f = some (u,w) := by
      intro f hf
      exact hcomplete f (by simp [hf])
    obtain ⟨u,w,hb⟩ := he
    simp [List.flatMap_cons, pairSlots, hb, ih htail]
    omega

theorem placed_length_of_complete (basis : Pair → Option (V × V))
    (hcomplete : ∀ e ∈ allowed, ∃ u w, basis e = some (u,w)) :
    (placed basis).length = 56 := by
  have hlen := flatMap_pairSlots_length basis allowed hcomplete
  unfold placed
  rw [List.length_reverse, hlen, allowed_length]

theorem placed_member_edge_allowed (basis : Pair → Option (V × V))
    (ex : Entry V) (h : ex ∈ placed basis) : ex.1 ∈ allowed := by
  unfold placed at h
  rw [List.mem_reverse] at h
  rcases List.mem_flatMap.mp h with ⟨e,he,hblock⟩
  cases hb : basis e with
  | none => simp [pairSlots, hb] at hblock
  | some vw =>
    obtain ⟨u,w⟩ := vw
    simp [pairSlots, hb] at hblock
    rcases hblock with h | h
    · cases h
      exact he
    · cases h
      exact he

noncomputable def typeSequence (K : Type*) [Field K] [Module K V] :
    List (Entry V) → List (Pair × TypeStep)
  | [] => []
  | (e,x) :: xs => (e, typeOf K xs e x) :: typeSequence K xs

omit [FiniteDimensional K V] in
theorem indicator_le_one (S : Submodule K V) (x : V) : indicator S x ≤ 1 := by
  classical
  unfold indicator
  split <;> omega

/-- A star has at most two slots per allowed pair. -/
theorem pairSlots_count (basis : Pair → Option (V × V)) (e f : Pair) :
    (pairSlots basis f).countP (fun ex => ex.1 = e) ≤
      2 * (if f = e then 1 else 0) := by
  by_cases h : f = e
  · subst e
    cases hb : basis f <;> simp [pairSlots, hb]
  · cases hb : basis f with
    | none => simp [pairSlots, hb]
    | some vw =>
      obtain ⟨u,w⟩ := vw
      simp [pairSlots, hb, h]

theorem flatMap_pairSlots_count (basis : Pair → Option (V × V))
    (es : List Pair) (e : Pair) :
    (es.flatMap (pairSlots basis)).countP (fun ex => ex.1 = e) ≤
      2 * es.countP (fun f => f = e) := by
  induction es with
  | nil => simp
  | cons f fs ih =>
    have hb := pairSlots_count basis e f
    have hf : (f :: fs).countP (fun z => z = e) =
        (if f = e then 1 else 0) + fs.countP (fun z => z = e) := by
      simp [List.countP_cons]
      omega
    simp only [List.flatMap_cons, List.countP_append]
    rw [hf]
    omega

theorem allowed_pair_count (e : Pair) :
    allowed.countP (fun f => f = e) ≤ 1 := by
  rcases e with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> decide

theorem placed_pair_slots (basis : Pair → Option (V × V)) (e : Pair) :
    (placed basis).countP (fun ex => ex.1 = e) ≤ 2 := by
  unfold placed
  rw [List.countP_reverse]
  have h := flatMap_pairSlots_count basis allowed e
  have ha := allowed_pair_count e
  omega

theorem pairSlots_touches_count (basis : Pair → Option (V × V)) (a : Point)
    (e : Pair) :
    (pairSlots basis e).countP (fun ex => touches a ex.1) ≤
      2 * (if touches a e then 1 else 0) := by
  cases hb : basis e with
  | none => simp [pairSlots, hb]
  | some vw =>
    obtain ⟨u,w⟩ := vw
    cases he : touches a e <;> simp [pairSlots, hb, he]

theorem flatMap_pairSlots_touches_count (basis : Pair → Option (V × V))
    (es : List Pair) (a : Point) :
    (es.flatMap (pairSlots basis)).countP (fun ex => touches a ex.1) ≤
      2 * es.countP (touches a) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have hb := pairSlots_touches_count basis a e
    have he : (e :: es).countP (touches a) =
        (if touches a e then 1 else 0) + es.countP (touches a) := by
      simp [List.countP_cons]
      omega
    simp only [List.flatMap_cons, List.countP_append]
    rw [he]
    omega

theorem placed_slots (basis : Pair → Option (V × V)) (a : Point) :
    (placed basis).countP (fun ex => touches a ex.1) ≤ 2 * degree a := by
  unfold placed degree
  rw [List.countP_reverse]
  have h := flatMap_pairSlots_touches_count basis allowed a
  exact h

theorem countP_eq_map_indicator {α : Type*} (p : α → Bool) (xs : List α) :
    xs.countP p = (xs.map fun x => if p x then 1 else 0).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
    omega

theorem finrank_prefix_le_slots (xs : List (Entry V)) (p : Pair → Bool) :
    finrank K (spanPrefix K p xs) ≤ xs.countP (fun ex => p ex.1) := by
  rw [finrank_prefix]
  induction xs with
  | nil => simp [growth]
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    have hb := indicator_le_one (spanPrefix K p xs) x
    cases h : p e <;> simp [growth, List.countP_cons, h] <;> omega

theorem local_cap (basis : Pair → Option (V × V)) (a : Point) :
    finrank K (spanPrefix K (touches a) (placed basis)) ≤ 2 * degree a :=
  (finrank_prefix_le_slots (placed basis) (touches a)).trans (placed_slots basis a)

theorem local_split_cap (basis : Pair → Option (V × V)) (a : Point)
    (later base : List (Entry V)) (e : Pair) (x : V)
    (hseq : later ++ (e,x) :: base = placed basis) (he : touches a e = true) :
    finrank K (spanPrefix K (touches a) base) + 1 +
        later.countP (fun ex => touches a ex.1) ≤ 2 * degree a := by
  have hslots := placed_slots basis a
  rw [← hseq] at hslots
  have hsplit : (later ++ (e,x) :: base).countP
      (fun ex => touches a ex.1) =
        later.countP (fun ex => touches a ex.1) + 1 +
          base.countP (fun ex => touches a ex.1) := by
    simp [List.countP_append, he]
    omega
  rw [hsplit] at hslots
  have hrank := finrank_prefix_le_slots (K := K) base (touches a)
  omega

end
end Sidorenko
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


