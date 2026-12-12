-- Prove2me | Definitions.hex_39.hex_22.Def_SidResidualBridge
-- name    : SidResidualBridge
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T16:11:05.843688+00:00
-- url     : https://prove2.me/theorems/3922b6aa-9531-5d56-bc3c-dc34f8927a56
-- title:
--   Sidorenko residual module ResidualBridge
-- statement:
--   Module `ResidualBridge` of the Sidorenko residual certificate (35-vertex example, rank budget and ordering), published as supporting definitions for the placed-residual theorems. Source mvp593/math sidorenko, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math sidorenko/Sidorenko/ResidualBridge.lean (Apache-2.0).

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Definitions.hex_fa.hex_71.Def_SidCertificate
import Definitions.hex_98.hex_94.Def_SidSequence

namespace Sidorenko

open Module

section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem sum_count_of_nodup_cover {α : Type*} [BEq α] [LawfulBEq α]
    (as bs : List α) (ha : as.Nodup) (hsub : ∀ a ∈ bs, a ∈ as) :
    (as.map fun a => bs.count a).sum = bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hb : b ∈ as := hsub b (by simp)
    have htail : ∀ a ∈ bs, a ∈ as := by
      intro a ha'
      exact hsub a (by simp [ha'])
    have hcount := List.count_eq_one_of_mem ha hb
    have hsym (a : α) : (b == a) = (a == b) := by
      apply Bool.eq_iff_iff.mpr
      constructor <;> intro h
      · exact beq_iff_eq.mpr (beq_iff_eq.mp h).symm
      · exact beq_iff_eq.mpr (beq_iff_eq.mp h).symm
    have hsum : (as.map fun a => (b :: bs).count a).sum =
        (as.map fun a => bs.count a).sum + as.count b := by
      simp only [List.count_eq_countP, List.countP_cons]
      rw [List.sum_map_add]
      have hindicator :
          (as.map fun a => if (b == a) = true then 1 else 0).sum =
            as.countP (fun a => a == b) := by
        rw [Sidorenko.countP_eq_map_indicator]
        congr 1
        apply List.map_congr_left
        intro a ha
        rw [hsym a]
      omega
    rw [hsum, ih htail, hcount]
    simp

/-- Number of allowed pairs for which the input contains a selected basis. -/
def placedActiveCount (basis : Pair → Option (V × V)) : Nat :=
  allowed.countP fun e => (basis e).isSome

theorem placed_length_eq_activeCount (basis : Pair → Option (V × V)) :
    (placed basis).length = 2 * placedActiveCount basis := by
  have hflat (es : List Pair) :
      (es.flatMap (pairSlots basis)).length =
        2 * es.countP (fun e => (basis e).isSome) := by
    induction es with
    | nil => simp
    | cons e es ih =>
      cases hb : basis e <;>
        simp [List.flatMap_cons, pairSlots, hb, List.countP_cons, ih, Nat.mul_add]
  unfold placedActiveCount placed
  rw [List.length_reverse, hflat]

/-- Number of both-type vector slots assigned to a particular active pair. -/
noncomputable def placedBothCount (basis : Pair → Option (V × V)) (e : Pair) : Nat :=
  (stepsAfter K [] (placed basis)).countP
    (fun s => s.edge == e && s.kind.bothBit == 1)

noncomputable def placedBothEdges (basis : Pair → Option (V × V)) : List Pair :=
  ((stepsAfter K [] (placed basis)).filter fun s => s.kind.bothBit == 1).map Step.edge

theorem placedBothCount_eq_edge_count (basis : Pair → Option (V × V)) (e : Pair) :
    placedBothCount (K := K) basis e = (placedBothEdges (K := K) basis).count e := by
  unfold placedBothCount placedBothEdges
  rw [List.count_eq_countP, List.countP_map, List.countP_filter]
  rfl

noncomputable def singleOutgoingAfter (K : Type*) [Field K] [Module K V]
    (base : List (Entry V)) : List (Entry V) → List (Entry V) → Nat
  | _, [] => 0
  | pref, (e,x) :: xs =>
      let t := termOf K e x (xs ++ base)
      (if t.step.kind.singleBit = 1 then
        ((stepsAfter K ((e,x) :: (xs ++ base)) pref).map (weight t.step)).sum else 0) +
        singleOutgoingAfter K base (pref ++ [(e,x)]) xs

noncomputable def singleChargeAfter (K : Type*) [Field K] [Module K V]
    (base : List (Entry V)) : List (Entry V) → List (Entry V) → Nat
  | _, [] => 0
  | pref, (e,x) :: xs =>
      let t := termOf K e x (xs ++ base)
      let outgoing := ((stepsAfter K ((e,x) :: (xs ++ base)) pref).map
        (weight t.step)).sum
      (if t.step.kind.singleBit = 1 then t.v₁ + t.v₂ + outgoing else 0) +
        singleChargeAfter K base (pref ++ [(e,x)]) xs

theorem singleOutgoingAfter_reverse_identity (base pref xs : List (Entry V)) :
    singleOutgoingAfter K base pref xs +
        singleReverseWeightTotal (stepsAfter K (xs ++ base) pref) =
      singleReverseWeightTotal (stepsAfter K base (pref ++ xs)) := by
  induction xs generalizing pref with
  | nil => simp [singleOutgoingAfter, stepsAfter_append]
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    let suffix := xs ++ base
    let t := termOf K e x suffix
    let prior := stepsAfter K ((e,x) :: suffix) pref
    let cur := t.step
    let tailPref := stepsAfter K suffix (pref ++ [(e,x)])
    let tailSteps := stepsAfter K base xs
    have htailPref : tailPref = prior ++ [cur] := by
      change stepsAfter K suffix (pref ++ [(e,x)]) = prior ++ [cur]
      rw [stepsAfter_append]
      simp [prior, cur, t, suffix, stepsAfter, termsAfter, List.append_assoc]
    have hfull : stepsAfter K base (pref ++ (e,x) :: xs) = prior ++ (cur :: tailSteps) := by
      rw [stepsAfter_append]
      simp [prior, cur, tailSteps, suffix, t, List.append_assoc, stepsAfter, termsAfter]
    have hout : (if cur.kind.singleBit = 1 then
        (prior.map (weight cur)).sum else 0) = singleCrossWeight prior [cur] := by
      cases hk : cur.kind <;> simp [singleCrossWeight, Kind.singleBit, hk]
    have hi := ih (pref := pref ++ [(e,x)])
    change singleOutgoingAfter K base (pref ++ [(e,x)]) xs +
      singleReverseWeightTotal tailPref =
      singleReverseWeightTotal (stepsAfter K base ((pref ++ [(e,x)]) ++ xs)) at hi
    rw [htailPref, List.append_assoc] at hi
    simp only [List.singleton_append] at hi
    rw [hfull] at hi
    rw [singleReverseWeightTotal_append] at hi
    simp [singleReverseWeightTotal] at hi
    simp only [singleOutgoingAfter]
    rw [show stepsAfter K ((e,x) :: xs ++ base) pref = prior by rfl, hfull]
    rw [hout]
    simp [singleCrossWeight] at hi ⊢
    omega

theorem singleChargeAfter_decomposition (base pref xs : List (Entry V)) :
    singleChargeAfter K base pref xs =
      ((termsAfter K base xs).map (fun t =>
        if t.step.kind.singleBit = 1 then t.v₁ + t.v₂ else 0)).sum +
      singleOutgoingAfter K base pref xs := by
  induction xs generalizing pref with
  | nil => simp [singleChargeAfter, singleOutgoingAfter, termsAfter]
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    have ht := ih (pref := pref ++ [(e,x)])
    simp only [singleChargeAfter, singleOutgoingAfter, termsAfter,
      List.map_cons, List.sum_cons]
    cases hk : (termOf K e x (xs ++ base)).step.kind <;>
      simp [Kind.singleBit, hk] at * <;> omega

/-- Separate earlier complete pairs from slots at the current pair. -/
private theorem earlier_slots_le (basis : Pair → Option (V × V)) (e : Pair) (x : V)
    (es : List Pair) (hnodup : es.Nodup) (earlier later : List (Entry V))
    (h : earlier ++ (e,x) :: later = es.flatMap (pairSlots basis)) :
    earlier.length ≤ 2 * es.idxOf e + earlier.countP (fun ex => ex.1 == e) := by
  induction es generalizing earlier later with
  | nil => simp at h
  | cons f es ih =>
    have hnodup' := List.nodup_cons.mp hnodup
    have tail_bound (pre : List (Entry V))
        (htail : pre ++ (e,x) :: later = es.flatMap (pairSlots basis)) :
        pre.length ≤ 2 * es.idxOf e + pre.countP (fun ex => ex.1 == e) ∧ f ≠ e := by
      refine ⟨ih hnodup'.2 pre later htail, ?_⟩
      intro heq
      subst f
      apply hnodup'.1
      have hm : (e,x) ∈ es.flatMap (pairSlots basis) := by
        rw [← htail]
        simp
      obtain ⟨g, hg, hslot⟩ := List.mem_flatMap.mp hm
      cases hb : basis g with
      | none => simp [pairSlots, hb] at hslot
      | some vw =>
        obtain ⟨u,w⟩ := vw
        simp [pairSlots, hb] at hslot
        rcases hslot with hslot | hslot <;> exact hslot.1.symm ▸ hg
    cases hb : basis f with
    | none =>
      have htail := tail_bound earlier (by simpa [pairSlots, hb] using h)
      rw [List.idxOf_cons_ne _ htail.2]
      omega
    | some vw =>
      obtain ⟨u,w⟩ := vw
      simp only [List.flatMap_cons, pairSlots, hb, List.cons_append, List.nil_append] at h
      cases earlier with
      | nil => simp
      | cons y earlier =>
        cases earlier with
        | nil =>
          have hy := (List.cons.inj h).1
          have he := (List.cons.inj (List.cons.inj h).2).1
          have hf : e = f := congrArg Prod.fst he
          subst f
          subst y
          simp
        | cons z pre =>
          have htail := tail_bound pre (List.cons.inj (List.cons.inj h).2).2
          rw [List.idxOf_cons_ne _ htail.2]
          simp [List.countP_cons]
          omega

private theorem earlier_slots_of_split (basis : Pair → Option (V × V))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis) :
    base.length ≤ 2 * allowed.idxOf e + base.countP (fun ex => ex.1 == e) := by
  have h := congrArg List.reverse hseq
  simp only [placed, List.reverse_reverse, List.reverse_append, List.reverse_cons] at h
  have hs := earlier_slots_le basis e x allowed allowed_nodup base.reverse later.reverse
    (by simpa only [List.append_assoc, List.singleton_append] using h)
  simpa using hs

private theorem split_own_counts (basis : Pair → Option (V × V))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis) :
    (stepsAfter K [] base).countP (fun s => s.edge == e) +
      (stepsAfter K ((e,x) :: base) later).countP (fun s => s.edge == e) + 1 ≤ 2 := by
  have heq (ctx xs : List (Entry V)) :
      (stepsAfter K ctx xs).countP (fun s => s.edge == e) =
        xs.countP (fun ex => ex.1 == e) := by
    simpa only [List.countP_map, Function.comp_def] using
      congrArg (List.countP (fun f => f == e)) (stepsAfter_edge_map (K := K) ctx xs)
  have h := placed_pair_slots basis e
  rw [← hseq] at h
  rw [heq, heq]
  simp only [Bool.beq_eq_decide_eq, List.countP_append, List.countP_cons,
    decide_true, ite_true] at h ⊢
  omega

/-- The rank of the unchanged endpoint at a single defect is bounded by
the position of its pair. This improves the highest-degree pairs at the
start of the placement order. -/
private theorem termOf_positional_single_budget (basis : Pair → Option (V × V))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis)
    (hk : (termOf K e x base).step.kind = .left ∨
      (termOf K e x base).step.kind = .right) :
    (termOf K e x base).v₁ + (termOf K e x base).v₂ +
      ((stepsAfter K ((e,x) :: base) later).map
        (weight (termOf K e x base).step)).sum ≤ 18 := by
  let ls := stepsAfter K ((e,x) :: base) later
  have hslots := earlier_slots_of_split basis e x base later hseq
  have hown := split_own_counts (K := K) basis e x base later hseq
  have heq : (stepsAfter K [] base).countP (fun s => s.edge == e) =
      base.countP (fun ex => ex.1 == e) := by
    simpa only [List.countP_map, Function.comp_def] using
      congrArg (List.countP (fun f => f == e)) (stepsAfter_edge_map (K := K) [] base)
  rw [heq] at hown
  have hlength : base.length ≤ precedingSlots e + 1 := by
    unfold precedingSlots
    omega
  have hrank (a : Point) : finrank K (spanPrefix K (touches a) base) ≤ precedingSlots e + 1 :=
    (finrank_prefix_le_slots (K := K) base (touches a)).trans
      (List.countP_le_length.trans hlength)
  have hleft : (termOf K e x base).v₁ ≤ precedingSlots e + 1 := hrank e.1
  have hright : (termOf K e x base).v₂ ≤ precedingSlots e + 1 := hrank e.2
  have hc := termOf_local_split_caps (K := K) basis e x base later hseq
  have he : e ∈ allowed := placed_member_edge_allowed basis (e,x) (by
    rw [← hseq]
    exact List.mem_append_right _ List.mem_cons_self)
  have ⟨hl, hr⟩ := single_positional_caps_of_mem he
  rcases hk with hk | hk
  · have hw := map_sum_le ls (weight (termOf K e x base).step)
      (fun s => incident e.1 s.edge) (fun s _ => left_weight_bound hk)
    have h₁ := hc.1
    have h₂ := hc.2
    dsimp only [ls] at hw ⊢
    omega
  · have hw := map_sum_le ls (weight (termOf K e x base).step)
      (fun s => incident e.2 s.edge) (fun s _ => right_weight_bound hk)
    have h₁ := hc.1
    have h₂ := hc.2
    dsimp only [ls] at hw ⊢
    omega

theorem singleChargeAfter_le (basis : Pair → Option (V × V))
    (base pref xs : List (Entry V))
    (hfull : pref ++ xs ++ base = placed basis) :
    singleChargeAfter K base pref xs ≤
      18 * ((termsAfter K base xs).map fun t => t.step.kind.singleBit).sum := by
  induction xs generalizing pref with
  | nil => simp [singleChargeAfter, termsAfter]
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    let suffix := xs ++ base
    let t := termOf K e x suffix
    let later := stepsAfter K ((e,x) :: suffix) pref
    have hcurr : pref ++ (e,x) :: suffix = placed basis := by
      simpa [suffix] using hfull
    have htail : (pref ++ [(e,x)]) ++ xs ++ base = placed basis := by
      simpa [List.append_assoc] using hfull
    have hhead :
        (if t.step.kind.singleBit = 1 then t.v₁ + t.v₂ +
          (later.map (weight t.step)).sum else 0) ≤ 18 * t.step.kind.singleBit := by
      cases hk : t.step.kind with
      | global => simp [Kind.singleBit, hk]
      | quiet => simp [Kind.singleBit, hk]
      | left =>
        have hb := termOf_positional_single_budget (K := K) basis e x suffix pref hcurr (Or.inl hk)
        simpa [t, later, Kind.singleBit, hk] using hb
      | right =>
        have hb := termOf_positional_single_budget (K := K) basis e x suffix pref hcurr (Or.inr hk)
        simpa [t, later, Kind.singleBit, hk] using hb
      | both => simp [Kind.singleBit, hk]
    have hrec := ih (pref := pref ++ [(e,x)]) htail
    simp only [singleChargeAfter, termsAfter, List.map_cons, List.sum_cons]
    simp only [t, later, suffix] at hhead
    omega

theorem placed_single_charge_reverse_identity (basis : Pair → Option (V × V)) :
    singleChargeAfter K [] [] (placed basis) =
      ((termsAfter K [] (placed basis)).map (fun t =>
        if t.step.kind.singleBit = 1 then t.v₁ + t.v₂ else 0)).sum +
        singleReverseWeightTotal (stepsAfter K [] (placed basis)) := by
  rw [singleChargeAfter_decomposition]
  have hout := singleOutgoingAfter_reverse_identity (K := K) [] [] (placed basis)
  have hnil : stepsAfter K (placed basis ++ []) [] = [] := by
    simp [stepsAfter, termsAfter]
  rw [hnil] at hout
  simpa [singleReverseWeightTotal] using hout

theorem placed_single_charge_bound (basis : Pair → Option (V × V)) :
    singleChargeAfter K [] [] (placed basis) ≤
      18 * ((stepsAfter K [] (placed basis)).map
        fun s => s.kind.singleBit).sum := by
  simpa [stepsAfter, List.map_map, Function.comp_def] using
    (singleChargeAfter_le (K := K) basis [] [] (placed basis) (by simp))

def bothEndpointLoad (e : Pair) (ss : List Step) : Nat :=
  (ss.map fun s => s.kind.bothBit *
    (incident e.1 s.edge + incident e.2 s.edge)).sum

theorem bothEndpointLoad_le (e : Pair) (ss : List Step) :
    bothEndpointLoad e ss ≤
      (ss.map fun s => incident e.1 s.edge).sum +
        (ss.map fun s => incident e.2 s.edge).sum := by
  unfold bothEndpointLoad
  have h := map_sum_le ss
    (fun s => s.kind.bothBit * (incident e.1 s.edge + incident e.2 s.edge))
    (fun s => incident e.1 s.edge + incident e.2 s.edge)
    (by
      intro s hs
      cases s.kind <;> simp [Kind.bothBit])
  rw [map_sum_add] at h
  exact h

noncomputable def bothOutgoingAfter (K : Type*) [Field K] [Module K V]
    (base : List (Entry V)) : List (Entry V) → List (Entry V) → Nat
  | _, [] => 0
  | pref, (e,x) :: xs =>
      let t := termOf K e x (xs ++ base)
      (if t.step.kind.bothBit = 1 then
        ((stepsAfter K ((e,x) :: (xs ++ base)) pref).map (weight t.step)).sum else 0) +
        bothOutgoingAfter K base (pref ++ [(e,x)]) xs

theorem bothOutgoingAfter_reverse_identity (base pref xs : List (Entry V)) :
    bothOutgoingAfter K base pref xs +
        bothReverseWeightTotal (stepsAfter K (xs ++ base) pref) =
      bothReverseWeightTotal (stepsAfter K base (pref ++ xs)) := by
  induction xs generalizing pref with
  | nil => simp [bothOutgoingAfter]
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    let suffix := xs ++ base
    let t := termOf K e x suffix
    let prior := stepsAfter K ((e,x) :: suffix) pref
    let cur := t.step
    let tailPref := stepsAfter K suffix (pref ++ [(e,x)])
    let tailSteps := stepsAfter K base xs
    have htailPref : tailPref = prior ++ [cur] := by
      change stepsAfter K suffix (pref ++ [(e,x)]) = prior ++ [cur]
      rw [stepsAfter_append]
      simp [prior, cur, t, suffix, stepsAfter, termsAfter]
    have hfull : stepsAfter K base (pref ++ (e,x) :: xs) = prior ++ (cur :: tailSteps) := by
      rw [stepsAfter_append]
      simp [prior, cur, tailSteps, suffix, t, stepsAfter, termsAfter]
    have hout : (if cur.kind.bothBit = 1 then
        (prior.map (weight cur)).sum else 0) = bothCrossWeight prior [cur] := by
      cases hk : cur.kind <;> simp [bothCrossWeight, Kind.bothBit, hk]
    have hi := ih (pref := pref ++ [(e,x)])
    change bothOutgoingAfter K base (pref ++ [(e,x)]) xs +
      bothReverseWeightTotal tailPref =
      bothReverseWeightTotal (stepsAfter K base ((pref ++ [(e,x)]) ++ xs)) at hi
    rw [htailPref, List.append_assoc] at hi
    simp only [List.singleton_append] at hi
    rw [hfull] at hi
    rw [bothReverseWeightTotal_append] at hi
    simp [bothReverseWeightTotal] at hi
    simp only [bothOutgoingAfter]
    rw [show stepsAfter K ((e,x) :: xs ++ base) pref = prior by rfl, hfull]
    rw [hout]
    simp [bothCrossWeight] at hi ⊢
    omega

/-- The exact own-pair bonuses contributed by both-type sources in `xs` to
eligible earlier partners in `pref`. -/
noncomputable def bothOwnOutgoingAfter (K : Type*) [Field K] [Module K V]
    (base pref xs : List (Entry V)) : Nat :=
  bothOwnReverseWeightTotal (stepsAfter K base xs) +
    bothOwnCrossWeight (stepsAfter K (xs ++ base) pref) (stepsAfter K base xs)

theorem bothOwnOutgoingAfter_reverse_identity (base pref xs : List (Entry V)) :
    bothOwnOutgoingAfter K base pref xs +
        bothOwnReverseWeightTotal (stepsAfter K (xs ++ base) pref) =
      bothOwnReverseWeightTotal (stepsAfter K base (pref ++ xs)) := by
  have hsplit := stepsAfter_append (K := K) base pref xs
  rw [hsplit, bothOwnReverseWeightTotal_append]
  simp [bothOwnOutgoingAfter]
  omega

noncomputable def bothOwnChargeAfter (K : Type*) [Field K] [Module K V]
    (base : List (Entry V)) : List (Entry V) → List (Entry V) → Nat
  | _, [] => 0
  | pref, (e,x) :: xs =>
      let t := termOf K e x (xs ++ base)
      (if t.step.kind.bothBit = 1 then
        ((stepsAfter K ((e,x) :: (xs ++ base)) pref).map
          (eligibleOwn t.step)).sum else 0) +
        bothOwnChargeAfter K base (pref ++ [(e,x)]) xs

theorem bothOwnChargeAfter_reverse_identity (base pref xs : List (Entry V)) :
    bothOwnChargeAfter K base pref xs +
        bothOwnReverseWeightTotal (stepsAfter K (xs ++ base) pref) =
      bothOwnReverseWeightTotal (stepsAfter K base (pref ++ xs)) := by
  induction xs generalizing pref with
  | nil => simp [bothOwnChargeAfter]
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    let suffix := xs ++ base
    let t := termOf K e x suffix
    let prior := stepsAfter K ((e,x) :: suffix) pref
    let cur := t.step
    let tailPref := stepsAfter K suffix (pref ++ [(e,x)])
    let tailSteps := stepsAfter K base xs
    have htailPref : tailPref = prior ++ [cur] := by
      change stepsAfter K suffix (pref ++ [(e,x)]) = prior ++ [cur]
      rw [stepsAfter_append]
      simp [prior, cur, t, suffix, stepsAfter, termsAfter]
    have hfull : stepsAfter K base (pref ++ (e,x) :: xs) = prior ++ (cur :: tailSteps) := by
      rw [stepsAfter_append]
      simp [prior, cur, tailSteps, suffix, t, stepsAfter, termsAfter]
    have hout : (if cur.kind.bothBit = 1 then
        (prior.map (eligibleOwn cur)).sum else 0) = bothOwnCrossWeight prior [cur] := by
      cases hk : cur.kind <;>
        simp [bothOwnCrossWeight, Kind.bothBit, eligibleOwn, hk]
    have hi := ih (pref := pref ++ [(e,x)])
    change bothOwnChargeAfter K base (pref ++ [(e,x)]) xs +
      bothOwnReverseWeightTotal tailPref =
      bothOwnReverseWeightTotal (stepsAfter K base ((pref ++ [(e,x)]) ++ xs)) at hi
    rw [htailPref, List.append_assoc] at hi
    simp only [List.singleton_append] at hi
    rw [hfull] at hi
    rw [bothOwnReverseWeightTotal_append] at hi
    simp [bothOwnReverseWeightTotal] at hi
    simp only [bothOwnChargeAfter]
    rw [show stepsAfter K ((e,x) :: xs ++ base) pref = prior by rfl, hfull]
    rw [hout]
    simp [bothOwnCrossWeight] at hi ⊢
    omega

noncomputable def bothChargeAfter (K : Type*) [Field K] [Module K V]
    (base : List (Entry V)) : List (Entry V) → List (Entry V) → Nat
  | _, [] => 0
  | pref, (e,x) :: xs =>
      let t := termOf K e x (xs ++ base)
      let outgoing := ((stepsAfter K ((e,x) :: (xs ++ base)) pref).map
        (weight t.step)).sum
      (if t.step.kind.bothBit = 1 then t.w + t.v₁ + t.v₂ + outgoing else 0) +
        bothChargeAfter K base (pref ++ [(e,x)]) xs

theorem bothChargeAfter_decomposition (base pref xs : List (Entry V)) :
    bothChargeAfter K base pref xs =
      ((termsAfter K base xs).map (fun t =>
        if t.step.kind.bothBit = 1 then t.w + t.v₁ + t.v₂ else 0)).sum +
      bothOutgoingAfter K base pref xs := by
  induction xs generalizing pref with
  | nil => simp [bothChargeAfter, bothOutgoingAfter, termsAfter]
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    have ht := ih (pref := pref ++ [(e,x)])
    simp only [bothChargeAfter, bothOutgoingAfter, termsAfter,
      List.map_cons, List.sum_cons]
    cases hk : (termOf K e x (xs ++ base)).step.kind <;>
      simp [Kind.bothBit, hk] at * <;> omega

theorem placed_both_own_outgoing_eq_reverse (basis : Pair → Option (V × V)) :
    bothOwnOutgoingAfter K [] [] (placed basis) =
      bothOwnReverseWeightTotal (stepsAfter K [] (placed basis)) := by
  unfold bothOwnOutgoingAfter
  have htarget : stepsAfter K (placed basis ++ []) ([] : List (Entry V)) = [] := by
    simp [stepsAfter, termsAfter]
  rw [htarget]
  simp [bothOwnCrossWeight]

theorem placed_both_charge_reverse_identity (basis : Pair → Option (V × V)) :
    bothChargeAfter K [] [] (placed basis) =
      ((termsAfter K [] (placed basis)).map (fun t =>
        if t.step.kind.bothBit = 1 then t.w + t.v₁ + t.v₂ else 0)).sum +
        bothReverseWeightTotal (stepsAfter K [] (placed basis)) := by
  rw [bothChargeAfter_decomposition]
  have hout := bothOutgoingAfter_reverse_identity (K := K) [] [] (placed basis)
  have hnil : stepsAfter K (placed basis ++ []) [] = [] := by
    simp [stepsAfter, termsAfter]
  rw [hnil] at hout
  simpa [bothReverseWeightTotal] using hout

private theorem defectResidual_eq_class_contributions (ts : List Term) :
    (ts.map Term.defectResidual).sum =
      (ts.map (fun t => if t.step.kind.singleBit = 1 then t.v₁ + t.v₂ else 0)).sum +
      (ts.map (fun t => if t.step.kind.bothBit = 1 then t.w + t.v₁ + t.v₂ else 0)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have hone : Term.defectResidual t =
        (if t.step.kind.singleBit = 1 then t.v₁ + t.v₂ else 0) +
          (if t.step.kind.bothBit = 1 then t.w + t.v₁ + t.v₂ else 0) := by
      cases hk : t.step.kind <;>
        simp [Term.defectResidual, Kind.singleBit, Kind.bothBit, hk]
    simp only [List.map_cons, List.sum_cons]
    rw [hone, ih]
    omega

theorem placed_centered_residual_le_charges (basis : Pair → Option (V × V)) :
    -2 * (placedActiveCount basis : Int) +
        ((termsAfter K [] (placed basis)).map Term.residual).sum ≤
      -(placedActiveCount basis : Int) -
        (placedDefectPairCount (K := K) basis : Int) +
        (singleChargeAfter K [] [] (placed basis) : Int) +
        (bothChargeAfter K [] [] (placed basis) : Int) := by
  have hs := placed_single_charge_reverse_identity (K := K) basis
  have hb := placed_both_charge_reverse_identity (K := K) basis
  have hd := defectResidual_eq_class_contributions
    (termsAfter K [] (placed basis))
  have hparts := placed_residual_le_activeTypedReverseParts (K := K) basis
  have hchargesNat :
      singleReverseWeightTotal (stepsAfter K [] (placed basis)) +
        bothReverseWeightTotal (stepsAfter K [] (placed basis)) +
        ((termsAfter K [] (placed basis)).map Term.defectResidual).sum =
      singleChargeAfter K [] [] (placed basis) + bothChargeAfter K [] [] (placed basis) := by
    rw [hs, hb, hd]
    omega
  have hcharges :
      (singleReverseWeightTotal (stepsAfter K [] (placed basis)) : Int) +
        (bothReverseWeightTotal (stepsAfter K [] (placed basis)) : Int) +
        (((termsAfter K [] (placed basis)).map Term.defectResidual).sum : Int) =
      (singleChargeAfter K [] [] (placed basis) : Int) +
        (bothChargeAfter K [] [] (placed basis) : Int) := by
    exact_mod_cast hchargesNat
  have hglobal := globalReverseWeightTotal_placed_add_defectPairCount_le_activeCount
    (K := K) basis
  have hglobal' :
      (globalReverseWeightTotal (stepsAfter K [] (placed basis)) : Int) +
        (placedDefectPairCount (K := K) basis : Int) ≤
        (placedActiveCount basis : Int) := by
    exact_mod_cast hglobal
  have hA : (placedActiveCount basis : Int) =
      (allowed.countP fun e => (basis e).isSome : Int) := rfl
  linarith

def bothPairCrossWeight (targets sources : List Step) : Nat :=
  (sources.map fun source => source.kind.bothBit *
    (targets.map fun target => target.kind.bothBit *
      (incident source.edge.1 target.edge + incident source.edge.2 target.edge)).sum).sum

private theorem sum_bothBit_mul_const (xs : List Step) (c : Nat) :
    (xs.map fun s => s.kind.bothBit * c).sum =
      xs.countP (fun s => s.kind.bothBit == 1) * c := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    cases hk : s.kind <;> simp [Kind.bothBit, hk, Nat.add_mul] <;> omega

theorem bothPairCrossWeight_eq_counts (e f : Pair)
    (targets sources : List Step)
    (htarget : ∀ s ∈ targets, s.edge = e)
    (hsource : ∀ s ∈ sources, s.edge = f) :
    bothPairCrossWeight targets sources =
      targets.countP (fun s => s.kind.bothBit == 1) *
        sources.countP (fun s => s.kind.bothBit == 1) *
          (incident f.1 e + incident f.2 e) := by
  have htargets (source : Step) (hs : source ∈ sources) :
      (targets.map fun target => target.kind.bothBit *
        (incident source.edge.1 target.edge + incident source.edge.2 target.edge)).sum =
      targets.countP (fun s => s.kind.bothBit == 1) *
        (incident f.1 e + incident f.2 e) := by
    calc
      _ = (targets.map fun target => target.kind.bothBit *
          (incident source.edge.1 e + incident source.edge.2 e)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro target ht
        rw [htarget target ht, hsource source hs]
      _ = _ := by
        rw [hsource source hs]
        exact sum_bothBit_mul_const targets _
  unfold bothPairCrossWeight
  calc
    _ = (sources.map fun source => source.kind.bothBit *
        (targets.countP (fun s => s.kind.bothBit == 1) *
          (incident f.1 e + incident f.2 e))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro source hs
      rw [htargets source hs]
    _ = _ := by
      rw [sum_bothBit_mul_const]
      ring

def bothPairReverseWeightTotal : List Step → Nat
  | [] => 0
  | target :: sources => bothPairCrossWeight [target] sources +
      bothPairReverseWeightTotal sources

theorem bothPairReverseWeightTotal_eq_twice_doubleBlock (e : Pair)
    (block : List Step) (hlen : block.length ≤ 2)
    (hedge : ∀ s ∈ block, s.edge = e) :
    bothPairReverseWeightTotal block = 2 * bothDoubleBlock block := by
  cases block with
  | nil => simp [bothPairReverseWeightTotal, bothDoubleBlock]
  | cons s rest =>
    cases rest with
    | nil => simp [bothPairReverseWeightTotal, bothPairCrossWeight, bothDoubleBlock]
    | cons t tail =>
      have htail : tail = [] := by
        cases tail with
        | nil => rfl
        | cons u us => simp at hlen
      subst tail
      have hst : s.edge = t.edge :=
        (hedge s (by simp)).trans (hedge t (by simp)).symm
      cases hs : s.kind <;> cases ht : t.kind <;>
        simp [bothPairReverseWeightTotal, bothPairCrossWeight, bothDoubleBlock,
          Kind.bothBit, hs, ht, hst, incident, touches]

def bothPairBlockCrossTotal : List (List Step) → Nat
  | [] => 0
  | block :: blocks => bothPairCrossWeight block blocks.flatten +
      bothPairBlockCrossTotal blocks

def pairStepBlockBothCounts (blocks : List (List Step)) : List Nat :=
  blocks.map fun block => block.countP (fun s => s.kind.bothBit == 1)

theorem contextualPairStepBlocks_bothCounts_eq_edgeCounts
    (basis : Pair → Option (V × V)) {es : List Pair} (base : List (Entry V))
    (hnodup : es.Nodup) :
    pairStepBlockBothCounts (contextualPairStepBlocks (K := K) basis es base) =
      es.map fun e => (stepsAfter K base (reversePairEntries basis es)).countP
        (fun s => s.edge == e && s.kind.bothBit == 1) := by
  induction es generalizing base with
  | nil => simp [pairStepBlockBothCounts, contextualPairStepBlocks,
      reversePairEntries, stepsAfter]
  | cons e es ih =>
    have htailNodup : es.Nodup := (List.nodup_cons.mp hnodup).2
    have hih := ih base htailNodup
    have hsteps :
        stepsAfter K base (reversePairEntries basis (e :: es)) =
          stepsAfter K (reversePairEntries basis es ++ base)
            ((pairSlots basis e).reverse) ++
          stepsAfter K base (reversePairEntries basis es) := by
      simp only [reversePairEntries, List.flatMap_cons]
      rw [stepsAfter_append]
    have halign := contextualPairStepBlocks_edge_aligned
      (K := K) basis (e :: es) base
    cases halign with
    | cons hblock htailAlign =>
      simp only [pairStepBlockBothCounts, contextualPairStepBlocks,
        List.map_cons]
      simp only [List.cons.injEq]
      constructor
      · rw [hsteps, List.countP_append]
        have hhead :
            (stepsAfter K (reversePairEntries basis es ++ base)
              ((pairSlots basis e).reverse)).countP
                (fun s => s.edge == e && s.kind.bothBit == 1) =
              (stepsAfter K (reversePairEntries basis es ++ base)
                ((pairSlots basis e).reverse)).countP
                  (fun s => s.kind.bothBit == 1) := by
          apply List.countP_congr
          intro s hs
          simp [hblock s hs]
        have htail :
            (stepsAfter K base (reversePairEntries basis es)).countP
              (fun s => s.edge == e && s.kind.bothBit == 1) = 0 := by
          apply List.countP_eq_zero.mpr
          intro s hs hp
          have hm : s.edge ∈
              (stepsAfter K base (reversePairEntries basis es)).map Step.edge :=
            List.mem_map.mpr ⟨s, hs, rfl⟩
          rw [stepsAfter_edge_map] at hm
          rcases List.mem_map.mp hm with ⟨ex, hex, hedge⟩
          have hexes := reversePairEntries_edges_mem basis hex
          have hnot : e ∉ es := (List.nodup_cons.mp hnodup).1
          have heq : s.edge = e := by
            have hp' : s.edge = e ∧ s.kind.bothBit = 1 := by simpa using hp
            exact hp'.1
          have hexEq : ex.1 = e := hedge.trans heq
          exact hnot (by simpa [hexEq] using hexes)
        rw [hhead, htail, Nat.add_zero]
      · calc
          (contextualPairStepBlocks (K := K) basis es base).map
              (fun block => block.countP (fun s => s.kind.bothBit == 1)) =
              es.map fun f =>
                (stepsAfter K base (reversePairEntries basis es)).countP
                  (fun s => s.edge == f && s.kind.bothBit == 1) := hih
          _ = es.map fun f =>
                (stepsAfter K base (reversePairEntries basis (e :: es))).countP
                  (fun s => s.edge == f && s.kind.bothBit == 1) := by
            apply List.map_congr_left
            intro f hf
            rw [hsteps, List.countP_append]
            have hzero :
                (stepsAfter K (reversePairEntries basis es ++ base)
                  ((pairSlots basis e).reverse)).countP
                    (fun s => s.edge == f && s.kind.bothBit == 1) = 0 := by
              apply List.countP_eq_zero.mpr
              intro s hs hp
              have hfe : f ≠ e := by
                intro hfe
                exact (List.nodup_cons.mp hnodup).1 (hfe.symm ▸ hf)
              have he : s.edge = e := hblock s hs
              have hp' : s.edge = f ∧ s.kind.bothBit = 1 := by simpa using hp
              exact hfe (hp'.1.symm.trans he)
            rw [hzero, Nat.zero_add]

theorem doubleMultiplicityCount_pairStepBlockBothCounts
    {blocks : List (List Step)} (h : PairStepBlocks blocks) :
    doubleMultiplicityCount (pairStepBlockBothCounts blocks) = bothDoubleBlocks blocks := by
  induction h with
  | nil => simp [doubleMultiplicityCount, pairStepBlockBothCounts, bothDoubleBlocks]
  | @cons e block blocks hlen hedge hdisj htail ih =>
    simp only [pairStepBlockBothCounts, doubleMultiplicityCount,
      bothDoubleBlocks, List.map_cons, List.sum_cons, List.countP_cons]
    rw [bothDoubleBlock_eq_two_both_count block hlen]
    simp only [beq_iff_eq]
    have hi :
        List.countP (fun m => m == 2)
          (blocks.map fun block => block.countP (fun s => s.kind.bothBit == 1)) =
          (blocks.map bothDoubleBlock).sum := by
      simpa [pairStepBlockBothCounts, doubleMultiplicityCount, bothDoubleBlocks] using ih
    rw [hi]
    omega

theorem bothPairCrossWeight_sources_append (targets sources₁ sources₂ : List Step) :
    bothPairCrossWeight targets (sources₁ ++ sources₂) =
      bothPairCrossWeight targets sources₁ + bothPairCrossWeight targets sources₂ := by
  unfold bothPairCrossWeight
  simp only [List.map_append, List.sum_append]

theorem bothPairCrossWeight_flatten_eq_initialInteraction
    {es : List Pair} {blocks : List (List Step)}
    (halign : List.Forall₂ (fun e block => ∀ s ∈ block, s.edge = e) es blocks)
    (e : Pair) (targets : List Step)
    (htarget : ∀ s ∈ targets, s.edge = e) :
    bothPairCrossWeight targets blocks.flatten =
      profileInitialInteraction (bump (fun _ => 0) e
        (targets.countP (fun s => s.kind.bothBit == 1)))
        es (pairStepBlockBothCounts blocks) := by
  induction halign with
  | nil => simp [bothPairCrossWeight, profileInitialInteraction,
      pairStepBlockBothCounts]
  | @cons f block es blocks hblock htail ih =>
    rw [List.flatten_cons, bothPairCrossWeight_sources_append]
    have hcross := bothPairCrossWeight_eq_counts e f targets block htarget hblock
    have hfirst :
        targets.countP (fun s => s.kind.bothBit == 1) *
          block.countP (fun s => s.kind.bothBit == 1) *
          (incident f.1 e + incident f.2 e) =
        block.countP (fun s => s.kind.bothBit == 1) *
          (bump (fun _ => 0) e
            (targets.countP (fun s => s.kind.bothBit == 1)) f.1 +
           bump (fun _ => 0) e
            (targets.countP (fun s => s.kind.bothBit == 1)) f.2) := by
      by_cases h1 : touches f.1 e <;> by_cases h2 : touches f.2 e <;>
        simp [bump, incident, h1, h2] <;> ring
    rw [hcross, hfirst, ih]
    simp [profileInitialInteraction, pairStepBlockBothCounts]

theorem bothPairBlockCrossTotal_eq_profilePenalty
    {es : List Pair} {blocks : List (List Step)}
    (halign : List.Forall₂ (fun e block => ∀ s ∈ block, s.edge = e) es blocks) :
    bothPairBlockCrossTotal blocks =
      profileEndpointLoadPenalty (fun _ => 0) es (pairStepBlockBothCounts blocks) := by
  induction halign with
  | nil => simp [bothPairBlockCrossTotal, profileEndpointLoadPenalty,
      pairStepBlockBothCounts]
  | @cons e block es blocks hblock htail ih =>
    simp only [bothPairBlockCrossTotal, pairStepBlockBothCounts, List.map_cons]
    have hcross := bothPairCrossWeight_flatten_eq_initialInteraction
      htail e block hblock
    rw [hcross, ih]
    simp only [profileEndpointLoadPenalty, Nat.zero_add, Nat.mul_zero]
    have hpen := profileEndpointLoadPenalty_eq_zero_add_initial
      (bump (fun _ => 0) e
        (block.countP (fun s => s.kind.bothBit == 1))) es
      (blocks.map fun b => b.countP (fun s => s.kind.bothBit == 1))
    rw [hpen]
    simp only [pairStepBlockBothCounts]
    omega

theorem bothPairCrossWeight_append (targets₁ targets₂ sources : List Step) :
    bothPairCrossWeight (targets₁ ++ targets₂) sources =
      bothPairCrossWeight targets₁ sources + bothPairCrossWeight targets₂ sources := by
  unfold bothPairCrossWeight
  simp only [List.map_append, List.sum_append, Nat.mul_add]
  rw [map_sum_add]

theorem bothPairReverseWeightTotal_append (targets sources : List Step) :
    bothPairReverseWeightTotal (targets ++ sources) =
      bothPairReverseWeightTotal targets + bothPairReverseWeightTotal sources +
        bothPairCrossWeight targets sources := by
  induction targets with
  | nil => simp [bothPairReverseWeightTotal, bothPairCrossWeight]
  | cons target targets ih =>
    change bothPairCrossWeight [target] (targets ++ sources) +
      bothPairReverseWeightTotal (targets ++ sources) = _
    rw [ih]
    have hx : bothPairCrossWeight [target] (targets ++ sources) =
        bothPairCrossWeight [target] targets + bothPairCrossWeight [target] sources := by
      simp [bothPairCrossWeight, List.map_append, List.sum_append, Nat.mul_add]
    have hy : bothPairCrossWeight (target :: targets) sources =
        bothPairCrossWeight [target] sources + bothPairCrossWeight targets sources := by
      unfold bothPairCrossWeight
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      rw [map_sum_add]
      simp
    rw [hx, hy]
    simp only [bothPairReverseWeightTotal]
    omega

theorem bothPairReverseWeightTotal_pairBlocks_exact {blocks : List (List Step)}
    (h : PairStepBlocks blocks) :
    bothPairReverseWeightTotal blocks.flatten =
      2 * bothDoubleBlocks blocks + bothPairBlockCrossTotal blocks := by
  induction h with
  | nil => simp [bothPairReverseWeightTotal, bothDoubleBlocks, bothPairBlockCrossTotal]
  | @cons e block blocks hlen hedge hdisj htail ih =>
    rw [List.flatten_cons, bothPairReverseWeightTotal_append]
    have hlocal := bothPairReverseWeightTotal_eq_twice_doubleBlock e block hlen hedge
    rw [hlocal, ih]
    simp only [bothDoubleBlocks, List.map_cons, List.sum_cons,
      bothPairBlockCrossTotal]
    omega

noncomputable def bothLoadAfter (K : Type*) [Field K] [Module K V]
    (base : List (Entry V)) : List (Entry V) → List (Entry V) → Nat
  | _, [] => 0
  | pref, (e,x) :: xs =>
      let t := termOf K e x (xs ++ base)
      (if t.step.kind.bothBit = 1 then
        bothEndpointLoad e (stepsAfter K ((e,x) :: (xs ++ base)) pref) else 0) +
        bothLoadAfter K base (pref ++ [(e,x)]) xs

theorem bothLoadAfter_reverse_identity (base pref xs : List (Entry V)) :
    bothLoadAfter K base pref xs +
        bothPairReverseWeightTotal (stepsAfter K (xs ++ base) pref) =
      bothPairReverseWeightTotal (stepsAfter K base (pref ++ xs)) := by
  induction xs generalizing pref with
  | nil => simp [bothLoadAfter]
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    let suffix := xs ++ base
    let t := termOf K e x suffix
    let prior := stepsAfter K ((e,x) :: suffix) pref
    let cur := t.step
    let tailPref := stepsAfter K suffix (pref ++ [(e,x)])
    let tailSteps := stepsAfter K base xs
    have htailPref : tailPref = prior ++ [cur] := by
      change stepsAfter K suffix (pref ++ [(e,x)]) = prior ++ [cur]
      rw [stepsAfter_append]
      simp [prior, cur, t, suffix, stepsAfter, termsAfter]
    have hfull : stepsAfter K base (pref ++ (e,x) :: xs) = prior ++ (cur :: tailSteps) := by
      rw [stepsAfter_append]
      simp [prior, cur, tailSteps, suffix, t, stepsAfter, termsAfter]
    have hcurEdge : cur.edge = e := by simp [cur, t, termOf]
    have hout : (if cur.kind.bothBit = 1 then bothEndpointLoad e prior else 0) =
        bothPairCrossWeight prior [cur] := by
      cases hk : cur.kind <;>
        simp [bothEndpointLoad, bothPairCrossWeight, Kind.bothBit, hk, hcurEdge]
    have hi := ih (pref := pref ++ [(e,x)])
    change bothLoadAfter K base (pref ++ [(e,x)]) xs +
      bothPairReverseWeightTotal tailPref =
      bothPairReverseWeightTotal (stepsAfter K base ((pref ++ [(e,x)]) ++ xs)) at hi
    rw [htailPref, List.append_assoc] at hi
    simp only [List.singleton_append] at hi
    rw [hfull] at hi
    rw [bothPairReverseWeightTotal_append] at hi
    simp [bothPairReverseWeightTotal] at hi
    simp only [bothLoadAfter]
    rw [show stepsAfter K ((e,x) :: xs ++ base) pref = prior by rfl, hfull]
    rw [hout]
    simp [bothPairCrossWeight] at hi ⊢
    omega

noncomputable def bothValueAfter (K : Type*) [Field K] [Module K V]
    (edgeValue : Pair → Nat) (base : List (Entry V)) : List (Entry V) → Nat
  | [] => 0
  | (e,x) :: xs =>
      let t := termOf K e x (xs ++ base)
      (if t.step.kind.bothBit = 1 then edgeValue e else 0) +
        bothValueAfter K edgeValue base xs

noncomputable def bothCountAfter (K : Type*) [Field K] [Module K V]
    (base : List (Entry V)) : List (Entry V) → Nat
  | [] => 0
  | (e,x) :: xs =>
      (termOf K e x (xs ++ base)).step.kind.bothBit + bothCountAfter K base xs

theorem bothCountAfter_eq_terms (base xs : List (Entry V)) :
    bothCountAfter K base xs =
      ((termsAfter K base xs).map fun t => t.step.kind.bothBit).sum := by
  induction xs with
  | nil => simp [bothCountAfter, termsAfter]
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    simp [bothCountAfter, termsAfter, ih]

theorem bothValueAfter_eq_terms (edgeValue : Pair → Nat) (base xs : List (Entry V)) :
    bothValueAfter K edgeValue base xs =
      ((termsAfter K base xs).map fun t =>
        if t.step.kind.bothBit = 1 then edgeValue t.step.edge else 0).sum := by
  induction xs with
  | nil => simp [bothValueAfter, termsAfter]
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    simp only [bothValueAfter, termsAfter, ih, List.map_cons, List.sum_cons,
      termOf, Step.edge]
    rfl

/-- The both-type multiplicities extracted from the actual placed sequence
form a valid profile for the certified all-pairs search. -/
theorem placed_profile (basis : Pair → Option (V × V)) :
    Profile searchOrder (searchOrder.map (placedBothCount (K := K) basis)) := by
  induction searchOrder with
  | nil => exact Profile.nil
  | cons e es ih =>
    simpa [placedBothCount] using
      (Profile.cons (e := e) (es := es)
        (m := placedBothCount (K := K) basis e)
        (ms := es.map (placedBothCount (K := K) basis))
        (by
          have h2 := placed_both_edge_count_le_two (K := K) (V := V) basis e
          rw [placedBothCount]
          convert h2 using 2
          ext s
          by_cases h : s.edge = e <;> by_cases hb : s.kind.bothBit = 1 <;> simp [h, hb, beq_iff_eq]) ih)

theorem placed_profile_sum (basis : Pair → Option (V × V)) :
    (searchOrder.map (placedBothCount (K := K) basis)).sum =
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.bothBit).sum := by
  let edges := placedBothEdges (K := K) basis
  have hedges : ∀ e ∈ edges, e ∈ allowed := by
    intro e he
    rcases List.mem_map.mp he with ⟨s, hs, rfl⟩
    have hs' : s ∈ stepsAfter K [] (placed basis) := (List.mem_filter.mp hs).1
    have hm : s.edge ∈ (placed basis).map Prod.fst := by
      rw [← stepsAfter_edge_map (K := K) [] (placed basis)]
      exact List.mem_map.mpr ⟨s, hs', rfl⟩
    rcases List.mem_map.mp hm with ⟨ex, hex, hxe⟩
    rw [← hxe]
    exact placed_member_edge_allowed basis ex hex
  have hcount : (allowed.map fun e => edges.count e).sum = edges.length :=
    sum_count_of_nodup_cover allowed edges allowed_nodup hedges
  have hperm := searchOrder_perm.map (fun e => edges.count e)
  have hprofile :
      (searchOrder.map (placedBothCount (K := K) basis)).sum =
        (searchOrder.map fun e => edges.count e).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    exact placedBothCount_eq_edge_count (K := K) basis e
  have hboth : edges.length =
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.bothBit).sum := by
    have hfilter :
        (stepsAfter K [] (placed basis)).countP
          (fun s => s.kind.bothBit == 1) =
        ((stepsAfter K [] (placed basis)).filter
          (fun s => s.kind.bothBit == 1)).length :=
      List.countP_eq_length_filter
    have hindicator := Sidorenko.countP_eq_map_indicator
      (fun s : Step => s.kind.bothBit == 1) (stepsAfter K [] (placed basis))
    have hbit (k : Kind) : (if k.bothBit == 1 then 1 else 0) = k.bothBit := by
      cases k <;> rfl
    have hsum : ((stepsAfter K [] (placed basis)).map fun s =>
        if s.kind.bothBit == 1 then 1 else 0).sum =
        ((stepsAfter K [] (placed basis)).map fun s => s.kind.bothBit).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro s hs
      exact hbit s.kind
    unfold edges placedBothEdges
    simp only [List.length_map]
    rw [← hfilter, ← hsum, ← hindicator]
  rw [hprofile, hperm.sum_eq, hcount, hboth]

theorem placed_type_count_identity (basis : Pair → Option (V × V)) :
    finrank K (spanPrefix K allPairs (placed basis)) +
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.quietBit).sum +
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
      (searchOrder.map (placedBothCount (K := K) basis)).sum =
        2 * placedActiveCount basis := by
  calc
    _ = finrank K (spanPrefix K allPairs (placed basis)) +
        ((stepsAfter K [] (placed basis)).map fun s => s.kind.quietBit).sum +
        ((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
        ((stepsAfter K [] (placed basis)).map fun s => s.kind.bothBit).sum := by
          rw [placed_profile_sum (K := K) basis]
    _ = (placed basis).length := placed_kind_rank_identity_length (K := K) basis
    _ = 2 * placedActiveCount basis := placed_length_eq_activeCount basis

theorem placed_rank_quiet_count_formula (basis : Pair → Option (V × V)) :
    finrank K (spanPrefix K allPairs (placed basis)) +
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.quietBit).sum =
        2 * placedActiveCount basis -
          (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
            (searchOrder.map (placedBothCount (K := K) basis)).sum) := by
  have h := placed_type_count_identity (K := K) basis
  omega

theorem termOf_both_active_charge (basis : Pair → Option (V × V))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis)
    (hk : (termOf K e x base).step.kind = .both) :
    (termOf K e x base).w + (termOf K e x base).v₁ +
      (termOf K e x base).v₂ +
      ((stepsAfter K ((e,x) :: base) later).map
        (weight (termOf K e x base).step)).sum ≤
      value e + (2 * placedActiveCount basis -
        (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
          (searchOrder.map (placedBothCount (K := K) basis)).sum)) + 1 := by
  have hr := termOf_both_reverse_bound (K := K) basis e x base later hseq hk
  rw [hseq] at hr
  have hc := termOf_local_split_caps (K := K) basis e x base later hseq
  have hlocal : (termOf K e x base).v₁ + (termOf K e x base).v₂ ≤ value e := by
    unfold value
    omega
  have hcharge :
      (termOf K e x base).w + (termOf K e x base).v₁ +
        (termOf K e x base).v₂ +
        ((stepsAfter K ((e,x) :: base) later).map
          (weight (termOf K e x base).step)).sum ≤
        value e + finrank K (spanPrefix K allPairs (placed basis)) +
          ((stepsAfter K ((e,x) :: base) later).map
            (fun s => s.kind.quietBit)).sum + 1 := by
    omega
  let rest := (e,x) :: base
  let laterSteps := stepsAfter K rest later
  have hsplit : stepsAfter K [] (placed basis) =
      laterSteps ++ stepsAfter K [] rest := by
    dsimp [laterSteps, rest]
    rw [← hseq]
    simpa [List.append_nil] using
      (stepsAfter_append (K := K) ([] : List (Entry V)) later ((e,x) :: base))
  have hquiet : (laterSteps.map fun s => s.kind.quietBit).sum ≤
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.quietBit).sum := by
    rw [hsplit, List.map_append, List.sum_append]
    omega
  have hcharge' :
      (termOf K e x base).w + (termOf K e x base).v₁ +
        (termOf K e x base).v₂ +
          (laterSteps.map (weight (termOf K e x base).step)).sum ≤
        value e + finrank K (spanPrefix K allPairs (placed basis)) +
          (laterSteps.map (fun s => s.kind.quietBit)).sum + 1 := by
    simpa [laterSteps, rest] using hcharge
  have htarget :
      value e + finrank K (spanPrefix K allPairs (placed basis)) +
          (laterSteps.map (fun s => s.kind.quietBit)).sum + 1 ≤
        value e + (2 * placedActiveCount basis -
          (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
            (searchOrder.map (placedBothCount (K := K) basis)).sum)) + 1 := by
    have hformula := placed_rank_quiet_count_formula (K := K) basis
    omega
  exact Nat.le_trans hcharge' htarget

theorem termOf_both_reverse_local_load_charge_exact (basis : Pair → Option (V × V))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis)
    (hk : (termOf K e x base).step.kind = .both) :
    (termOf K e x base).w + (termOf K e x base).v₁ +
      (termOf K e x base).v₂ +
      ((stepsAfter K ((e,x) :: base) later).map
        (weight (termOf K e x base).step)).sum +
      bothEndpointLoad e (stepsAfter K ((e,x) :: base) later) ≤
      value e + finrank K (spanPrefix K allPairs (placed basis)) +
        ((stepsAfter K ((e,x) :: base) later).map
          (fun s => s.kind.quietBit)).sum +
        ((stepsAfter K ((e,x) :: base) later).map
          (eligibleOwn (termOf K e x base).step)).sum := by
  have hr := termOf_both_reverse_bound_exact (K := K) basis e x base later hseq hk
  rw [hseq] at hr
  have hc := termOf_local_split_caps (K := K) basis e x base later hseq
  have hl := bothEndpointLoad_le e (stepsAfter K ((e,x) :: base) later)
  have hload : (termOf K e x base).v₁ + (termOf K e x base).v₂ +
      bothEndpointLoad e (stepsAfter K ((e,x) :: base) later) ≤ value e := by
    unfold value
    omega
  omega

theorem termOf_both_local_load_cap (basis : Pair → Option (V × V))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis)
    (hk : (termOf K e x base).step.kind = .both) :
    (termOf K e x base).v₁ + (termOf K e x base).v₂ +
      bothEndpointLoad e (stepsAfter K ((e,x) :: base) later) ≤ value e := by
  have hc := termOf_local_split_caps (K := K) basis e x base later hseq
  have hl := bothEndpointLoad_le e (stepsAfter K ((e,x) :: base) later)
  unfold value
  omega

/-- The rank of the prefix plus its double-defect slots fits in its length. -/
private theorem prefix_rank_add_both_le_length (base : List (Entry V)) :
    finrank K (spanPrefix K allPairs base) +
      ((stepsAfter K [] base).map fun s => s.kind.bothBit).sum ≤ base.length := by
  have hr := finrank_stepsAfter_global (K := K) [] base
  have hc := stepsAfter_kind_counts_partition (K := K) [] base
  have hzero : finrank K (spanPrefix K allPairs ([] : List (Entry V))) = 0 := by
    exact Nat.eq_zero_of_le_zero (finrank_prefix_le_slots (K := K) [] allPairs)
  rw [show (base ++ ([] : List (Entry V))) = base from List.append_nil _, hzero, zero_add] at hr
  omega

private theorem split_both_count (basis : Pair → Option (V × V))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis)
    (hk : (termOf K e x base).step.kind = .both) :
    placedBothCount (K := K) basis e =
      (stepsAfter K [] base).countP (fun s => s.edge == e && s.kind.bothBit == 1) +
      (stepsAfter K ((e,x) :: base) later).countP (fun s => s.edge == e && s.kind.bothBit == 1) + 1 := by
  unfold placedBothCount
  rw [← hseq, stepsAfter_append]
  simp [stepsAfter, termsAfter, List.countP_append, List.countP_cons, hk,
    show (termOf K e x base).step.edge = e from rfl, Kind.bothBit]
  omega

private theorem own_counts (e : Pair) (ss : List Step) :
    ss.countP (fun s => s.edge == e && s.kind.bothBit == 1) +
      ss.countP (fun s => s.edge == e && !(s.kind.bothBit == 1)) =
      ss.countP (fun s => s.edge == e) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases hs : s.edge == e <;> cases hk : s.kind.bothBit == 1 <;>
      simp [List.countP_cons, hs, hk] at ⊢ <;> omega

private theorem both_count_le_sum (e : Pair) (ss : List Step) :
    ss.countP (fun s => s.edge == e && s.kind.bothBit == 1) ≤
      (ss.map fun s => s.kind.bothBit).sum := by
  rw [countP_eq_map_indicator]
  apply map_sum_le
  intro s _
  by_cases he : s.edge = e <;> cases hs : s.kind <;> simp [he, hs, Kind.bothBit]

private noncomputable def placedSingleBothCredit (basis : Pair → Option (V × V)) (e : Pair) : Nat :=
  if placedBothCount (K := K) basis e = 1 then 1 else 0

/-- The two slots of one pair share an allowance of one only when exactly one
is a double defect. Two double defects on that pair do not increase prefix rank. -/
private theorem double_placement_caps (basis : Pair → Option (V × V))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis)
    (hk : (termOf K e x base).step.kind = .both) :
    (termOf K e x base).w ≤ 2 * allowed.idxOf e + placedSingleBothCredit (K := K) basis e ∧
      ((stepsAfter K ((e,x) :: base) later).map
        (eligibleOwn (termOf K e x base).step)).sum ≤ placedSingleBothCredit (K := K) basis e := by
  let pre := stepsAfter K [] base
  let post := stepsAfter K ((e,x) :: base) later
  have hel (ctx xs : List (Entry V)) :
      (stepsAfter K ctx xs).countP (fun s => s.edge == e) =
        xs.countP (fun ex => ex.1 == e) := by
    simpa only [List.countP_map, Function.comp_def] using
      congrArg (List.countP (fun f => f == e)) (stepsAfter_edge_map (K := K) ctx xs)
  have hs := earlier_slots_of_split basis e x base later hseq
  have hr := prefix_rank_add_both_le_length (K := K) base
  have hpre := own_counts e pre
  have hpost := own_counts e post
  have hsum := both_count_le_sum e pre
  have hall := split_own_counts (K := K) basis e x base later hseq
  have hb := split_both_count (K := K) basis e x base later hseq hk
  have hown : (post.map (eligibleOwn (termOf K e x base).step)).sum ≤
      post.countP (fun s => s.edge == e && !(s.kind.bothBit == 1)) := by
    rw [countP_eq_map_indicator]
    apply map_sum_le
    intro s _
    change (if s.kind.nondef then own e s.edge else 0) ≤ _
    have h : own e s.edge = if s.edge == e then 1 else 0 := by
      by_cases he : s.edge = e
      · simp only [own, he, ite_true, beq_self_eq_true]
      · have hne : e ≠ s.edge := Ne.symm he
        simp only [own, hne, ite_false, beq_eq_false_iff_ne.mpr he, Bool.false_eq_true]
    rw [h]
    cases hkind : s.kind <;> cases he : s.edge == e <;>
      simp [Kind.nondef, Kind.bothBit, hkind, he]
  change (termOf K e x base).w + (pre.map fun s => s.kind.bothBit).sum ≤ base.length at hr
  rw [← hel [] base] at hs
  change base.length ≤ 2 * allowed.idxOf e + pre.countP (fun s => s.edge == e) at hs
  change pre.countP (fun s => s.edge == e) + post.countP (fun s => s.edge == e) + 1 ≤ 2 at hall
  change placedBothCount (K := K) basis e =
    pre.countP (fun s => s.edge == e && s.kind.bothBit == 1) +
      post.countP (fun s => s.edge == e && s.kind.bothBit == 1) + 1 at hb
  change _ ∧ (post.map _).sum ≤ _
  unfold placedSingleBothCredit
  split <;> constructor <;> omega

/-- Strengthened placement cap: prefix rank also absorbs both-slots on other
pairs in the base prefix. -/
private theorem double_placement_capsP (basis : Pair → Option (V × V))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis)
    (hk : (termOf K e x base).step.kind = .both) :
    (termOf K e x base).w +
      ((stepsAfter K [] base).countP
        (fun s => s.kind.bothBit == 1 && !(s.edge == e))) ≤
      2 * allowed.idxOf e + placedSingleBothCredit (K := K) basis e ∧
      ((stepsAfter K ((e,x) :: base) later).map
        (eligibleOwn (termOf K e x base).step)).sum ≤ placedSingleBothCredit (K := K) basis e := by
  let pre := stepsAfter K [] base
  let post := stepsAfter K ((e,x) :: base) later
  have hel (ctx xs : List (Entry V)) :
      (stepsAfter K ctx xs).countP (fun s => s.edge == e) =
        xs.countP (fun ex => ex.1 == e) := by
    simpa only [List.countP_map, Function.comp_def] using
      congrArg (List.countP (fun f => f == e)) (stepsAfter_edge_map (K := K) ctx xs)
  have hs := earlier_slots_of_split basis e x base later hseq
  have hr := prefix_rank_add_both_le_length (K := K) base
  have hpre := own_counts e pre
  have hpost := own_counts e post
  have hsum := both_count_le_sum e pre
  have hall := split_own_counts (K := K) basis e x base later hseq
  have hb := split_both_count (K := K) basis e x base later hseq hk
  have hsplitboth : (pre.map fun s => s.kind.bothBit).sum =
      pre.countP (fun s => s.kind.bothBit == 1 && s.edge == e) +
      pre.countP (fun s => s.kind.bothBit == 1 && !(s.edge == e)) := by
    have h1 : (pre.map fun s => s.kind.bothBit).sum =
        pre.countP (fun s => s.kind.bothBit == 1) := by
      rw [countP_eq_map_indicator]
      apply congrArg List.sum
      apply List.map_congr_left
      intro s _
      cases s.kind <;> simp [Kind.bothBit]
    rw [h1]
    have key : ∀ (l : List Step) (p : Step → Bool),
        l.countP p + l.countP (fun s => !p s) = l.length := by
      intro l p
      induction l with
      | nil => rfl
      | cons s ss ih => cases hp : p s <;> simp [List.countP_cons, hp] at * <;> omega
    have h2 := key (pre.filter (fun s => s.kind.bothBit == 1)) (fun s => s.edge == e)
    have hlen : (pre.filter (fun s => s.kind.bothBit == 1)).length =
        pre.countP (fun s => s.kind.bothBit == 1) := by
      rw [List.countP_eq_length_filter]
    have hA : (pre.filter (fun s => s.kind.bothBit == 1)).countP (fun s => s.edge == e) =
        pre.countP (fun s => s.kind.bothBit == 1 && s.edge == e) := by
      rw [List.countP_filter]
      apply List.countP_congr
      intro s _
      simp [Bool.and_comm]
    have hB : (pre.filter (fun s => s.kind.bothBit == 1)).countP (fun s => !(s.edge == e)) =
        pre.countP (fun s => s.kind.bothBit == 1 && !(s.edge == e)) := by
      rw [List.countP_filter]
      apply List.countP_congr
      intro s _
      simp [Bool.and_comm]
    omega
  have hown : (post.map (eligibleOwn (termOf K e x base).step)).sum ≤
      post.countP (fun s => s.edge == e && !(s.kind.bothBit == 1)) := by
    rw [countP_eq_map_indicator]
    apply map_sum_le
    intro s _
    change (if s.kind.nondef then own e s.edge else 0) ≤ _
    have h : own e s.edge = if s.edge == e then 1 else 0 := by
      by_cases he : s.edge = e
      · simp only [own, he, ite_true, beq_self_eq_true]
      · have hne : e ≠ s.edge := Ne.symm he
        simp only [own, hne, ite_false, beq_eq_false_iff_ne.mpr he, Bool.false_eq_true]
    rw [h]
    cases hkind : s.kind <;> cases he : s.edge == e <;>
      simp [Kind.nondef, Kind.bothBit, hkind, he]
  change (termOf K e x base).w + (pre.map fun s => s.kind.bothBit).sum ≤ base.length at hr
  rw [← hel [] base] at hs
  change base.length ≤ 2 * allowed.idxOf e + pre.countP (fun s => s.edge == e) at hs
  change pre.countP (fun s => s.edge == e) + post.countP (fun s => s.edge == e) + 1 ≤ 2 at hall
  change placedBothCount (K := K) basis e =
    pre.countP (fun s => s.edge == e && s.kind.bothBit == 1) +
      post.countP (fun s => s.edge == e && s.kind.bothBit == 1) + 1 at hb
  rw [hsplitboth] at hr
  have hpart : pre.countP (fun s => s.kind.bothBit == 1 && s.edge == e) =
      pre.countP (fun s => s.edge == e && s.kind.bothBit == 1) := by
    apply List.countP_congr
    intro s _
    simp [Bool.and_comm]
  rw [hpart] at hr
  have hpart2 : pre.countP (fun s => s.kind.bothBit == 1 && !(s.edge == e)) =
      (stepsAfter K [] base).countP (fun s => s.kind.bothBit == 1 && !(s.edge == e)) := rfl
  rw [hpart2] at hr
  change _ ∧ (post.map _).sum ≤ _
  unfold placedSingleBothCredit
  split <;> constructor <;> omega

/-- A later slot can contribute its endpoint weight through the outgoing sum
or through the double-defect load. -/
private theorem both_weight_add_endpointLoad_le (y : Step) (hy : y.kind = .both)
    (ss : List Step) :
    (ss.map (weight y)).sum + bothEndpointLoad y.edge ss ≤
      (ss.map fun s => incident y.edge.1 s.edge).sum +
        (ss.map fun s => incident y.edge.2 s.edge).sum := by
  induction ss with
  | nil => simp [bothEndpointLoad]
  | cons s ss ih =>
    have hslot : weight y s +
        s.kind.bothBit * (incident y.edge.1 s.edge + incident y.edge.2 s.edge) ≤
        incident y.edge.1 s.edge + incident y.edge.2 s.edge := by
      cases hs : s.kind <;> simp [weight, hy, hs, Kind.nondef, Kind.bothBit]
    rw [show bothEndpointLoad y.edge (s :: ss) =
      s.kind.bothBit * (incident y.edge.1 s.edge + incident y.edge.2 s.edge) +
        bothEndpointLoad y.edge ss by rfl]
    simp only [List.map_cons, List.sum_cons]
    omega

theorem termOf_both_active_load_charge_exact (basis : Pair → Option (V × V))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis)
    (hk : (termOf K e x base).step.kind = .both) :
    (termOf K e x base).w + (termOf K e x base).v₁ +
      (termOf K e x base).v₂ +
      ((stepsAfter K ((e,x) :: base) later).map
        (weight (termOf K e x base).step)).sum +
      bothEndpointLoad e (stepsAfter K ((e,x) :: base) later) ≤
      value e + (2 * placedActiveCount basis -
        (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
          (searchOrder.map (placedBothCount (K := K) basis)).sum)) +
      ((stepsAfter K ((e,x) :: base) later).map
        (eligibleOwn (termOf K e x base).step)).sum := by
  have hcharge := termOf_both_reverse_local_load_charge_exact
    (K := K) basis e x base later hseq hk
  let rest := (e,x) :: base
  let laterSteps := stepsAfter K rest later
  have hsplit : stepsAfter K [] (placed basis) =
      laterSteps ++ stepsAfter K [] rest := by
    dsimp [laterSteps, rest]
    rw [← hseq]
    simpa [List.append_nil] using
      (stepsAfter_append (K := K) ([] : List (Entry V)) later ((e,x) :: base))
  have hquiet : (laterSteps.map fun s => s.kind.quietBit).sum ≤
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.quietBit).sum := by
    rw [hsplit, List.map_append, List.sum_append]
    omega
  have hcharge' :
      (termOf K e x base).w + (termOf K e x base).v₁ +
        (termOf K e x base).v₂ +
        (laterSteps.map (weight (termOf K e x base).step)).sum +
        bothEndpointLoad e laterSteps ≤
        value e + finrank K (spanPrefix K allPairs (placed basis)) +
          (laterSteps.map (fun s => s.kind.quietBit)).sum +
          (laterSteps.map (eligibleOwn (termOf K e x base).step)).sum := by
    simpa [laterSteps, rest] using hcharge
  have htarget :
      value e + finrank K (spanPrefix K allPairs (placed basis)) +
          (laterSteps.map (fun s => s.kind.quietBit)).sum +
          (laterSteps.map (eligibleOwn (termOf K e x base).step)).sum ≤
        value e + (2 * placedActiveCount basis -
          (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
            (searchOrder.map (placedBothCount (K := K) basis)).sum)) +
          (laterSteps.map (eligibleOwn (termOf K e x base).step)).sum := by
    have hformula := placed_rank_quiet_count_formula (K := K) basis
    omega
  exact Nat.le_trans hcharge' htarget

noncomputable def placedNondefSlots (basis : Pair → Option (V × V)) : Nat :=
  2 * placedActiveCount basis -
    (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
      (searchOrder.map (placedBothCount (K := K) basis)).sum)

noncomputable def placedChargeValue (basis : Pair → Option (V × V))
    (usePosition : Bool) : Pair → Nat :=
  if usePosition then positionalValue (placedNondefSlots (K := K) basis) else value

set_option maxHeartbeats 6000000 in
private theorem termOf_both_charge_with_position (basis : Pair → Option (V × V))
    (usePosition : Bool) (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis)
    (hk : (termOf K e x base).step.kind = .both) :
    (termOf K e x base).w + (termOf K e x base).v₁ +
      (termOf K e x base).v₂ +
      ((stepsAfter K ((e,x) :: base) later).map
        (weight (termOf K e x base).step)).sum +
      bothEndpointLoad e (stepsAfter K ((e,x) :: base) later) ≤
      placedChargeValue (K := K) basis usePosition e +
        placedNondefSlots (K := K) basis +
        placedSingleBothCredit (K := K) basis e := by
  have hold := termOf_both_active_load_charge_exact (K := K) basis e x base later hseq hk
  change _ ≤ value e + placedNondefSlots (K := K) basis + _ at hold
  have hlocal := termOf_local_split_caps (K := K) basis e x base later hseq
  have hload := both_weight_add_endpointLoad_le (termOf K e x base).step hk
    (stepsAfter K ((e,x) :: base) later)
  change _ + bothEndpointLoad e (stepsAfter K ((e,x) :: base) later) ≤
      ((stepsAfter K ((e,x) :: base) later).map fun s => incident e.1 s.edge).sum +
        ((stepsAfter K ((e,x) :: base) later).map fun s => incident e.2 s.edge).sum at hload
  have hcaps := double_placement_caps (K := K) basis e x base later hseq hk
  have hw := hcaps.1
  have hcap : (termOf K e x base).w + (termOf K e x base).v₁ +
      (termOf K e x base).v₂ +
      ((stepsAfter K ((e,x) :: base) later).map
        (weight (termOf K e x base).step)).sum +
      bothEndpointLoad e (stepsAfter K ((e,x) :: base) later) ≤
      value e + precedingSlots e + placedSingleBothCredit (K := K) basis e := by
    unfold value precedingSlots
    omega
  exact le_positionalValue_add usePosition (placedNondefSlots (K := K) basis) e _ _
    (hold.trans (Nat.add_le_add_left hcaps.2 _)) hcap

private theorem termOf_both_charge_with_positionP (basis : Pair → Option (V × V))
    (e : Pair) (x : V) (base later : List (Entry V))
    (p : Nat)
    (hp : ((stepsAfter K [] base).countP
      (fun s => s.kind.bothBit == 1 && !(s.edge == e))) = p)
    (hseq : later ++ (e,x) :: base = placed basis)
    (hk : (termOf K e x base).step.kind = .both) :
    (termOf K e x base).w + (termOf K e x base).v₁ +
      (termOf K e x base).v₂ +
      ((stepsAfter K ((e,x) :: base) later).map
        (weight (termOf K e x base).step)).sum +
      bothEndpointLoad e (stepsAfter K ((e,x) :: base) later) ≤
      combinedValue (placedNondefSlots (K := K) basis) p e +
        placedNondefSlots (K := K) basis +
        placedSingleBothCredit (K := K) basis e := by
  have hold := termOf_both_active_load_charge_exact (K := K) basis e x base later hseq hk
  change _ ≤ value e + placedNondefSlots (K := K) basis + _ at hold
  have hlocal := termOf_local_split_caps (K := K) basis e x base later hseq
  have hload := both_weight_add_endpointLoad_le (termOf K e x base).step hk
    (stepsAfter K ((e,x) :: base) later)
  change _ + bothEndpointLoad e (stepsAfter K ((e,x) :: base) later) ≤
      ((stepsAfter K ((e,x) :: base) later).map fun s => incident e.1 s.edge).sum +
        ((stepsAfter K ((e,x) :: base) later).map fun s => incident e.2 s.edge).sum at hload
  have hcaps := double_placement_capsP (K := K) basis e x base later hseq hk
  have hwP := hcaps.1
  rw [hp] at hwP
  have hcap : (termOf K e x base).w + (termOf K e x base).v₁ +
      (termOf K e x base).v₂ +
      ((stepsAfter K ((e,x) :: base) later).map
        (weight (termOf K e x base).step)).sum +
      bothEndpointLoad e (stepsAfter K ((e,x) :: base) later) + p ≤
      value e + precedingSlots e + placedSingleBothCredit (K := K) basis e := by
    unfold value precedingSlots
    omega
  exact le_combinedValue_add (placedNondefSlots (K := K) basis) p e _ _
    (hold.trans (Nat.add_le_add_left hcaps.2 _)) hcap

theorem termOf_both_active_load_charge (basis : Pair → Option (V × V))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis)
    (hk : (termOf K e x base).step.kind = .both) :
    (termOf K e x base).w + (termOf K e x base).v₁ +
      (termOf K e x base).v₂ +
      ((stepsAfter K ((e,x) :: base) later).map
        (weight (termOf K e x base).step)).sum +
      bothEndpointLoad e (stepsAfter K ((e,x) :: base) later) ≤
      value e + (2 * placedActiveCount basis -
        (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
          (searchOrder.map (placedBothCount (K := K) basis)).sum)) + 1 := by
  have he := termOf_both_active_load_charge_exact
    (K := K) basis e x base later hseq hk
  have ho := termOf_eligibleOwn_bound (K := K) basis e x base later hseq
  omega

theorem termOf_both_active_residual_charge (basis : Pair → Option (V × V))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis)
    (hk : (termOf K e x base).step.kind = .both) :
    Term.residual (termOf K e x base) +
      (((stepsAfter K ((e,x) :: base) later).map
        (weight (termOf K e x base).step)).sum : Int) ≤
      (value e + (2 * placedActiveCount basis -
        (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
          (searchOrder.map (placedBothCount (K := K) basis)).sum)) + 1 : Nat) := by
  have h := termOf_both_active_charge (K := K) basis e x base later hseq hk
  have hres : Term.residual (termOf K e x base) =
      ((termOf K e x base).w + (termOf K e x base).v₁ +
        (termOf K e x base).v₂ : Nat) := by
    simp [Term.residual, hk]
  rw [hres]
  exact_mod_cast h

theorem bothChargeAfter_le (basis : Pair → Option (V × V))
    (base pref xs : List (Entry V))
    (hfull : pref ++ xs ++ base = placed basis) :
    bothChargeAfter K base pref xs ≤
      bothValueAfter K value base xs + bothCountAfter K base xs *
        (2 * placedActiveCount basis -
          (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
            (searchOrder.map (placedBothCount (K := K) basis)).sum) + 1) := by
  induction xs generalizing pref with
  | nil => simp [bothChargeAfter, bothValueAfter, bothCountAfter]
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    let suffix := xs ++ base
    have hcurr : pref ++ (e,x) :: suffix = placed basis := by
      simpa [suffix] using hfull
    have htail : (pref ++ [(e,x)]) ++ xs ++ base = placed basis := by
      simpa [List.append_assoc] using hfull
    have hrec := ih (pref := pref ++ [(e,x)]) htail
    cases hk : (termOf K e x suffix).step.kind with
    | global =>
      simpa [bothChargeAfter, bothValueAfter, bothCountAfter,
        suffix, Kind.bothBit, hk] using hrec
    | quiet =>
      simpa [bothChargeAfter, bothValueAfter, bothCountAfter,
        suffix, Kind.bothBit, hk] using hrec
    | left =>
      simpa [bothChargeAfter, bothValueAfter, bothCountAfter,
        suffix, Kind.bothBit, hk] using hrec
    | right =>
      simpa [bothChargeAfter, bothValueAfter, bothCountAfter,
        suffix, Kind.bothBit, hk] using hrec
    | both =>
      have hb := termOf_both_active_charge (K := K) basis e x suffix pref hcurr hk
      simp only [suffix] at hb
      simp only [bothChargeAfter, bothValueAfter, bothCountAfter,
        suffix, Kind.bothBit, hk, if_true]
      rw [Nat.add_mul]
      omega

/-- Combined value over a placed suffix: at an entry on pair `e`, the
cumulated count `p` is the number of both-steps later in the suffix on
pairs other than `e`. On the full placed list this is exactly the count
of boths on pairs preceding `e` in `allowed` order (the Certificate
cumulation), since within-pair slots are excluded. -/
noncomputable def bothValueSuffix (K : Type*) [Field K] [Module K V]
    (q : Nat) (base : List (Entry V)) : List (Entry V) → Nat
  | [] => 0
  | (e,x) :: xs =>
      (if (termOf K e x (xs ++ base)).step.kind.bothBit = 1 then
        combinedValue q
          ((stepsAfter K [] (xs ++ base)).countP
            (fun s => s.kind.bothBit == 1 && !(s.edge == e))) e
      else 0) +
        bothValueSuffix K q base xs

theorem bothChargeAfter_load_le_exact (basis : Pair → Option (V × V))
    (usePosition : Bool) (base pref xs : List (Entry V))
    (hfull : pref ++ xs ++ base = placed basis) :
    bothChargeAfter K base pref xs + bothLoadAfter K base pref xs ≤
      bothValueAfter K (placedChargeValue (K := K) basis usePosition) base xs + bothCountAfter K base xs *
        (2 * placedActiveCount basis -
          (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
            (searchOrder.map (placedBothCount (K := K) basis)).sum)) +
      bothValueAfter K (placedSingleBothCredit (K := K) basis) base xs := by
  induction xs generalizing pref with
  | nil => simp [bothChargeAfter, bothLoadAfter, bothValueAfter, bothCountAfter]
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    let suffix := xs ++ base
    have hcurr : pref ++ (e,x) :: suffix = placed basis := by
      simpa [suffix] using hfull
    have htail : (pref ++ [(e,x)]) ++ xs ++ base = placed basis := by
      simpa [List.append_assoc] using hfull
    have hrec := ih (pref := pref ++ [(e,x)]) htail
    cases hk : (termOf K e x suffix).step.kind with
    | global =>
      simpa [bothChargeAfter, bothLoadAfter, bothValueAfter, bothCountAfter,
        suffix, Kind.bothBit, hk] using hrec
    | quiet =>
      simpa [bothChargeAfter, bothLoadAfter, bothValueAfter, bothCountAfter,
        suffix, Kind.bothBit, hk] using hrec
    | left =>
      simpa [bothChargeAfter, bothLoadAfter, bothValueAfter, bothCountAfter,
        suffix, Kind.bothBit, hk] using hrec
    | right =>
      simpa [bothChargeAfter, bothLoadAfter, bothValueAfter, bothCountAfter,
        suffix, Kind.bothBit, hk] using hrec
    | both =>
      have hb := termOf_both_charge_with_position (K := K) basis usePosition e x suffix pref hcurr hk
      simp only [suffix, placedNondefSlots] at hb
      simp only [bothChargeAfter, bothLoadAfter, bothValueAfter, bothCountAfter,
        suffix, Kind.bothBit, hk, if_true]
      rw [Nat.add_mul]
      omega


theorem bothChargeAfter_load_le_exactP (basis : Pair → Option (V × V))
    (base pref xs : List (Entry V))
    (hfull : pref ++ xs ++ base = placed basis) :
    bothChargeAfter K base pref xs + bothLoadAfter K base pref xs ≤
      bothValueSuffix K (placedNondefSlots (K := K) basis) base xs +
        bothCountAfter K base xs *
          (2 * placedActiveCount basis -
            (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
              (searchOrder.map (placedBothCount (K := K) basis)).sum)) +
        bothValueAfter K (placedSingleBothCredit (K := K) basis) base xs := by
  induction xs generalizing pref with
  | nil => simp [bothChargeAfter, bothLoadAfter, bothValueSuffix, bothCountAfter]
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    let suffix := xs ++ base
    have hcurr : pref ++ (e,x) :: suffix = placed basis := by
      simpa [suffix] using hfull
    have htail : (pref ++ [(e,x)]) ++ xs ++ base = placed basis := by
      simpa [List.append_assoc] using hfull
    have hrec := ih (pref := pref ++ [(e,x)]) htail
    cases hk : (termOf K e x suffix).step.kind with
    | global =>
      simpa [bothChargeAfter, bothLoadAfter, bothValueSuffix, bothValueAfter, bothCountAfter,
        suffix, Kind.bothBit, hk] using hrec
    | quiet =>
      simpa [bothChargeAfter, bothLoadAfter, bothValueSuffix, bothValueAfter, bothCountAfter,
        suffix, Kind.bothBit, hk] using hrec
    | left =>
      simpa [bothChargeAfter, bothLoadAfter, bothValueSuffix, bothValueAfter, bothCountAfter,
        suffix, Kind.bothBit, hk] using hrec
    | right =>
      simpa [bothChargeAfter, bothLoadAfter, bothValueSuffix, bothValueAfter, bothCountAfter,
        suffix, Kind.bothBit, hk] using hrec
    | both =>
      have hp : ((stepsAfter K [] suffix).countP
          (fun s => s.kind.bothBit == 1 && !(s.edge == e))) =
        (stepsAfter K [] (xs ++ base)).countP
          (fun s => s.kind.bothBit == 1 && !(s.edge == e)) := rfl
      have hb := termOf_both_charge_with_positionP (K := K) basis e x suffix pref
        ((stepsAfter K [] (xs ++ base)).countP
          (fun s => s.kind.bothBit == 1 && !(s.edge == e))) hp hcurr hk
      simp only [suffix] at hb
      have hbit : (termOf K e x suffix).step.kind.bothBit = 1 := by simp [Kind.bothBit, hk]
      simp only [bothChargeAfter, bothLoadAfter, bothValueSuffix, bothValueAfter, bothCountAfter,
        suffix, hbit, if_true]
      rw [Nat.add_mul]
      rw [show (2 * placedActiveCount basis -
          (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
            (searchOrder.map (placedBothCount (K := K) basis)).sum)) =
        placedNondefSlots (K := K) basis from rfl] at hrec ⊢
      simp only [one_mul] at hrec ⊢
      omega

theorem placed_both_value_eq_edges (basis : Pair → Option (V × V))
    (edgeValue : Pair → Nat) :
    bothValueAfter K edgeValue [] (placed basis) =
      ((placedBothEdges (K := K) basis).map edgeValue).sum := by
  rw [bothValueAfter_eq_terms (K := K) edgeValue [] (placed basis)]
  unfold placedBothEdges
  have hfilter (ts : List Term) :
      (ts.map fun t => if t.step.kind.bothBit = 1 then edgeValue t.step.edge else 0).sum =
        ((ts.filter fun t => t.step.kind.bothBit == 1).map
          (fun t => edgeValue t.step.edge)).sum := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      by_cases hb : t.step.kind.bothBit = 1 <;> simp [hb, ih]
  simpa [stepsAfter, List.map_map, Function.comp_def, List.filter_map] using
    hfilter (termsAfter K [] (placed basis))

theorem bothValueSuffix_append (Kx : Type*) [Field Kx] [Module Kx V]
    (q : Nat) (base xs ys : List (Entry V)) :
    bothValueSuffix Kx q base (xs ++ ys) =
      bothValueSuffix Kx q (ys ++ base) xs +
        bothValueSuffix Kx q base ys := by
  induction xs generalizing base with
  | nil => simp [bothValueSuffix]
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    show (if (termOf Kx e x ((xs ++ ys) ++ base)).step.kind.bothBit = 1 then
        combinedValue q
          ((stepsAfter Kx [] ((xs ++ ys) ++ base)).countP
            (fun s => s.kind.bothBit == 1 && !(s.edge == e))) e
      else 0) + bothValueSuffix Kx q base (xs ++ ys) =
      (if (termOf Kx e x (xs ++ (ys ++ base))).step.kind.bothBit = 1 then
        combinedValue q
          ((stepsAfter Kx [] (xs ++ (ys ++ base))).countP
            (fun s => s.kind.bothBit == 1 && !(s.edge == e))) e
      else 0) + bothValueSuffix Kx q (ys ++ base) xs +
        bothValueSuffix Kx q base ys
    rw [ih]
    have h1 : (xs ++ ys) ++ base = xs ++ (ys ++ base) := List.append_assoc xs ys base
    rw [h1, Nat.add_assoc]

/-- Gross sum peeling from the head of a reversed pair list: the head pair
`e` (allowed-last) is charged at cumulation `p₀ +` (boths of the tail),
the tail recursion keeps the same `p₀`. -/
def grossAuxFrom (q p₀ : Nat) (cnt : Pair → Nat) : List Pair → Int
  | [] => 0
  | e :: es => (cnt e : Int) * combinedValue q (p₀ + (es.map cnt).sum) e +
      grossAuxFrom q p₀ cnt es

theorem grossAuxFrom_append (q p₀ : Nat) (cnt : Pair → Nat) (l₁ l₂ : List Pair) :
    grossAuxFrom q p₀ cnt (l₁ ++ l₂) =
      grossAuxFrom q (p₀ + (l₂.map cnt).sum) cnt l₁ + grossAuxFrom q p₀ cnt l₂ := by
  induction l₁ generalizing p₀ with
  | nil => simp [grossAuxFrom]
  | cons e es ih =>
    simp only [List.cons_append, grossAuxFrom, List.map_append, List.sum_append]
    rw [ih]
    have harg : p₀ + ((es.map cnt).sum + (l₂.map cnt).sum) =
        p₀ + (l₂.map cnt).sum + (es.map cnt).sum := by omega
    rw [harg]
    ring

theorem grossAuxFrom_reverse_eq_combinedGross (q p₀ : Nat) (cnt : Pair → Nat)
    (es : List Pair) :
    grossAuxFrom q p₀ cnt es.reverse =
      combinedGross q p₀ es (es.map cnt) := by
  induction es generalizing p₀ with
  | nil => rfl
  | cons e es ih =>
    rw [List.reverse_cons, grossAuxFrom_append, ih]
    simp only [combinedGross, List.map_cons, grossAuxFrom, List.map_cons, List.sum_cons,
      List.map_nil, List.sum_nil, zero_add, Nat.cast_ofNat]
    ring

/-- Block both-count of pair `e` with entry context `ctx`, and the excluded
both-count of `ctx` itself. -/
private noncomputable def blockBothCount (basis : Pair → Option (V × V))
    (ctx : List (Entry V)) (e : Pair) : Nat :=
  (stepsAfter K ctx ((pairSlots basis e).reverse)).countP
    (fun s => s.kind.bothBit == 1)

private noncomputable def ctxBothExcl (ctx : List (Entry V)) (e : Pair) : Nat :=
  (stepsAfter K [] ctx).countP (fun s => s.kind.bothBit == 1 && !(s.edge == e))

/-- Gross sum over a reversed-fragment pair list, peeling head blocks. -/
noncomputable def grossSteps (q : Nat) (basis : Pair → Option (V × V))
    (B : List (Entry V)) : List Pair → Int
  | [] => 0
  | e :: es => (blockBothCount (K := K) basis (reversePairEntries basis es ++ B) e : Int) *
        combinedValue q (ctxBothExcl (K := K) (reversePairEntries basis es ++ B) e) e +
      grossSteps q basis B es

theorem countP_excl_append_ctx (ctx xs : List (Entry V)) (e : Pair) :
    (stepsAfter K [] (xs ++ ctx)).countP
        (fun s => s.kind.bothBit == 1 && !(s.edge == e)) =
      (stepsAfter K ctx xs).countP
          (fun s => s.kind.bothBit == 1 && !(s.edge == e)) +
        ctxBothExcl (K := K) ctx e := by
  unfold ctxBothExcl
  rw [stepsAfter_append, List.countP_append]
  simp

theorem countP_excl_eq_zero_of_all_edge (ctx xs : List (Entry V)) (e : Pair)
    (hall : ∀ ex ∈ xs, ex.1 = e) :
    (stepsAfter K ctx xs).countP
      (fun s => s.kind.bothBit == 1 && !(s.edge == e)) = 0 := by
  apply List.countP_eq_zero.mpr
  intro s hs hp
  have hm : s.edge ∈ (stepsAfter K ctx xs).map Step.edge :=
    List.mem_map.mpr ⟨s, hs, rfl⟩
  rw [stepsAfter_edge_map] at hm
  rcases List.mem_map.mp hm with ⟨ex, hex, hedge⟩
  have he : ex.1 = e := hall ex hex
  have hse : s.edge = e := hedge.symm.trans he
  rw [hse] at hp
  simp at hp

theorem bothValueSuffix_block (basis : Pair → Option (V × V)) (q : Nat)
    (ctx : List (Entry V)) (e : Pair) :
    (bothValueSuffix K q ctx ((pairSlots basis e).reverse) : Int) =
      (blockBothCount (K := K) basis ctx e : Int) *
        combinedValue q (ctxBothExcl (K := K) ctx e) e := by
  have hall : ∀ ex ∈ (pairSlots basis e).reverse, ex.1 = e := by
    intro ex hex
    cases hb : basis e with
    | none => simp [pairSlots, hb] at hex
    | some uw =>
      obtain ⟨u,w⟩ := uw
      simp [pairSlots, hb] at hex
      rcases hex with h | h <;> rw [h]
  have hown0 : (stepsAfter K ctx ((pairSlots basis e).reverse)).countP
        (fun s => s.kind.bothBit == 1 && !(s.edge == e)) = 0 :=
    countP_excl_eq_zero_of_all_edge (K := K) ctx _ e hall
  cases hb : basis e with
  | none =>
    have h1 : (pairSlots basis e).reverse = ([] : List (Entry V)) := by
      simp [pairSlots, hb]
    rw [h1]
    have h2 : blockBothCount (K := K) basis ctx e = 0 := by
      unfold blockBothCount
      rw [h1]
      rfl
    rw [h2]
    simp [bothValueSuffix]
  | some uw =>
    obtain ⟨u,w⟩ := uw
    have hslots : (pairSlots basis e).reverse = [(e,w),(e,u)] := by
      simp [pairSlots, hb]
    have hterm : ∀ (y : V) (xs : List (Entry V)), (∀ ex ∈ xs, ex.1 = e) →
        (if (termOf K e y (xs ++ ctx)).step.kind.bothBit = 1 then
          combinedValue q
            ((stepsAfter K [] (xs ++ ctx)).countP
              (fun s => s.kind.bothBit == 1 && !(s.edge == e))) e
        else 0) =
          (termOf K e y (xs ++ ctx)).step.kind.bothBit *
            combinedValue q (ctxBothExcl (K := K) ctx e) e := by
      intro y xs hxs
      rw [countP_excl_append_ctx (K := K) ctx xs e,
        countP_excl_eq_zero_of_all_edge (K := K) ctx xs e hxs, zero_add]
      cases hk : (termOf K e y (xs ++ ctx)).step.kind <;> simp [Kind.bothBit, hk]
    rw [hslots]
    show (((if (termOf K e w ([(e,u)] ++ ctx)).step.kind.bothBit = 1 then
          combinedValue q
            ((stepsAfter K [] ([(e,u)] ++ ctx)).countP
              (fun s => s.kind.bothBit == 1 && !(s.edge == e))) e
        else 0) +
        (if (termOf K e u ([] ++ ctx)).step.kind.bothBit = 1 then
          combinedValue q
            ((stepsAfter K [] ([] ++ ctx)).countP
              (fun s => s.kind.bothBit == 1 && !(s.edge == e))) e
        else 0) +
        bothValueSuffix K q ctx []) : Int) = _
    rw [hterm w [(e,u)] (by simp), hterm u [] (by simp)]
    simp only [bothValueSuffix, Nat.cast_add, Nat.cast_mul, Nat.cast_zero, add_zero]
    have hcnt : blockBothCount (K := K) basis ctx e =
        (termOf K e w ([(e,u)] ++ ctx)).step.kind.bothBit +
          (termOf K e u ([] ++ ctx)).step.kind.bothBit := by
      unfold blockBothCount
      rw [hslots]
      have hsteps : stepsAfter K ctx ([(e,w),(e,u)] : List (Entry V)) =
          (termOf K e w ([(e,u)] ++ ctx)).step ::
            (termOf K e u ([] ++ ctx)).step :: [] := by
        simp [stepsAfter, termsAfter]
      rw [hsteps]
      simp only [List.countP_cons, List.countP_nil, add_zero]
      cases hk1 : (termOf K e w ([(e,u)] ++ ctx)).step.kind <;>
        cases hk2 : (termOf K e u ([] ++ ctx)).step.kind <;>
        simp [Kind.bothBit, hk1, hk2]
    rw [hcnt]
    push_cast
    ring

theorem bothValueSuffix_reversePairEntries (basis : Pair → Option (V × V)) (q : Nat)
    (B : List (Entry V)) (es : List Pair) :
    (bothValueSuffix K q B (reversePairEntries basis es) : Int) =
      grossSteps (K := K) q basis B es := by
  induction es generalizing B with
  | nil => simp [reversePairEntries, bothValueSuffix, grossSteps]
  | cons e es ih =>
    have hdecomp : reversePairEntries basis (e :: es) =
        (pairSlots basis e).reverse ++ reversePairEntries basis es := by
      simp [reversePairEntries]
    rw [hdecomp, bothValueSuffix_append (Kx := K) q B
      ((pairSlots basis e).reverse) (reversePairEntries basis es), Nat.cast_add, ih]
    have hblock := bothValueSuffix_block (K := K) basis q
      (reversePairEntries basis es ++ B) e
    rw [hblock]
    rfl

theorem countP_both_excl_eq_sum (l : List Step) (es : List Pair) (e : Pair)
    (hnodup : es.Nodup) (he : e ∉ es)
    (hcover : ∀ s ∈ l, s.kind.bothBit == 1 → s.edge ∈ es) :
    l.countP (fun s => s.kind.bothBit == 1 && !(s.edge == e)) =
      (es.map fun f => l.countP (fun s => s.edge == f && s.kind.bothBit == 1)).sum := by
  induction l with
  | nil => simp
  | cons s ss ih =>
    have hcover' : ∀ t ∈ ss, t.kind.bothBit == 1 → t.edge ∈ es :=
      fun t ht hb => hcover t (List.mem_cons_of_mem s ht) hb
    simp only [List.countP_cons]
    rw [ih hcover']
    have hsumind : (es.map fun f =>
          (if s.edge == f && s.kind.bothBit == 1 then 1 else 0)).sum =
        (if s.kind.bothBit == 1 && !(s.edge == e) then 1 else 0) := by
      by_cases hb : s.kind.bothBit == 1
      · have hmem : s.edge ∈ es := hcover s (by simp) hb
        have hne : s.edge ≠ e := fun hEq => he (hEq ▸ hmem)
        have hcount : (es.map fun f =>
              (if s.edge == f && s.kind.bothBit == 1 then 1 else 0)).sum =
            es.countP (fun f => s.edge == f) := by
          rw [Sidorenko.countP_eq_map_indicator]
          congr 1
          apply List.map_congr_left
          intro f _
          by_cases hf : s.edge == f <;> simp [hf, hb]
        have hone : es.countP (fun f => s.edge == f) = 1 := by
          have hcong : es.countP (fun f => s.edge == f) =
              es.countP (fun f => f == s.edge) := by
            apply List.countP_congr
            intro f _
            rw [beq_iff_eq, beq_iff_eq]
            exact eq_comm
          rw [hcong, ← List.count_eq_countP]
          exact List.count_eq_one_of_mem hnodup hmem
        rw [hcount, hone]
        simp [hb, hne]
      · have hz : ∀ f ∈ es, (if s.edge == f && s.kind.bothBit == 1 then 1 else 0) = 0 := by
          intro f _
          simp [hb]
        have hmap0 : (es.map fun f =>
              (if s.edge == f && s.kind.bothBit == 1 then 1 else 0)).sum = 0 := by
          apply List.sum_eq_zero
          intro x hx
          rcases List.mem_map.mp hx with ⟨f, hf, rfl⟩
          exact hz f hf
        rw [hmap0]
        simp [hb]
    rw [List.sum_map_add, hsumind]

theorem grossSteps_eq_grossAuxFrom (basis : Pair → Option (V × V)) (q : Nat)
    (es : List Pair) (hnodup : es.Nodup)
    (hcnt : ∀ f ∈ es, placedBothCount (K := K) basis f =
      (stepsAfter K [] (reversePairEntries basis es)).countP
        (fun s => s.edge == f && s.kind.bothBit == 1)) :
    grossSteps (K := K) q basis [] es =
      grossAuxFrom q 0 (placedBothCount (K := K) basis) es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hnodup' : es.Nodup := (List.nodup_cons.mp hnodup).2
    have henot : e ∉ es := (List.nodup_cons.mp hnodup).1
    have hdecomp : reversePairEntries basis (e :: es) =
        (pairSlots basis e).reverse ++ reversePairEntries basis es := by
      simp [reversePairEntries]
    have hsteps : stepsAfter K [] (reversePairEntries basis (e :: es)) =
        stepsAfter K (reversePairEntries basis es) ((pairSlots basis e).reverse) ++
          stepsAfter K [] (reversePairEntries basis es) := by
      rw [hdecomp, stepsAfter_append]
      simp
    have hcnt' : ∀ f ∈ es, placedBothCount (K := K) basis f =
        (stepsAfter K [] (reversePairEntries basis es)).countP
          (fun s => s.edge == f && s.kind.bothBit == 1) := by
      intro f hf
      have h1 := hcnt f (List.mem_cons_of_mem e hf)
      rw [hsteps, List.countP_append] at h1
      have hzero : (stepsAfter K (reversePairEntries basis es)
            ((pairSlots basis e).reverse)).countP
          (fun s => s.edge == f && s.kind.bothBit == 1) = 0 := by
        apply List.countP_eq_zero.mpr
        intro s hs hp
        have hm : s.edge ∈ (stepsAfter K (reversePairEntries basis es)
            ((pairSlots basis e).reverse)).map Step.edge :=
          List.mem_map.mpr ⟨s, hs, rfl⟩
        rw [stepsAfter_edge_map] at hm
        have hall : ∀ ex ∈ (pairSlots basis e).reverse, ex.1 = e := by
          intro ex hex
          cases hb : basis e with
          | none => simp [pairSlots, hb] at hex
          | some uw =>
            obtain ⟨u,w⟩ := uw
            simp [pairSlots, hb] at hex
            rcases hex with h | h <;> rw [h]
        rcases List.mem_map.mp hm with ⟨ex, hex, hedge⟩
        have hse : s.edge = e := hedge.symm.trans (hall ex hex)
        rw [hse] at hp
        have hne : e ≠ f := fun hEq => henot (hEq ▸ hf)
        simp [hne] at hp
      rw [hzero, zero_add] at h1
      exact h1
    have hblock : blockBothCount (K := K) basis (reversePairEntries basis es ++ []) e =
        placedBothCount (K := K) basis e := by
      have h1 := hcnt e (by simp)
      rw [hsteps, List.countP_append] at h1
      have hzero : (stepsAfter K [] (reversePairEntries basis es)).countP
          (fun s => s.edge == e && s.kind.bothBit == 1) = 0 := by
        apply List.countP_eq_zero.mpr
        intro s hs hp
        have hm : s.edge ∈ (stepsAfter K [] (reversePairEntries basis es)).map Step.edge :=
          List.mem_map.mpr ⟨s, hs, rfl⟩
        rw [stepsAfter_edge_map] at hm
        rcases List.mem_map.mp hm with ⟨ex, hex, hedge⟩
        have hef : ex.1 ∈ es := reversePairEntries_edges_mem basis hex
        have hse : s.edge = e := by
          have h2 : (s.edge == e) = true := by
            cases h3 : (s.edge == e) with
            | false => simp [h3] at hp
            | true => rfl
          exact beq_iff_eq.mp h2
        have h1 : e ∈ es := by
          rw [← hse, ← hedge]
          exact hef
        exact henot h1
      rw [hzero, add_zero] at h1
      have hcong : blockBothCount (K := K) basis (reversePairEntries basis es ++ []) e =
          (stepsAfter K (reversePairEntries basis es)
            ((pairSlots basis e).reverse)).countP
            (fun s => s.edge == e && s.kind.bothBit == 1) := by
        unfold blockBothCount
        rw [List.append_nil]
        apply List.countP_congr
        intro s hs
        have hm : s.edge ∈ (stepsAfter K (reversePairEntries basis es)
            ((pairSlots basis e).reverse)).map Step.edge :=
          List.mem_map.mpr ⟨s, hs, rfl⟩
        rw [stepsAfter_edge_map] at hm
        have hall : ∀ ex ∈ (pairSlots basis e).reverse, ex.1 = e := by
          intro ex hex
          cases hb : basis e with
          | none => simp [pairSlots, hb] at hex
          | some uw =>
            obtain ⟨u,w⟩ := uw
            simp [pairSlots, hb] at hex
            rcases hex with h | h <;> rw [h]
        have hse : s.edge = e := by
          rcases List.mem_map.mp hm with ⟨ex, hex, hedge⟩
          exact hedge.symm.trans (hall ex hex)
        simp [hse]
      rw [hcong]
      exact h1.symm
    have hP : ctxBothExcl (K := K) (reversePairEntries basis es ++ []) e =
        (es.map (placedBothCount (K := K) basis)).sum := by
      unfold ctxBothExcl
      rw [List.append_nil]
      have hcover : ∀ s ∈ stepsAfter K [] (reversePairEntries basis es),
          s.kind.bothBit == 1 → s.edge ∈ es := by
        intro s hs _
        have hm : s.edge ∈ (stepsAfter K [] (reversePairEntries basis es)).map Step.edge :=
          List.mem_map.mpr ⟨s, hs, rfl⟩
        rw [stepsAfter_edge_map] at hm
        rcases List.mem_map.mp hm with ⟨ex, hex, hedge⟩
        rw [← hedge]
        exact reversePairEntries_edges_mem basis hex
      rw [countP_both_excl_eq_sum _ es e hnodup' henot hcover]
      apply congrArg List.sum
      apply List.map_congr_left
      intro f hf
      exact (hcnt' f hf).symm
    show (blockBothCount (K := K) basis (reversePairEntries basis es ++ []) e : Int) *
        combinedValue q (ctxBothExcl (K := K) (reversePairEntries basis es ++ []) e) e +
        grossSteps (K := K) q basis [] es =
      (placedBothCount (K := K) basis e : Int) *
        combinedValue q (0 + (es.map (placedBothCount (K := K) basis)).sum) e +
        grossAuxFrom q 0 (placedBothCount (K := K) basis) es
    rw [hblock, hP, ih hnodup' hcnt']
    simp

theorem placed_bothValueSuffix_eq_combinedGross (basis : Pair → Option (V × V))
    (q : Nat) :
    (bothValueSuffix K q [] (placed basis) : Int) =
      combinedGross q 0 searchOrder
        (searchOrder.map (placedBothCount (K := K) basis)) := by
  have hplaced : placed basis = reversePairEntries basis allowed.reverse :=
    (reversePairEntries_reverse_eq_placed basis).symm
  rw [hplaced]
  rw [bothValueSuffix_reversePairEntries (K := K) basis q [] allowed.reverse]
  have hnodup : allowed.reverse.Nodup := by
    simpa using (List.nodup_reverse.mpr allowed_nodup)
  have hcnt : ∀ f ∈ allowed.reverse, placedBothCount (K := K) basis f =
      (stepsAfter K [] (reversePairEntries basis allowed.reverse)).countP
        (fun s => s.edge == f && s.kind.bothBit == 1) := by
    intro f _
    unfold placedBothCount
    rw [hplaced]
  rw [grossSteps_eq_grossAuxFrom (K := K) basis q allowed.reverse hnodup hcnt]
  rw [grossAuxFrom_reverse_eq_combinedGross]

theorem placed_both_value_eq_profileGross (basis : Pair → Option (V × V))
    (edgeValue : Pair → Nat) :
    (bothValueAfter K edgeValue [] (placed basis) : Int) =
      profileGross edgeValue searchOrder (searchOrder.map (placedBothCount (K := K) basis)) := by
  let edges := placedBothEdges (K := K) basis
  have hcover : ∀ e ∈ edges, e ∈ searchOrder := by
    intro e he
    have heAllowed : e ∈ allowed := by
      rcases List.mem_map.mp he with ⟨s, hs, rfl⟩
      have hs' : s ∈ stepsAfter K [] (placed basis) := (List.mem_filter.mp hs).1
      have hm : s.edge ∈ (placed basis).map Prod.fst := by
        rw [← stepsAfter_edge_map (K := K) [] (placed basis)]
        exact List.mem_map.mpr ⟨s, hs', rfl⟩
      rcases List.mem_map.mp hm with ⟨ex, hex, hxe⟩
      rw [← hxe]
      exact placed_member_edge_allowed basis ex hex
    exact searchOrder_perm.mem_iff.mpr heAllowed
  have hnodup : searchOrder.Nodup := searchOrder_perm.nodup_iff.mpr allowed_nodup
  have hsub : edges.toFinset ⊆ searchOrder.toFinset := by
    intro e he
    exact List.mem_toFinset.mpr (hcover e (List.mem_toFinset.mp he))
  have hedges := Finset.sum_list_map_count edges edgeValue
  have hedges' := hedges
  simp only [nsmul_eq_mul] at hedges'
  have hsearch := Finset.sum_list_map_count searchOrder
    (fun e => edges.count e * edgeValue e)
  have hsearch' :
      (searchOrder.map fun e => edges.count e * edgeValue e).sum =
        (∑ e ∈ searchOrder.toFinset, edges.count e * edgeValue e) := by
    rw [hsearch]
    apply Finset.sum_congr rfl
    intro e he
    have hc := List.count_eq_one_of_mem hnodup (List.mem_toFinset.mp he)
    have hc' : @List.count Pair instBEqOfDecidableEq e searchOrder = 1 :=
      @List.count_eq_one_of_mem Pair instBEqOfDecidableEq _ _ _ hnodup (List.mem_toFinset.mp he)
    exact (congrArg (· • (List.count e edges * edgeValue e)) hc').trans (one_nsmul _)
  have hsum :
      (∑ e ∈ edges.toFinset, edges.count e * edgeValue e) =
        (∑ e ∈ searchOrder.toFinset, edges.count e * edgeValue e) := by
    apply Finset.sum_subset hsub
    intro e he hnot
    have hne : e ∉ edges := fun he => hnot (List.mem_toFinset.mpr he)
    have hc : edges.count e = 0 := List.count_eq_zero.mpr hne
    simp [hc]
  have hprofileCount : ∀ e, placedBothCount (K := K) basis e = edges.count e :=
    placedBothCount_eq_edge_count (K := K) basis
  have hgross :
      profileGross edgeValue searchOrder (searchOrder.map (placedBothCount (K := K) basis)) =
        ((searchOrder.map fun e => edges.count e * edgeValue e).sum : Nat) := by
    induction searchOrder with
    | nil => rfl
    | cons e es ih =>
      simp [profileGross, hprofileCount e, ih, Nat.cast_mul, Nat.cast_ofNat]
  rw [placed_both_value_eq_edges (K := K) basis edgeValue]
  change ((edges.map edgeValue).sum : Int) = _
  calc
    ((edges.map edgeValue).sum : Int) =
        ((∑ e ∈ edges.toFinset, edges.count e * edgeValue e : Nat) : Int) := by
      rw [hedges]
      push_cast
      apply Finset.sum_congr rfl
      intro x _
      simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_id]
      have hcnt : @List.count Pair instBEqOfDecidableEq x edges = @List.count Pair instBEqProd x edges := by
        rw [@List.count_eq_countP Pair instBEqOfDecidableEq x edges, @List.count_eq_countP Pair instBEqProd x edges]
        apply List.countP_congr
        intro y _
        simp [beq_iff_eq, Prod.ext_iff]
      rw [hcnt]
    _ = ((∑ e ∈ searchOrder.toFinset, edges.count e * edgeValue e : Nat) : Int) :=
      congrArg Int.ofNat hsum
    _ = ((searchOrder.map fun e => edges.count e * edgeValue e).sum : Nat) :=
      congrArg Int.ofNat hsearch'.symm
    _ = profileGross edgeValue searchOrder
        (searchOrder.map (placedBothCount (K := K) basis)) := hgross.symm

theorem placed_both_count_after_eq_profile (basis : Pair → Option (V × V)) :
    bothCountAfter K [] (placed basis) =
      (searchOrder.map (placedBothCount (K := K) basis)).sum := by
  calc
    bothCountAfter K [] (placed basis) =
        ((termsAfter K [] (placed basis)).map
          fun t => t.step.kind.bothBit).sum := bothCountAfter_eq_terms (K := K) [] _
    _ = ((stepsAfter K [] (placed basis)).map
          fun s => s.kind.bothBit).sum := by
        simp [stepsAfter, List.map_map, Function.comp_def]
    _ = (searchOrder.map (placedBothCount (K := K) basis)).sum :=
        (placed_profile_sum (K := K) basis).symm

theorem placed_both_charge_profile_bound (basis : Pair → Option (V × V)) :
    bothChargeAfter K [] [] (placed basis) ≤
      bothValueAfter K value [] (placed basis) +
        (searchOrder.map (placedBothCount (K := K) basis)).sum *
          (2 * placedActiveCount basis -
            (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
              (searchOrder.map (placedBothCount (K := K) basis)).sum) + 1) := by
  have h := bothChargeAfter_le (K := K) basis [] [] (placed basis) (by simp)
  rw [placed_both_count_after_eq_profile (K := K) basis] at h
  exact h

theorem placed_both_load_eq_pair_reverse (basis : Pair → Option (V × V)) :
    bothLoadAfter K [] [] (placed basis) =
      bothPairReverseWeightTotal (stepsAfter K [] (placed basis)) := by
  have h := bothLoadAfter_reverse_identity (K := K) [] [] (placed basis)
  simpa [bothPairReverseWeightTotal, stepsAfter, termsAfter] using h

theorem placed_both_load_block_decomposition (basis : Pair → Option (V × V)) :
    bothLoadAfter K [] [] (placed basis) =
      2 * bothDoubleBlocks (contextualPairStepBlocks (K := K) basis
        allowed.reverse []) +
        bothPairBlockCrossTotal (contextualPairStepBlocks (K := K) basis
          allowed.reverse []) := by
  have hflat := contextualPairStepBlocks_flatten (K := K) basis allowed.reverse []
  rw [reversePairEntries_reverse_eq_placed] at hflat
  have hnodup : allowed.reverse.Nodup := by
    simpa using (List.nodup_reverse.mpr allowed_nodup)
  have hgood := contextualPairStepBlocks_good (K := K) basis [] hnodup
  have hpair := bothPairReverseWeightTotal_pairBlocks_exact hgood
  rw [hflat] at hpair
  rw [placed_both_load_eq_pair_reverse (K := K) basis]
  exact hpair

theorem placed_both_load_eq_reverse_profilePenalty (basis : Pair → Option (V × V)) :
    bothLoadAfter K [] [] (placed basis) =
      2 * bothDoubleBlocks (contextualPairStepBlocks (K := K) basis
        allowed.reverse []) +
        profileEndpointLoadPenalty (fun _ => 0) allowed.reverse
          (pairStepBlockBothCounts
            (contextualPairStepBlocks (K := K) basis allowed.reverse [])) := by
  rw [placed_both_load_block_decomposition (K := K) basis]
  exact congrArg (fun n => 2 * bothDoubleBlocks
      (contextualPairStepBlocks (K := K) basis allowed.reverse []) + n)
    (bothPairBlockCrossTotal_eq_profilePenalty
      (contextualPairStepBlocks_edge_aligned (K := K) basis allowed.reverse []))

theorem placed_both_own_charge_eq_reverse (basis : Pair → Option (V × V)) :
    bothOwnChargeAfter K [] [] (placed basis) =
      bothOwnReverseWeightTotal (stepsAfter K [] (placed basis)) := by
  have h := bothOwnChargeAfter_reverse_identity (K := K) [] [] (placed basis)
  simpa [bothOwnReverseWeightTotal, stepsAfter, termsAfter] using h

theorem placed_both_block_counts_eq_profile_counts
    (basis : Pair → Option (V × V)) :
    pairStepBlockBothCounts
      (contextualPairStepBlocks (K := K) basis allowed.reverse []) =
      allowed.reverse.map (placedBothCount (K := K) basis) := by
  have hnodup : allowed.reverse.Nodup := by
    simpa using (List.nodup_reverse.mpr allowed_nodup)
  rw [List.map_reverse]
  change pairStepBlockBothCounts
      (contextualPairStepBlocks (K := K) basis allowed.reverse []) =
    (allowed.map fun e =>
      (stepsAfter K [] (placed basis)).countP
        (fun s => s.edge == e && s.kind.bothBit == 1)).reverse
  simpa [reversePairEntries_reverse_eq_placed] using
    (contextualPairStepBlocks_bothCounts_eq_edgeCounts
      (K := K) basis (es := allowed.reverse) (base := []) hnodup)

theorem placed_both_profile_penalty_identity
    (basis : Pair → Option (V × V)) :
    profileEndpointLoadPenalty (fun _ => 0) searchOrder
      (searchOrder.map (placedBothCount (K := K) basis)) =
    profileEndpointLoadPenalty (fun _ => 0) allowed.reverse
      (pairStepBlockBothCounts
        (contextualPairStepBlocks (K := K) basis allowed.reverse [])) := by
  rw [placed_both_block_counts_eq_profile_counts]
  exact profileEndpointLoadPenalty_searchOrder_eq_reverse_allowed
    (placedBothCount (K := K) basis)

theorem placed_both_profile_double_count_eq (basis : Pair → Option (V × V)) :
    doubleMultiplicityCount (searchOrder.map (placedBothCount (K := K) basis)) =
      bothDoubleBlocks (contextualPairStepBlocks (K := K) basis allowed.reverse []) := by
  have hperm : List.Perm (searchOrder.map (placedBothCount (K := K) basis))
      (allowed.reverse.map (placedBothCount (K := K) basis)) := by
    exact (searchOrder_perm.trans (List.reverse_perm allowed).symm).map _
  calc
    doubleMultiplicityCount (searchOrder.map (placedBothCount (K := K) basis)) =
        doubleMultiplicityCount
          (allowed.reverse.map (placedBothCount (K := K) basis)) := by
      unfold doubleMultiplicityCount
      exact hperm.countP_eq _
    _ = doubleMultiplicityCount (pairStepBlockBothCounts
          (contextualPairStepBlocks (K := K) basis allowed.reverse [])) := by
      rw [placed_both_block_counts_eq_profile_counts]
    _ = bothDoubleBlocks (contextualPairStepBlocks (K := K) basis allowed.reverse []) := by
      exact doubleMultiplicityCount_pairStepBlockBothCounts
        (contextualPairStepBlocks_good (K := K) basis []
          (by simpa using (List.nodup_reverse.mpr allowed_nodup)))

theorem placed_both_profile_double_count_identity (basis : Pair → Option (V × V)) :
    doubleMultiplicityCount (pairStepBlockBothCounts
      (contextualPairStepBlocks (K := K) basis allowed.reverse [])) =
        bothDoubleBlocks (contextualPairStepBlocks (K := K) basis allowed.reverse []) := by
  have hnodup : allowed.reverse.Nodup := by
    simpa using (List.nodup_reverse.mpr allowed_nodup)
  exact doubleMultiplicityCount_pairStepBlockBothCounts
    (contextualPairStepBlocks_good (K := K) basis [] hnodup)

theorem placed_both_double_blocks_count_identity (basis : Pair → Option (V × V)) :
    bothDoubleBlocks (contextualPairStepBlocks (K := K) basis allowed.reverse []) =
      (contextualPairStepBlocks (K := K) basis allowed.reverse []).countP
        (fun b => b.countP (fun s => s.kind.bothBit == 1) = 2) := by
  have hnodup : allowed.reverse.Nodup := by
    simpa using (List.nodup_reverse.mpr allowed_nodup)
  exact bothDoubleBlocks_eq_two_countP
    (contextualPairStepBlocks_good (K := K) basis [] hnodup)

theorem placed_both_own_charge_and_double_budget (basis : Pair → Option (V × V)) :
    bothOwnChargeAfter K [] [] (placed basis) +
      bothDoubleBlocks (contextualPairStepBlocks (K := K) basis
        allowed.reverse []) ≤ placedDefectPairCount (K := K) basis := by
  rw [placed_both_own_charge_eq_reverse (K := K) basis]
  exact placed_both_own_pair_budget (K := K) basis

private theorem placed_single_both_credit_and_double_budget
    (basis : Pair → Option (V × V)) :
    bothValueAfter K (placedSingleBothCredit (K := K) basis) [] (placed basis) +
      bothDoubleBlocks (contextualPairStepBlocks (K := K) basis allowed.reverse []) ≤
      placedDefectPairCount (K := K) basis := by
  have hvalue := placed_both_value_eq_profileGross (K := K) basis
    (placedSingleBothCredit (K := K) basis)
  have hcredit (es : List Pair) :
      profileGross (placedSingleBothCredit (K := K) basis) es
        (es.map (placedBothCount (K := K) basis)) =
        ((es.map (placedBothCount (K := K) basis)).countP (fun n => n == 1) : Int) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons, profileGross, ih, List.countP_cons]
      by_cases he : placedBothCount (K := K) basis e = 1 <;>
        simp [placedSingleBothCredit, he, add_comm]
  rw [hcredit] at hvalue
  have hvalueNat : bothValueAfter K (placedSingleBothCredit (K := K) basis) [] (placed basis) =
      (searchOrder.map (placedBothCount (K := K) basis)).countP (fun n => n == 1) := by
    exact_mod_cast hvalue
  have hblocks := placed_both_block_counts_eq_profile_counts (K := K) basis
  rw [hvalueNat, show searchOrder.map (placedBothCount (K := K) basis) =
      (allowed.reverse.map (placedBothCount (K := K) basis)).reverse by
        simp [searchOrder], ← hblocks, List.countP_reverse]
  rw [bothDoubleBlocks_eq_two_countP
    (contextualPairStepBlocks_good (K := K) basis [] (List.nodup_reverse.mpr allowed_nodup))]
  unfold placedDefectPairCount pairStepBlockBothCounts
  rw [List.countP_map]
  let both : List Step → Nat := fun block => block.countP (fun s => s.kind.bothBit == 1)
  let defect : List Step → Bool := fun b => b.length != 0 && !(b.all (fun s => s.kind.nondef))
  change List.countP (fun b => both b == 1) _ + List.countP (fun b => both b == 2) _ ≤
    List.countP defect _
  have hdefect (block : List Step) (hpos : 0 < both block) : defect block = true := by
    obtain ⟨s, hs, hk⟩ := List.countP_pos_iff.mp hpos
    have hnondef : s.kind.nondef = false := by
      cases h : s.kind <;> simp [h, Kind.bothBit, Kind.nondef] at hk ⊢
    have hall : block.all (fun s => s.kind.nondef) = false := by
      cases ha : block.all (fun s => s.kind.nondef)
      · rfl
      · have := List.all_eq_true.mp ha s hs
        simp [hnondef] at this
    have hne := List.ne_nil_of_mem hs
    simp [defect, hall, hne]
  have hcount (blocks : List (List Step)) :
      List.countP (fun b => both b == 1) blocks + List.countP (fun b => both b == 2) blocks ≤
        List.countP defect blocks := by
    induction blocks with
    | nil => decide
    | cons block blocks ih =>
      simp only [List.countP_cons, beq_iff_eq]
      by_cases h1 : both block = 1
      · have h2 : both block ≠ 2 := by omega
        simp [h1, h2, hdefect block (by omega)]
        omega
      · by_cases h2 : both block = 2
        · simp [h1, h2, hdefect block (by omega)]
          omega
        · simp [h1, h2]
          split <;> omega
  exact hcount _

theorem placed_both_charge_load_profile_bound (basis : Pair → Option (V × V)) (usePosition : Bool) :
    bothChargeAfter K [] [] (placed basis) + bothLoadAfter K [] [] (placed basis) ≤
      bothValueAfter K (placedChargeValue (K := K) basis usePosition) [] (placed basis) +
        (searchOrder.map (placedBothCount (K := K) basis)).sum *
          (2 * placedActiveCount basis -
            (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
              (searchOrder.map (placedBothCount (K := K) basis)).sum)) +
        bothValueAfter K (placedSingleBothCredit (K := K) basis) [] (placed basis) := by
  have h := bothChargeAfter_load_le_exact (K := K) basis usePosition [] [] (placed basis) (by simp)
  rw [placed_both_count_after_eq_profile (K := K) basis] at h
  exact h

theorem placed_defect_charge_bound (basis : Pair → Option (V × V)) :
    singleChargeAfter K [] [] (placed basis) +
        bothChargeAfter K [] [] (placed basis) ≤
      bothValueAfter K value [] (placed basis) +
        18 * ((stepsAfter K [] (placed basis)).map
          fun s => s.kind.singleBit).sum +
        (searchOrder.map (placedBothCount (K := K) basis)).sum *
          (2 * placedActiveCount basis -
            (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
              (searchOrder.map (placedBothCount (K := K) basis)).sum) + 1) := by
  have hs := placed_single_charge_bound (K := K) basis
  have hb := placed_both_charge_profile_bound (K := K) basis
  omega

theorem placed_defect_charge_load_bound (basis : Pair → Option (V × V)) (usePosition : Bool) :
    singleChargeAfter K [] [] (placed basis) +
        bothChargeAfter K [] [] (placed basis) +
        bothLoadAfter K [] [] (placed basis) ≤
      bothValueAfter K (placedChargeValue (K := K) basis usePosition) [] (placed basis) +
        18 * ((stepsAfter K [] (placed basis)).map
          fun s => s.kind.singleBit).sum +
        (searchOrder.map (placedBothCount (K := K) basis)).sum *
          (2 * placedActiveCount basis -
            (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
              (searchOrder.map (placedBothCount (K := K) basis)).sum)) +
        bothValueAfter K (placedSingleBothCredit (K := K) basis) [] (placed basis) := by
  have hs := placed_single_charge_bound (K := K) basis
  have hb := placed_both_charge_load_profile_bound (K := K) basis usePosition
  omega

theorem placed_centered_residual_le_double_penalized_profile
    (basis : Pair → Option (V × V)) (usePosition : Bool) :
    -2 * (placedActiveCount basis : Int) +
        ((termsAfter K [] (placed basis)).map Term.residual).sum ≤
      -(placedActiveCount basis : Int) +
        (bothValueAfter K (placedChargeValue (K := K) basis usePosition) [] (placed basis) : Int) +
        ((18 * ((stepsAfter K [] (placed basis)).map
          fun s => s.kind.singleBit).sum : Nat) : Int) +
        (((searchOrder.map (placedBothCount (K := K) basis)).sum *
          (2 * placedActiveCount basis -
            (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
              (searchOrder.map (placedBothCount (K := K) basis)).sum : Nat)) : Nat) : Int) -
        (bothLoadAfter K [] [] (placed basis) : Int) -
        (bothDoubleBlocks (contextualPairStepBlocks (K := K) basis
          allowed.reverse []) : Int) := by
  have hc := placed_centered_residual_le_charges (K := K) basis
  have hcharge := placed_defect_charge_load_bound (K := K) basis usePosition
  have hchargeInt :
      (singleChargeAfter K [] [] (placed basis) : Int) +
        (bothChargeAfter K [] [] (placed basis) : Int) +
        (bothLoadAfter K [] [] (placed basis) : Int) ≤
      (bothValueAfter K (placedChargeValue (K := K) basis usePosition) [] (placed basis) : Int) +
        ((18 * ((stepsAfter K [] (placed basis)).map
          fun s => s.kind.singleBit).sum : Nat) : Int) +
        (((searchOrder.map (placedBothCount (K := K) basis)).sum *
          (2 * placedActiveCount basis -
            (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
              (searchOrder.map (placedBothCount (K := K) basis)).sum : Nat)) : Nat) : Int) +
        (bothValueAfter K (placedSingleBothCredit (K := K) basis) [] (placed basis) : Int) := by
    exact_mod_cast hcharge
  have hbudget := placed_single_both_credit_and_double_budget (K := K) basis
  have hbudgetInt :
      (bothValueAfter K (placedSingleBothCredit (K := K) basis) [] (placed basis) : Int) +
        (bothDoubleBlocks (contextualPairStepBlocks (K := K) basis
          allowed.reverse []) : Int) ≤
      (placedDefectPairCount (K := K) basis : Int) := by
    exact_mod_cast hbudget
  have hparts := placed_both_value_eq_edges (K := K) basis
    (placedChargeValue (K := K) basis usePosition)
  linarith

theorem placed_centered_residual_le_mixed_profile_of_penalty_identity
    (basis : Pair → Option (V × V)) (usePosition : Bool) :
    -2 * (placedActiveCount basis : Int) +
        ((termsAfter K [] (placed basis)).map Term.residual).sum ≤
      -(placedActiveCount basis : Int) +
        score (placedChargeValue (K := K) basis usePosition) (fun _ => 0) searchOrder
          (searchOrder.map (placedBothCount (K := K) basis)) +
        (((searchOrder.map (placedBothCount (K := K) basis)).sum *
          (2 * placedActiveCount basis -
            (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
              (searchOrder.map (placedBothCount (K := K) basis)).sum : Nat)) : Nat) : Int) +
        (18 * ((stepsAfter K [] (placed basis)).map
          fun s => s.kind.singleBit).sum : Nat) := by
  have hvalue := placed_both_value_eq_profileGross (K := K) basis
    (placedChargeValue (K := K) basis usePosition)
  have hprofile := placed_profile (K := K) basis
  have hscore := score_eq_profileGross_sub_load_and_pair_penalty
    (placedChargeValue (K := K) basis usePosition) hprofile (fun _ => 0)
  have hbound := placed_centered_residual_le_double_penalized_profile (K := K) basis usePosition
  have hprofilePenalty := placed_both_profile_penalty_identity (K := K) basis
  have hpenalty : profileEndpointLoadPenalty (fun _ => 0) searchOrder
        (searchOrder.map (placedBothCount (K := K) basis)) +
        3 * doubleMultiplicityCount
          (searchOrder.map (placedBothCount (K := K) basis)) =
      bothLoadAfter K [] [] (placed basis) +
        bothDoubleBlocks (contextualPairStepBlocks (K := K) basis allowed.reverse []) := by
    rw [hprofilePenalty, placed_both_profile_double_count_eq (K := K) basis,
      placed_both_load_eq_reverse_profilePenalty (K := K) basis]
    omega
  have hpenaltyInt :
      (profileEndpointLoadPenalty (fun _ => 0) searchOrder
          (searchOrder.map (placedBothCount (K := K) basis)) : Int) +
        3 * (doubleMultiplicityCount
          (searchOrder.map (placedBothCount (K := K) basis)) : Int) =
      (bothLoadAfter K [] [] (placed basis) : Int) +
        (bothDoubleBlocks (contextualPairStepBlocks (K := K) basis allowed.reverse []) : Int) := by
    exact_mod_cast hpenalty
  have hscore' :
      score (placedChargeValue (K := K) basis usePosition) (fun _ => 0) searchOrder
          (searchOrder.map (placedBothCount (K := K) basis)) =
        profileGross (placedChargeValue (K := K) basis usePosition) searchOrder (searchOrder.map (placedBothCount (K := K) basis)) -
          (bothLoadAfter K [] [] (placed basis) : Int) -
          (bothDoubleBlocks (contextualPairStepBlocks (K := K) basis allowed.reverse []) : Int) := by
    rw [hscore]
    linarith [hpenaltyInt]
  have hbound' := hbound
  rw [hvalue] at hbound'
  linarith [hbound', hscore']

/-- The sequential terms reassemble Arun's remainder exactly: the nondefective
pi terms are precisely the global and quiet classes, while the defect terms
are the left, right, and both classes. -/
theorem placed_both_charge_load_profile_boundP (basis : Pair → Option (V × V)) :
    bothChargeAfter K [] [] (placed basis) + bothLoadAfter K [] [] (placed basis) ≤
      bothValueSuffix K (placedNondefSlots (K := K) basis) [] (placed basis) +
        (searchOrder.map (placedBothCount (K := K) basis)).sum *
          (2 * placedActiveCount basis -
            (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
              (searchOrder.map (placedBothCount (K := K) basis)).sum)) +
        bothValueAfter K (placedSingleBothCredit (K := K) basis) [] (placed basis) := by
  have h := bothChargeAfter_load_le_exactP (K := K) basis [] [] (placed basis) (by simp)
  rw [placed_both_count_after_eq_profile (K := K) basis] at h
  exact h

theorem placed_defect_charge_load_boundP (basis : Pair → Option (V × V)) :
    singleChargeAfter K [] [] (placed basis) +
        bothChargeAfter K [] [] (placed basis) +
        bothLoadAfter K [] [] (placed basis) ≤
      bothValueSuffix K (placedNondefSlots (K := K) basis) [] (placed basis) +
        18 * ((stepsAfter K [] (placed basis)).map
          fun s => s.kind.singleBit).sum +
        (searchOrder.map (placedBothCount (K := K) basis)).sum *
          (2 * placedActiveCount basis -
            (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
              (searchOrder.map (placedBothCount (K := K) basis)).sum)) +
        bothValueAfter K (placedSingleBothCredit (K := K) basis) [] (placed basis) := by
  have hs := placed_single_charge_bound (K := K) basis
  have hb := placed_both_charge_load_profile_boundP (K := K) basis
  omega

theorem placed_centered_residual_le_double_penalized_profileP
    (basis : Pair → Option (V × V)) :
    -2 * (placedActiveCount basis : Int) +
        ((termsAfter K [] (placed basis)).map Term.residual).sum ≤
      -(placedActiveCount basis : Int) +
        (bothValueSuffix K (placedNondefSlots (K := K) basis) [] (placed basis) : Int) +
        ((18 * ((stepsAfter K [] (placed basis)).map
          fun s => s.kind.singleBit).sum : Nat) : Int) +
        (((searchOrder.map (placedBothCount (K := K) basis)).sum *
          (2 * placedActiveCount basis -
            (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
              (searchOrder.map (placedBothCount (K := K) basis)).sum : Nat)) : Nat) : Int) -
        (bothLoadAfter K [] [] (placed basis) : Int) -
        (bothDoubleBlocks (contextualPairStepBlocks (K := K) basis
          allowed.reverse []) : Int) := by
  have hc := placed_centered_residual_le_charges (K := K) basis
  have hcharge := placed_defect_charge_load_boundP (K := K) basis
  have hchargeInt :
      (singleChargeAfter K [] [] (placed basis) : Int) +
        (bothChargeAfter K [] [] (placed basis) : Int) +
        (bothLoadAfter K [] [] (placed basis) : Int) ≤
      (bothValueSuffix K (placedNondefSlots (K := K) basis) [] (placed basis) : Int) +
        ((18 * ((stepsAfter K [] (placed basis)).map
          fun s => s.kind.singleBit).sum : Nat) : Int) +
        (((searchOrder.map (placedBothCount (K := K) basis)).sum *
          (2 * placedActiveCount basis -
            (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
              (searchOrder.map (placedBothCount (K := K) basis)).sum : Nat)) : Nat) : Int) +
        (bothValueAfter K (placedSingleBothCredit (K := K) basis) [] (placed basis) : Int) := by
    exact_mod_cast hcharge
  have hbudget := placed_single_both_credit_and_double_budget (K := K) basis
  have hbudgetInt :
      (bothValueAfter K (placedSingleBothCredit (K := K) basis) [] (placed basis) : Int) +
        (bothDoubleBlocks (contextualPairStepBlocks (K := K) basis
          allowed.reverse []) : Int) ≤
      (placedDefectPairCount (K := K) basis : Int) := by
    exact_mod_cast hbudget
  linarith

theorem placed_centered_residual_le_mixed_profile_of_penalty_identityP
    (basis : Pair → Option (V × V)) :
    -2 * (placedActiveCount basis : Int) +
        ((termsAfter K [] (placed basis)).map Term.residual).sum ≤
      -(placedActiveCount basis : Int) +
        scoreP (placedNondefSlots (K := K) basis) (fun _ => 0) 0 searchOrder
          (searchOrder.map (placedBothCount (K := K) basis)) +
        (((searchOrder.map (placedBothCount (K := K) basis)).sum *
          (2 * placedActiveCount basis -
            (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
              (searchOrder.map (placedBothCount (K := K) basis)).sum : Nat)) : Nat) : Int) +
        (18 * ((stepsAfter K [] (placed basis)).map
          fun s => s.kind.singleBit).sum : Nat) := by
  have hvalue := placed_bothValueSuffix_eq_combinedGross (K := K) basis
    (placedNondefSlots (K := K) basis)
  have hprofile := placed_profile (K := K) basis
  have hscore := scoreP_eq_combinedGross_sub (placedNondefSlots (K := K) basis)
    hprofile (fun _ => 0) 0
  have hbound := placed_centered_residual_le_double_penalized_profileP (K := K) basis
  have hprofilePenalty := placed_both_profile_penalty_identity (K := K) basis
  have hpenalty : profileEndpointLoadPenalty (fun _ => 0) searchOrder
        (searchOrder.map (placedBothCount (K := K) basis)) +
        3 * doubleMultiplicityCount
          (searchOrder.map (placedBothCount (K := K) basis)) =
      bothLoadAfter K [] [] (placed basis) +
        bothDoubleBlocks (contextualPairStepBlocks (K := K) basis allowed.reverse []) := by
    rw [hprofilePenalty, placed_both_profile_double_count_eq (K := K) basis,
      placed_both_load_eq_reverse_profilePenalty (K := K) basis]
    omega
  have hpenaltyInt :
      (profileEndpointLoadPenalty (fun _ => 0) searchOrder
          (searchOrder.map (placedBothCount (K := K) basis)) : Int) +
        3 * (doubleMultiplicityCount
          (searchOrder.map (placedBothCount (K := K) basis)) : Int) =
      (bothLoadAfter K [] [] (placed basis) : Int) +
        (bothDoubleBlocks (contextualPairStepBlocks (K := K) basis allowed.reverse []) : Int) := by
    exact_mod_cast hpenalty
  have hscore' :
      scoreP (placedNondefSlots (K := K) basis) (fun _ => 0) 0 searchOrder
          (searchOrder.map (placedBothCount (K := K) basis)) =
        combinedGross (placedNondefSlots (K := K) basis) 0 searchOrder
            (searchOrder.map (placedBothCount (K := K) basis)) -
          (bothLoadAfter K [] [] (placed basis) : Int) -
          (bothDoubleBlocks (contextualPairStepBlocks (K := K) basis
            allowed.reverse []) : Int) := by
    rw [hscore]
    linarith [hpenaltyInt]
  have hbound' := hbound
  rw [hvalue] at hbound'
  linarith [hbound', hscore']

theorem placed_arun_remainder_identity (basis : Pair → Option (V × V)) :
    -2 * (placedActiveCount basis : Int) +
        ((termsAfter K [] (placed basis)).map Term.residual).sum =
      -2 * (placedActiveCount basis : Int) +
        (((termsAfter K [] (placed basis)).map Term.nondefPi).sum : Int) +
        (((termsAfter K [] (placed basis)).map Term.defectResidual).sum : Int) := by
  have hsum : ((termsAfter K [] (placed basis)).map Term.residual).sum =
      (((termsAfter K [] (placed basis)).map Term.nondefPi).sum : Int) +
        (((termsAfter K [] (placed basis)).map Term.defectResidual).sum : Int) := by
    induction termsAfter K [] (placed basis) with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, Term.residual_decompose,
        Nat.cast_add] at ⊢
      rw [ih]
      ring
  rw [hsum]
  ring

set_option maxHeartbeats 6000000 in
private theorem placed_residual_constant (basis : Pair → Option (V × V))
    (usePosition : Bool) :
    let R := -2 * (placedActiveCount basis : Int) +
      ((termsAfter K [] (placed basis)).map Term.residual).sum
    let d := (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum : Int) +
      2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)
    2 * R ≤ (if usePosition then 56 else 66) * d ∧
      (usePosition = true → 1 ≤ d → R ≤ 28 * d - 4 ∧ R ≤ 29 * d - 12 ∧
        R ≤ 30 * d - 13) := by
  let ms := searchOrder.map (placedBothCount (K := K) basis)
  let m := placedActiveCount basis
  let n₁ := ((stepsAfter K [] (placed basis)).map
    fun s => s.kind.singleBit).sum
  let R := -2 * (m : Int) +
    ((termsAfter K [] (placed basis)).map Term.residual).sum
  have hprof : Profile searchOrder ms := by
    change Profile searchOrder
      (searchOrder.map (placedBothCount (K := K) basis))
    exact placed_profile (K := K) basis
  have hm : m ≤ 28 := by
    have hlen : allowed.length = 28 := by decide
    unfold m placedActiveCount
    have h := List.countP_le_length (p := fun e => (basis e).isSome) (l := allowed)
    omega
  have hcounts := stepsAfter_kind_counts_partition (K := K) [] (placed basis)
  rw [placed_length_eq_activeCount] at hcounts
  have hbothTerms : bothCountAfter K [] (placed basis) =
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.bothBit).sum := by
    rw [bothCountAfter_eq_terms, stepsAfter]
    simp [List.map_map, Function.comp_def]
  have hboth : bothCountAfter K [] (placed basis) = ms.sum := by
    change bothCountAfter K [] (placed basis) =
      (searchOrder.map (placedBothCount (K := K) basis)).sum
    exact placed_both_count_after_eq_profile (K := K) basis
  have hbothstep : ((stepsAfter K [] (placed basis)).map
      fun s => s.kind.bothBit).sum = ms.sum := hbothTerms.symm.trans hboth
  rw [hbothstep] at hcounts
  have hnat : n₁ + ms.sum ≤ 2 * m := by
    dsimp [n₁, m]
    omega
  have hbound := placed_centered_residual_le_mixed_profile_of_penalty_identity
    (K := K) basis usePosition
  have hbound' := hbound
  change R ≤ -(m : Int) + score (placedChargeValue (K := K) basis usePosition) (fun _ => 0) searchOrder ms +
      ((ms.sum * (2 * m - (n₁ + ms.sum)) : Nat) : Int) +
      ((18 * n₁ : Nat) : Int) at hbound'
  have h18 : ((18 * n₁ : Nat) : Int) = 18 * (n₁ : Int) := by
    rw [Nat.cast_mul]
    norm_num
  rw [Nat.cast_mul, h18] at hbound'
  let q := placedNondefSlots (K := K) basis
  have hq : q + n₁ + ms.sum = 2 * m := by
    change 2 * m - (n₁ + ms.sum) + n₁ + ms.sum = 2 * m
    rw [Nat.add_assoc, Nat.sub_add_cancel hnat]
  have hmixed := profile_arithmetic usePosition hprof m n₁ q hm hq R hbound'
  have h30 : (1 : Int) ≤ (n₁ : Int) + 2 * (ms.sum : Int) →
      usePosition = true → R ≤ 30 * ((n₁ : Int) + 2 * (ms.sum : Int)) - 13 := by
    intro _ hpos
    have hbound'' := hbound'
    rw [hpos] at hbound''
    have hd1 : (1 : Int) ≤ (n₁ : Int) + 2 * (ms.sum : Int) := by omega
    exact positional_arithmetic30 hprof m n₁ q hm hq R hbound'' hd1
  have hboundP := placed_centered_residual_le_mixed_profile_of_penalty_identityP
    (K := K) basis
  have hboundP' := hboundP
  change R ≤ -(m : Int) + scoreP q (fun _ => 0) 0 searchOrder ms +
      ((ms.sum * (2 * m - (n₁ + ms.sum)) : Nat) : Int) +
      ((18 * n₁ : Nat) : Int) at hboundP'
  have hcombined : (1 : Int) ≤ (n₁ : Int) + 2 * (ms.sum : Int) →
      usePosition = true → R ≤ 28 * ((n₁ : Int) + 2 * (ms.sum : Int)) - 4 ∧
        R ≤ 29 * ((n₁ : Int) + 2 * (ms.sum : Int)) - 12 ∧
        R ≤ 30 * ((n₁ : Int) + 2 * (ms.sum : Int)) - 13 := by
    intro hd1 _hpos
    have hboundP'' : R ≤ -(m : Int) + scoreP q (fun _ => 0) 0 searchOrder ms +
        (ms.sum : Int) * q + 18 * (n₁ : Int) := by
      have hqeq : (2 * m - (n₁ + ms.sum) : Nat) = q := by omega
      rw [hqeq] at hboundP'
      have hcast : ((ms.sum * q : Nat) : Int) = (ms.sum : Int) * (q : Int) := by
        rw [Nat.cast_mul]
      rw [hcast, h18] at hboundP'
      exact hboundP'
    exact combined_arithmetic hprof m n₁ q hm hq R hboundP'' hd1
  have hcastn₁ : (n₁ : Int) =
      ((stepsAfter K [] (placed basis)).map
        fun s => (s.kind.singleBit : Int)).sum := by
    dsimp [n₁]
    induction stepsAfter K [] (placed basis) with
    | nil => rfl
    | cons s ss ih => simp [ih]
  rw [← hcastn₁]
  exact ⟨hmixed.1, fun hpos hd => ⟨(hcombined hd hpos).1, (hcombined hd hpos).2.1, (hcombined hd hpos).2.2⟩⟩

set_option maxHeartbeats 2000000 in
theorem placed_residual_constant_33 (basis : Pair → Option (V × V)) :
    -2 * (placedActiveCount basis : Int) +
        ((termsAfter K [] (placed basis)).map Term.residual).sum ≤
      33 * ((((stepsAfter K [] (placed basis)).map
        fun s => s.kind.singleBit).sum : Int) +
        2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) := by
  let R := -2 * (placedActiveCount basis : Int) +
    ((termsAfter K [] (placed basis)).map Term.residual).sum
  let d := (((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum : Int) +
    2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)
  have h : 2 * R ≤ 66 * d :=
    (placed_residual_constant (K := K) basis false).1
  change R ≤ 33 * d
  omega

theorem placed_residual_constant_28 (basis : Pair → Option (V × V)) :
    -2 * (placedActiveCount basis : Int) +
        ((termsAfter K [] (placed basis)).map Term.residual).sum ≤
      28 * ((((stepsAfter K [] (placed basis)).map
        fun s => s.kind.singleBit).sum : Int) +
        2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) := by
  let R : Int := -2 * (placedActiveCount basis : Int) +
    ((termsAfter K [] (placed basis)).map Term.residual).sum
  let d : Int := (((stepsAfter K [] (placed basis)).map
    fun s => s.kind.singleBit).sum : Int) +
    2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)
  have h : 2 * R ≤ 56 * d := (placed_residual_constant (K := K) basis true).1
  change R ≤ 28 * d
  omega

theorem placed_residual_ratio_57_2 (basis : Pair → Option (V × V)) :
    2 * (-2 * (placedActiveCount basis : Int) +
        ((termsAfter K [] (placed basis)).map Term.residual).sum) ≤
      57 * ((((stepsAfter K [] (placed basis)).map
        fun s => s.kind.singleBit).sum : Int) +
        2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) := by
  have h := (placed_residual_constant (K := K) basis true).1
  let d : Int := (((stepsAfter K [] (placed basis)).map
        fun s => s.kind.singleBit).sum : Int) +
        2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)
  have hs (steps : List Step) : 0 ≤ (steps.map fun s => (s.kind.singleBit : Int)).sum := by
    induction steps with
    | nil => decide
    | cons s steps ih =>
      simpa using add_nonneg (Int.natCast_nonneg s.kind.singleBit) ih
  have hd : 0 ≤ d := add_nonneg (hs _) (mul_nonneg (by decide) (Int.natCast_nonneg _))
  change _ ≤ 56 * d at h
  change _ ≤ 57 * d
  omega

theorem placed_nondirect_exponent_transfer_33
    (basis : Pair → Option (V × V)) (D : Int) (hD : 33 ≤ D)
    (hd : 1 ≤
      (((stepsAfter K [] (placed basis)).map
        fun s => s.kind.singleBit).sum : Int) +
        2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) :
    -D * ((((stepsAfter K [] (placed basis)).map
      fun s => s.kind.singleBit).sum : Int) +
      2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) +
        (-2 * (placedActiveCount basis : Int) +
          ((termsAfter K [] (placed basis)).map Term.residual).sum) ≤
      -D + 33 := by
  let d : Int := (((stepsAfter K [] (placed basis)).map
      fun s => s.kind.singleBit).sum : Int) +
      2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)
  let R : Int := -2 * (placedActiveCount basis : Int) +
      ((termsAfter K [] (placed basis)).map Term.residual).sum
  have hd' : 1 ≤ d := by
    exact hd
  have hR : R ≤ 33 * d := by
    change -2 * (placedActiveCount basis : Int) +
        ((termsAfter K [] (placed basis)).map Term.residual).sum ≤
      33 * ((((stepsAfter K [] (placed basis)).map
        fun s => s.kind.singleBit).sum : Int) +
        2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int))
    exact placed_residual_constant_33 (K := K) basis
  have h := exponent_transfer D d R hD hd' hR
  change -D * ((((stepsAfter K [] (placed basis)).map
      fun s => s.kind.singleBit).sum : Int) +
      2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) +
        (-2 * (placedActiveCount basis : Int) +
          ((termsAfter K [] (placed basis)).map Term.residual).sum) ≤
      -D + 33
  simpa only [d, R, List.map_map, Function.comp_def] using h

theorem placed_nondirect_exponent_transfer_20
    (basis : Pair → Option (V × V)) (D : Int) (hD : 29 ≤ D)
    (hd : 1 ≤
      (((stepsAfter K [] (placed basis)).map
        fun s => s.kind.singleBit).sum : Int) +
        2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) :
    -D * ((((stepsAfter K [] (placed basis)).map
      fun s => s.kind.singleBit).sum : Int) +
      2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) +
        (-2 * (placedActiveCount basis : Int) +
          ((termsAfter K [] (placed basis)).map Term.residual).sum) ≤
      -D + 20 := by
  exact exponent_transfer_20 D _ _ hD hd (by linarith [((placed_residual_constant (K := K) basis true).2 rfl hd).2.1])

theorem placed_nondirect_exponent_transfer_29_17
    (basis : Pair → Option (V × V)) (D : Int) (hD : 29 ≤ D)
    (hd : 1 ≤
      (((stepsAfter K [] (placed basis)).map
        fun s => s.kind.singleBit).sum : Int) +
        2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) :
    -D * ((((stepsAfter K [] (placed basis)).map
      fun s => s.kind.singleBit).sum : Int) +
      2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) +
        (-2 * (placedActiveCount basis : Int) +
          ((termsAfter K [] (placed basis)).map Term.residual).sum) ≤
      -D + 17 := by
  exact exponent_transfer_29_17 D _ _ hD hd
    ((placed_residual_constant (K := K) basis true).2 rfl hd).2.1

theorem placed_nondirect_exponent_transfer_22
    (basis : Pair → Option (V × V)) (D : Int) (hD : 29 ≤ D)
    (hd : 1 ≤
      (((stepsAfter K [] (placed basis)).map
        fun s => s.kind.singleBit).sum : Int) +
        2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) :
    -D * ((((stepsAfter K [] (placed basis)).map
      fun s => s.kind.singleBit).sum : Int) +
      2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) +
        (-2 * (placedActiveCount basis : Int) +
          ((termsAfter K [] (placed basis)).map Term.residual).sum) ≤
      -D + 22 := by
  have h := placed_nondirect_exponent_transfer_20 (K := K) basis D hD hd
  exact h.trans (by omega)

theorem placed_nondirect_exponent_transfer_27
    (basis : Pair → Option (V × V)) (D : Int) (hD : 28 ≤ D)
    (hd : 1 ≤
      (((stepsAfter K [] (placed basis)).map
        fun s => s.kind.singleBit).sum : Int) +
        2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) :
    -D * ((((stepsAfter K [] (placed basis)).map
      fun s => s.kind.singleBit).sum : Int) +
      2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) +
        (-2 * (placedActiveCount basis : Int) +
          ((termsAfter K [] (placed basis)).map Term.residual).sum) ≤
      -D + 27 := by
  have h28 := ((placed_residual_constant (K := K) basis true).2 rfl hd).1
  exact exponent_transfer_27 D _ _ hD hd (by linarith)

theorem placed_nondirect_exponent_transfer_26
    (basis : Pair → Option (V × V)) (D : Int) (hD : 28 ≤ D)
    (hd : 1 ≤
      (((stepsAfter K [] (placed basis)).map
        fun s => s.kind.singleBit).sum : Int) +
        2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) :
    -D * ((((stepsAfter K [] (placed basis)).map
      fun s => s.kind.singleBit).sum : Int) +
      2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) +
        (-2 * (placedActiveCount basis : Int) +
          ((termsAfter K [] (placed basis)).map Term.residual).sum) ≤
      -D + 26 := by
  exact exponent_transfer_26 D _ _ hD hd (by linarith [((placed_residual_constant (K := K) basis true).2 rfl hd).1])

theorem placed_nondirect_exponent_transfer_24
    (basis : Pair → Option (V × V)) (D : Int) (hD : 28 ≤ D)
    (hd : 1 ≤
      (((stepsAfter K [] (placed basis)).map
        fun s => s.kind.singleBit).sum : Int) +
        2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) :
    -D * ((((stepsAfter K [] (placed basis)).map
      fun s => s.kind.singleBit).sum : Int) +
      2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) +
        (-2 * (placedActiveCount basis : Int) +
          ((termsAfter K [] (placed basis)).map Term.residual).sum) ≤
      -D + 24 := by
  exact exponent_transfer_24 D _ _ hD hd
    ((placed_residual_constant (K := K) basis true).2 rfl hd).1

theorem placed_nondirect_exponent_transfer_17
    (basis : Pair → Option (V × V)) (D : Int) (hD : 30 ≤ D)
    (hd : 1 ≤
      (((stepsAfter K [] (placed basis)).map
        fun s => s.kind.singleBit).sum : Int) +
        2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) :
    -D * ((((stepsAfter K [] (placed basis)).map
      fun s => s.kind.singleBit).sum : Int) +
      2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) +
        (-2 * (placedActiveCount basis : Int) +
          ((termsAfter K [] (placed basis)).map Term.residual).sum) ≤
      -D + 17 := by
  exact exponent_transfer_17 D _ _ hD hd ((placed_residual_constant (K := K) basis true).2 rfl hd).2.2

theorem placed_defect_profile_identity (basis : Pair → Option (V × V)) :
    ((stepsAfter K [] (placed basis)).map
      (fun s => s.kind.l₁ + s.kind.l₂)).sum -
        2 * finrank K (spanPrefix K allPairs (placed basis)) =
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
        2 * (searchOrder.map (placedBothCount (K := K) basis)).sum := by
  rw [placed_defect_formula, ← placed_profile_sum]

end

end Sidorenko
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


