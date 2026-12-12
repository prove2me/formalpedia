-- Prove2me | Definitions.hex_98.hex_94.Def_SidSequence
-- name    : SidSequence
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T16:08:54.148166+00:00
-- url     : https://prove2.me/theorems/9894da7e-d7ab-5e7a-9b6e-7d8f132ccdc2
-- title:
--   Sidorenko residual module Sequence
-- statement:
--   Module `Sequence` of the Sidorenko residual certificate (35-vertex example, rank budget and ordering), published as supporting definitions for the placed-residual theorems. Source mvp593/math sidorenko, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math sidorenko/Sidorenko/Sequence.lean (Apache-2.0).

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Definitions.hex_f2.hex_f9.Def_SidRank
import Definitions.hex_6c.hex_51.Def_SidReverse

namespace Sidorenko

/-- Convert the three independence indicators to the original five classes. -/
def TypeStep.classify (t : TypeStep) : Kind :=
  if t.g = 1 then .global else
  if t.l₁ = 1 then (if t.l₂ = 1 then .both else .left)
  else if t.l₂ = 1 then .right else .quiet

theorem TypeStep.classify_bits (t : TypeStep) (hg : t.g ≤ 1)
    (hl : t.l₁ ≤ 1) (hr : t.l₂ ≤ 1) (hgl : t.g ≤ t.l₁) (hgr : t.g ≤ t.l₂) :
    t.classify.g = t.g ∧ t.classify.l₁ = t.l₁ ∧ t.classify.l₂ = t.l₂ := by
  obtain ⟨g,l,r⟩ := t
  change g ≤ 1 at hg
  change l ≤ 1 at hl
  change r ≤ 1 at hr
  change g ≤ l at hgl
  change g ≤ r at hgr
  have h₁ : g = 0 ∨ g = 1 := by omega
  have h₂ : l = 0 ∨ l = 1 := by omega
  have h₃ : r = 0 ∨ r = 1 := by omega
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;>
    first | omega | decide

section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem typeOf_bits (xs : List (Entry V)) (e : Pair) (x : V) :
    let t := typeOf K xs e x
    t.classify.g = t.g ∧ t.classify.l₁ = t.l₁ ∧ t.classify.l₂ = t.l₂ := by
  have ⟨hl,hr⟩ := global_le_local (K := K) xs e x
  exact TypeStep.classify_bits _ (indicator_le_one _ _) (indicator_le_one _ _)
    (indicator_le_one _ _) hl hr

open Module

/-- All dimensions appearing at the corresponding step in Arun's exponent. -/
structure Term where
  step : Step
  w : Nat
  v₁ : Nat
  v₂ : Nat
  pi : Nat

noncomputable def termOf (K : Type*) [Field K] [Module K V]
    (e : Pair) (x : V) (xs : List (Entry V)) : Term :=
  let A := spanPrefix K (touches e.1) xs
  let B := spanPrefix K (touches e.2) xs
  ⟨⟨e, (typeOf K xs e x).classify⟩, finrank K (spanPrefix K allPairs xs),
    finrank K A, finrank K B, finrank K (A ⊓ B : Submodule K V)⟩

noncomputable def terms (K : Type*) [Field K] [Module K V] : List (Entry V) → List Term
  | [] => []
  | (e,x) :: xs => termOf K e x xs :: terms K xs

/-- Terms for a later block, retaining the earlier base in every independence
and rank test. -/
noncomputable def termsAfter (K : Type*) [Field K] [Module K V]
    (base : List (Entry V)) : List (Entry V) → List Term
  | [] => []
  | (e,x) :: xs => termOf K e x (xs ++ base) :: termsAfter K base xs

noncomputable def stepsAfter (K : Type*) [Field K] [Module K V]
    (base : List (Entry V)) (xs : List (Entry V)) : List Step :=
  (termsAfter K base xs).map Term.step

theorem termsAfter_append (base xs ys : List (Entry V)) :
    termsAfter K base (xs ++ ys) =
      termsAfter K (ys ++ base) xs ++ termsAfter K base ys := by
  induction xs with
  | nil => simp [termsAfter]
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    simp [termsAfter, ih, List.append_assoc]

theorem stepsAfter_append (base xs ys : List (Entry V)) :
    stepsAfter K base (xs ++ ys) =
      stepsAfter K (ys ++ base) xs ++ stepsAfter K base ys := by
  simp [stepsAfter, termsAfter_append, List.map_append]

theorem termsAfter_length (base xs : List (Entry V)) :
    (termsAfter K base xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons ex xs ih => simp [termsAfter, ih]

theorem stepsAfter_length (base xs : List (Entry V)) :
    (stepsAfter K base xs).length = xs.length := by
  simp [stepsAfter, termsAfter_length]

theorem kind_counts_partition (xs : List Step) :
    (xs.map fun s => s.kind.g).sum +
      (xs.map fun s => s.kind.quietBit).sum +
      (xs.map fun s => s.kind.singleBit).sum +
      (xs.map fun s => s.kind.bothBit).sum = xs.length := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hp := Kind.partition s.kind
    omega

theorem stepsAfter_kind_counts_partition (base xs : List (Entry V)) :
    ((stepsAfter K base xs).map fun s => s.kind.g).sum +
      ((stepsAfter K base xs).map fun s => s.kind.quietBit).sum +
      ((stepsAfter K base xs).map fun s => s.kind.singleBit).sum +
      ((stepsAfter K base xs).map fun s => s.kind.bothBit).sum = xs.length := by
  have h := kind_counts_partition (stepsAfter K base xs)
  have hlen := stepsAfter_length (K := K) base xs
  rw [hlen] at h
  exact h

theorem stepsAfter_edge_map (base xs : List (Entry V)) :
    (stepsAfter K base xs).map Step.edge = xs.map Prod.fst := by
  simp only [stepsAfter, List.map_map]
  induction xs with
  | nil => rfl
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    simp [termsAfter, termOf, ih]

theorem stepsAfter_incident_sum (base xs : List (Entry V)) (a : Point) :
    ((stepsAfter K base xs).map (fun s => incident a s.edge)).sum =
      (xs.map fun ex => incident a ex.1).sum := by
  calc
    _ = (((stepsAfter K base xs).map Step.edge).map (fun e => incident a e)).sum := by
      simp only [List.map_map, Function.comp_def]
    _ = ((xs.map Prod.fst).map (fun e => incident a e)).sum := by
      rw [stepsAfter_edge_map]
    _ = _ := by simp [List.map_map, Function.comp_def]

theorem stepsAfter_own_count (base xs : List (Entry V)) (e : Pair) :
    ((stepsAfter K base xs).map (fun s => own e s.edge)).sum =
      xs.countP (fun ex => e = ex.1) := by
  calc
    _ = (((stepsAfter K base xs).map Step.edge).map (own e)).sum := by
      simp only [List.map_map, Function.comp_def]
    _ = ((xs.map Prod.fst).map (own e)).sum := by rw [stepsAfter_edge_map]
    _ = _ := by
      rw [countP_eq_map_indicator]
      simp only [List.map_map, Function.comp_def]
      change (xs.map (fun z => own e z.1)).sum =
        (xs.map (fun z => if decide (e = z.1) = true then 1 else 0)).sum
      simp [own, decide_eq_true_eq]

theorem placed_both_edge_count_le_two (basis : Pair → Option (V × V)) (e : Pair) :
    (stepsAfter K [] (placed basis)).countP
      (fun s => s.edge = e && s.kind.bothBit = 1) ≤ 2 := by
  have hsub : (stepsAfter K [] (placed basis)).countP
      (fun s => s.edge = e && s.kind.bothBit = 1) ≤
      (stepsAfter K [] (placed basis)).countP (fun s => s.edge = e) := by
    induction stepsAfter K [] (placed basis) with
    | nil => simp
    | cons s ss ih =>
      simp only [List.countP_cons]
      by_cases he : s.edge = e <;> by_cases hb : s.kind.bothBit = 1 <;>
        simp [he, hb, ih] <;> omega
  have hedge : (stepsAfter K [] (placed basis)).countP (fun s => s.edge = e) =
      (placed basis).countP (fun ex => ex.1 = e) := by
    rw [countP_eq_map_indicator]
    have hown := stepsAfter_own_count (K := K) [] (placed basis) e
    simp [own, eq_comm] at hown ⊢
    exact hown
  calc
    _ ≤ (stepsAfter K [] (placed basis)).countP (fun s => s.edge = e) := hsub
    _ = (placed basis).countP (fun ex => ex.1 = e) := hedge
    _ ≤ 2 := placed_pair_slots basis e

theorem stepsAfter_ordered_of_split (basis : Pair → Option (V × V))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis) :
    ∀ s ∈ stepsAfter K ((e,x) :: base) later, s.edge.1 < s.edge.2 := by
  intro s hs
  have hm : s.edge ∈ (stepsAfter K ((e,x) :: base) later).map Step.edge :=
    List.mem_map.mpr ⟨s, hs, rfl⟩
  rw [stepsAfter_edge_map] at hm
  rcases List.mem_map.mp hm with ⟨ex, hex, hEdge⟩
  have hplaced : ex ∈ placed basis := by
    rw [← hseq]
    exact List.mem_append_left _ hex
  have hsorted := allowed_member_sorted ex.1
    (placed_member_edge_allowed basis ex hplaced)
  rw [hEdge] at hsorted
  exact hsorted

theorem termOf_eligibleOwn_bound (basis : Pair → Option (V × V))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis) :
    ((stepsAfter K ((e,x) :: base) later).map
      (eligibleOwn (termOf K e x base).step)).sum ≤ 1 := by
  let y := (termOf K e x base).step
  have hp : later.countP (fun ex => e = ex.1) ≤ 1 := by
    have htotal := placed_pair_slots basis e
    rw [← hseq] at htotal
    have htotal' : (later ++ (e,x) :: base).countP
        (fun ex => e = ex.1) ≤ 2 := by simpa [eq_comm] using htotal
    have hsplit : (later ++ (e,x) :: base).countP
        (fun ex => e = ex.1) = later.countP (fun ex => e = ex.1) +
          1 + base.countP (fun ex => e = ex.1) := by
      simp [List.countP_append, List.countP_cons]
      omega
    rw [hsplit] at htotal'
    omega
  have hle := map_sum_le (stepsAfter K ((e,x) :: base) later)
    (eligibleOwn y) (fun s => own e s.edge) (fun s _ => by
      unfold eligibleOwn
      split
      · simp [y, termOf]
      · exact Nat.zero_le _)
  rw [stepsAfter_own_count] at hle
  exact hle.trans hp

theorem termOf_global_own_bound (basis : Pair → Option (V × V))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis)
    (hkind : (termOf K e x base).step.kind = .global) :
    ((stepsAfter K ((e,x) :: base) later).map
      (weight (termOf K e x base).step)).sum ≤ 1 := by
  have h := termOf_eligibleOwn_bound (K := K) basis e x base later hseq
  have hm : ∀ xs : List Step,
      (xs.map (weight (termOf K e x base).step)).sum =
        (xs.map (eligibleOwn (termOf K e x base).step)).sum := by
    intro xs
    induction xs with
    | nil => rfl
    | cons s xs ih =>
      simp [ih, global_weight_eq_eligibleOwn hkind]
  rw [hm]
  exact h

theorem termOf_local_split_caps (basis : Pair → Option (V × V))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis) :
    (termOf K e x base).v₁ + 1 +
        ((stepsAfter K ((e,x) :: base) later).map
          (fun s => incident e.1 s.edge)).sum ≤ 2 * degree e.1 ∧
      (termOf K e x base).v₂ + 1 +
        ((stepsAfter K ((e,x) :: base) later).map
          (fun s => incident e.2 s.edge)).sum ≤ 2 * degree e.2 := by
  have h1 := local_split_cap (K := K) basis e.1 later base e x hseq (by simp [touches])
  have h2 := local_split_cap (K := K) basis e.2 later base e x hseq (by simp [touches])
  have hc1 : later.countP (fun ex => touches e.1 ex.1) =
      ((stepsAfter K ((e,x) :: base) later).map
        (fun s => incident e.1 s.edge)).sum := by
    rw [countP_eq_map_indicator]
    rw [stepsAfter_incident_sum]
    simp [incident]
  have hc2 : later.countP (fun ex => touches e.2 ex.1) =
      ((stepsAfter K ((e,x) :: base) later).map
        (fun s => incident e.2 s.edge)).sum := by
    rw [countP_eq_map_indicator]
    rw [stepsAfter_incident_sum]
    simp [incident]
  constructor
  · rw [hc1] at h1
    simpa [termOf] using h1
  · rw [hc2] at h2
    simpa [termOf] using h2

theorem termOf_single_budget (basis : Pair → Option (V × V))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis)
    (hk : (termOf K e x base).step.kind = .left ∨
      (termOf K e x base).step.kind = .right) :
    (termOf K e x base).v₁ + (termOf K e x base).v₂ +
      ((stepsAfter K ((e,x) :: base) later).map
        (weight (termOf K e x base).step)).sum ≤ 23 := by
  have hc := termOf_local_split_caps (K := K) basis e x base later hseq
  have hcur : (e,x) ∈ placed basis := by
    rw [← hseq]
    exact List.mem_append_right _ (List.mem_cons_self)
  have he := placed_member_edge_allowed basis (e,x) hcur
  rcases hk with hl | hr
  · have h := single_budget (y := (termOf K e x base).step) he
      (stepsAfter K ((e,x) :: base) later)
      (termOf K e x base).v₁ (termOf K e x base).v₂
      (termOf K e x base).v₁ (a := e.1) (b := e.2)
      (Or.inl ⟨hl, rfl, rfl⟩) le_rfl
      (by omega) hc.1
    exact h
  · have h := single_budget (y := (termOf K e x base).step) he
      (stepsAfter K ((e,x) :: base) later)
      (termOf K e x base).v₂ (termOf K e x base).v₁
      (termOf K e x base).v₂ (a := e.2) (b := e.1)
      (Or.inr ⟨hr, rfl, rfl⟩) le_rfl
      (by omega) hc.2
    omega

/-- The per-step intersection rank estimate controls precisely the `pi`
coordinate stored in the candidate term. -/
theorem termOf_rank_bound (e : Pair) (x : V) (xs : List (Entry V)) :
    (termOf K e x xs).pi +
      growth K (fun f => touches e.1 f || touches e.2 f) allPairs xs ≤
        (termOf K e x xs).v₁ + (termOf K e x xs).v₂ := by
  simp only [termOf]
  rw [finrank_prefix (K := K) (p := touches e.1) xs,
    finrank_prefix (K := K) (p := touches e.2) xs]
  exact rank_bound (K := K) (a := e.1) (b := e.2) xs

theorem termOf_pi_le (e : Pair) (x : V) (xs : List (Entry V)) :
    (termOf K e x xs).pi ≤ (termOf K e x xs).v₁ + (termOf K e x xs).v₂ := by
  have h := termOf_rank_bound (K := K) e x xs
  omega

theorem termOf_classify_bits (e : Pair) (x : V) (xs : List (Entry V)) :
    (termOf K e x xs).step.kind.g = (typeOf K xs e x).g ∧
      (termOf K e x xs).step.kind.l₁ = (typeOf K xs e x).l₁ ∧
      (termOf K e x xs).step.kind.l₂ = (typeOf K xs e x).l₂ := by
  simp only [termOf]
  exact typeOf_bits xs e x

theorem termOf_localAt (e : Pair) (x : V) (xs : List (Entry V))
    (a : Point) (he : e.1 < e.2) :
    localAt (termOf K e x xs).step a =
      if touches a e then indicator (spanPrefix K (touches a) xs) x else 0 := by
  have hbits := termOf_classify_bits (K := K) e x xs
  by_cases ha : a = e.1
  · subst a
    have hne : e.1 ≠ e.2 := by
      intro h
      change e.1.val < e.2.val at he
      rw [h] at he
      exact Nat.lt_irrefl _ he
    have hlocal := (typeOf_bits (K := K) xs e x).2.1
    simpa [localAt, termOf, touches, typeOf, hne] using hlocal
  · by_cases hb : a = e.2
    · subst a
      have hne : e.2 ≠ e.1 := by omega
      have hlocal := (typeOf_bits (K := K) xs e x).2.2
      simpa [localAt, termOf, touches, typeOf, hne] using hlocal
    · have ht : touches a e = false := by simp [touches, ha, hb]
      simp [localAt, termOf, ha, hb, ht]

theorem growthAfter_eq_localAt (base xs : List (Entry V)) (a : Point)
    (hsorted : ∀ z ∈ xs, z.1.1 < z.1.2) :
    growthAfter K (touches a) (touches a) base xs =
      ((stepsAfter K base xs).map (fun s => localAt s a)).sum := by
  induction xs with
  | nil => simp [growthAfter, stepsAfter, termsAfter]
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    have he := hsorted (e,x) (by simp)
    have htail : ∀ z ∈ xs, z.1.1 < z.1.2 := fun z hz => hsorted z (by simp [hz])
    simp only [growthAfter, stepsAfter, termsAfter, List.map_cons, List.sum_cons]
    rw [termOf_localAt (K := K) e x (xs ++ base) a he]
    rw [ih htail]
    simp only [stepsAfter]
    omega

theorem growthAfter_eq_globalCharge (p : Pair → Bool) (base xs : List (Entry V)) :
    growthAfter K p allPairs base xs =
      ((stepsAfter K base xs).map (fun s => if p s.edge then s.kind.g else 0)).sum := by
  induction xs with
  | nil => simp [growthAfter, stepsAfter, termsAfter]
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    simp only [growthAfter, stepsAfter, termsAfter, List.map_cons, List.sum_cons]
    rw [ih]
    have hb := (typeOf_bits (K := K) (xs ++ base) e x).1
    have hhead : (if p e then indicator (spanPrefix K allPairs (xs ++ base)) x else 0) =
        (if p e then (termOf K e x (xs ++ base)).step.kind.g else 0) := by
      have h := congrArg (fun n => if p e then n else 0) hb
      simpa [termOf, typeOf] using h.symm
    rw [hhead]
    rw [show (termOf K e x (xs ++ base)).step.edge = e by rfl]
    simp only [stepsAfter, List.map_map, Function.comp_def]
    omega

theorem termOf_localCharge_sum (e : Pair) (x : V) (xs : List (Entry V))
    (hsorted : ∀ z ∈ xs, z.1.1 < z.1.2) :
    (termOf K e x xs).v₁ + (termOf K e x xs).v₂ =
      ((stepsAfter K [] xs).map (fun s => localCharge s e)).sum := by
  have hleft : (termOf K e x xs).v₁ =
      ((stepsAfter K [] xs).map (fun s => localAt s e.1)).sum := by
    have hrank := finrank_prefix (K := K) (p := touches e.1) xs
    have hlocal := growthAfter_eq_localAt (K := K) [] xs e.1 hsorted
    calc
      (termOf K e x xs).v₁ = growth K (touches e.1) (touches e.1) xs := by
        simpa [termOf] using hrank
      _ = growthAfter K (touches e.1) (touches e.1) [] xs :=
        growth_eq_growthAfter_nil (K := K) (touches e.1) (touches e.1) xs
      _ = _ := hlocal
  have hright : (termOf K e x xs).v₂ =
      ((stepsAfter K [] xs).map (fun s => localAt s e.2)).sum := by
    have hrank := finrank_prefix (K := K) (p := touches e.2) xs
    have hlocal := growthAfter_eq_localAt (K := K) [] xs e.2 hsorted
    calc
      (termOf K e x xs).v₂ = growth K (touches e.2) (touches e.2) xs := by
        simpa [termOf] using hrank
      _ = growthAfter K (touches e.2) (touches e.2) [] xs :=
        growth_eq_growthAfter_nil (K := K) (touches e.2) (touches e.2) xs
      _ = _ := hlocal
  rw [hleft, hright]
  have hadd := map_sum_add (stepsAfter K [] xs)
    (fun s => localAt s e.1) (fun s => localAt s e.2)
  simpa [localCharge] using hadd.symm

theorem stepsAfter_sorted (base xs : List (Entry V))
    (hsorted : ∀ z ∈ xs, z.1.1 < z.1.2) :
    ∀ s ∈ stepsAfter K base xs, s.edge.1 < s.edge.2 := by
  intro s hs
  have hmem : s.edge ∈ xs.map Prod.fst := by
    rw [← stepsAfter_edge_map (K := K) base xs]
    exact List.mem_map.mpr ⟨s, hs, rfl⟩
  obtain ⟨z, hz, he⟩ := List.mem_map.mp hmem
  rw [← he]
  exact hsorted z hz

theorem termOf_pi_le_reverseWeight (e : Pair) (x : V) (xs : List (Entry V))
    (he : e.1 < e.2) (hsorted : ∀ z ∈ xs, z.1.1 < z.1.2)
    (hn : (termOf K e x xs).step.kind.nondef = true) :
    (termOf K e x xs).pi ≤
      ((stepsAfter K [] xs).map (fun s => weight s (termOf K e x xs).step)).sum := by
  let t := (termOf K e x xs).step
  let p : Pair → Bool := fun f => touches e.1 f || touches e.2 f
  have hrank := termOf_rank_bound (K := K) e x xs
  have hlocal := termOf_localCharge_sum (K := K) e x xs hsorted
  have hglobal : growth K p allPairs xs =
      ((stepsAfter K [] xs).map (fun s => globalUnionCharge s e)).sum := by
    calc
      growth K p allPairs xs = growthAfter K p allPairs [] xs :=
        growth_eq_growthAfter_nil (K := K) p allPairs xs
      _ = ((stepsAfter K [] xs).map (fun s => if p s.edge then s.kind.g else 0)).sum :=
        growthAfter_eq_globalCharge (K := K) p [] xs
      _ = ((stepsAfter K [] xs).map (fun s => globalUnionCharge s e)).sum := by
        simp [globalUnionCharge, p]
  have hcharge := map_sum_le (stepsAfter K [] xs)
      (fun s => localCharge s e)
      (fun s => weight s t + globalUnionCharge s e)
      (by
        intro s hs
        exact localCharge_le_weight_add_global
          (stepsAfter_sorted (K := K) [] xs hsorted s hs) he hn)
  have hsplit := map_sum_add (stepsAfter K [] xs)
      (fun s => weight s t) (fun s => globalUnionCharge s e)
  rw [hsplit] at hcharge
  rw [← hlocal, ← hglobal] at hcharge
  have h : (termOf K e x xs).pi + growth K p allPairs xs ≤
      (termOf K e x xs).v₁ + (termOf K e x xs).v₂ := hrank
  simpa [t] using (show (termOf K e x xs).pi ≤
    ((stepsAfter K [] xs).map (fun s => weight s t)).sum from by omega)

def Term.nondefPi (t : Term) : Nat := if t.step.kind.nondef then t.pi else 0

def reverseWeightTotal : List Step → Nat
  | [] => 0
  | target :: sources =>
      (sources.map fun source => weight source target).sum + reverseWeightTotal sources

theorem reverseWeightTotal_append_single (xs : List Step) (source : Step) :
    reverseWeightTotal (xs ++ [source]) =
      reverseWeightTotal xs + (xs.map fun target => weight source target).sum := by
  induction xs with
  | nil => simp [reverseWeightTotal]
  | cons target xs ih =>
    simp only [List.cons_append, reverseWeightTotal]
    rw [ih]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      List.map_nil, List.sum_nil, Nat.add_zero, Nat.zero_add]
    omega

def crossWeight (targets sources : List Step) : Nat :=
  (sources.map fun source =>
    (targets.map fun target => weight source target).sum).sum

theorem reverseWeightTotal_append (targets sources : List Step) :
    reverseWeightTotal (targets ++ sources) =
      reverseWeightTotal targets + reverseWeightTotal sources +
        crossWeight targets sources := by
  induction sources generalizing targets with
  | nil => simp [crossWeight, reverseWeightTotal]
  | cons source sources ih =>
    rw [show targets ++ source :: sources = (targets ++ [source]) ++ sources by simp]
    rw [ih (targets := targets ++ [source])]
    rw [reverseWeightTotal_append_single]
    simp only [crossWeight, reverseWeightTotal, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
      Nat.add_zero, Nat.zero_add, map_sum_add]
    omega

theorem crossWeight_le_sum (targets sources : List Step) (cap : Step → Nat)
    (h : ∀ source ∈ sources,
      ((targets.map fun target => weight source target).sum) ≤ cap source) :
    crossWeight targets sources ≤ (sources.map cap).sum := by
  unfold crossWeight
  apply map_sum_le
  intro source hs
  exact h source hs

def globalCrossWeight (targets sources : List Step) : Nat :=
  (sources.map fun source => source.kind.g *
    (targets.map fun target => weight source target).sum).sum

def singleCrossWeight (targets sources : List Step) : Nat :=
  (sources.map fun source => source.kind.singleBit *
    (targets.map fun target => weight source target).sum).sum

def bothCrossWeight (targets sources : List Step) : Nat :=
  (sources.map fun source => source.kind.bothBit *
    (targets.map fun target => weight source target).sum).sum

theorem crossWeight_type_split (targets sources : List Step) :
    crossWeight targets sources = globalCrossWeight targets sources +
      singleCrossWeight targets sources + bothCrossWeight targets sources := by
  have hsource (source : Step) :
      (targets.map fun target => weight source target).sum =
        source.kind.g * (targets.map fun target => weight source target).sum +
        source.kind.singleBit * (targets.map fun target => weight source target).sum +
        source.kind.bothBit * (targets.map fun target => weight source target).sum := by
    cases hk : source.kind <;>
      simp [Kind.g, Kind.singleBit, Kind.bothBit, Kind.nondef, weight, hk]
  unfold crossWeight globalCrossWeight singleCrossWeight bothCrossWeight
  rw [← map_sum_add, ← map_sum_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro source hs
  exact hsource source

def globalReverseWeightTotal : List Step → Nat
  | [] => 0
  | target :: sources => globalCrossWeight [target] sources +
      globalReverseWeightTotal sources

def singleReverseWeightTotal : List Step → Nat
  | [] => 0
  | target :: sources => singleCrossWeight [target] sources +
      singleReverseWeightTotal sources

def bothReverseWeightTotal : List Step → Nat
  | [] => 0
  | target :: sources => bothCrossWeight [target] sources +
      bothReverseWeightTotal sources

theorem reverseWeightTotal_type_split (xs : List Step) :
    reverseWeightTotal xs = globalReverseWeightTotal xs +
      singleReverseWeightTotal xs + bothReverseWeightTotal xs := by
  induction xs with
  | nil => rfl
  | cons target sources ih =>
    have hcross := crossWeight_type_split [target] sources
    have hcross' : (sources.map fun source => weight source target).sum =
        globalCrossWeight [target] sources + singleCrossWeight [target] sources +
          bothCrossWeight [target] sources := by
      simpa [crossWeight] using hcross
    simp only [reverseWeightTotal, globalReverseWeightTotal,
      singleReverseWeightTotal, bothReverseWeightTotal]
    rw [hcross']
    omega

theorem globalCrossWeight_singleton_le_one {target : Step} {sources : List Step}
    (hcount : (target :: sources).countP (fun s => s.edge == target.edge) ≤ 2) :
    globalCrossWeight [target] sources ≤ 1 := by
  have hpoint (source : Step) : source.kind.g * weight source target ≤
      (if source.edge == target.edge then 1 else 0) := by
    cases hk : source.kind with
    | global =>
      rw [global_weight_eq_eligibleOwn hk]
      by_cases hn : target.kind.nondef = true <;>
        by_cases he : source.edge = target.edge <;>
        simp [Kind.g, eligibleOwn, own, hk, hn, he]
    | quiet => simp [Kind.g, hk]
    | left => simp [Kind.g, hk]
    | right => simp [Kind.g, hk]
    | both => simp [Kind.g, hk]
  have hsum := map_sum_le sources
    (fun source => source.kind.g * weight source target)
    (fun source => if source.edge == target.edge then 1 else 0)
    (by intro source hs; exact hpoint source)
  have hcount' : sources.countP (fun s => s.edge == target.edge) ≤ 1 := by
    have h := hcount
    simp only [List.countP_cons] at h
    have heq : (target.edge == target.edge) = true := by simp
    simp [heq] at h
    omega
  have hindicator := countP_eq_map_indicator
    (fun source : Step => source.edge == target.edge) sources
  unfold globalCrossWeight
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  calc
    _ ≤ (sources.map fun source => if source.edge == target.edge then 1 else 0).sum := hsum
    _ = sources.countP (fun s => s.edge == target.edge) := hindicator.symm
    _ ≤ 1 := hcount'

theorem globalCrossWeight_le_count (targets sources : List Step) :
    globalCrossWeight targets sources ≤
      targets.length * (sources.map fun s => s.kind.g).sum := by
  unfold globalCrossWeight
  calc
    _ ≤ (sources.map fun source => targets.length * source.kind.g).sum := by
      apply map_sum_le
      intro source hs
      cases hk : source.kind with
      | global =>
        have hone (target : Step) : weight source target ≤ 1 := by
          cases ht : target.kind <;>
            simp [weight, Kind.nondef, own, hk, ht] <;> split <;> omega
        have hweight : (targets.map fun target => weight source target).sum ≤ targets.length := by
          calc
            _ ≤ (targets.map fun _ => 1).sum := by
              apply map_sum_le
              intro target ht
              exact hone target
            _ = targets.length := by simp
        simpa [Kind.g, hk] using hweight
      | quiet => simp [Kind.g, hk]
      | left => simp [Kind.g, hk]
      | right => simp [Kind.g, hk]
      | both => simp [Kind.g, hk]
    _ = targets.length * (sources.map fun s => s.kind.g).sum := by
      induction sources with
      | nil => simp
      | cons source sources ih =>
        simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem globalReverseWeightTotal_append (targets sources : List Step) :
    globalReverseWeightTotal (targets ++ sources) =
      globalReverseWeightTotal targets + globalReverseWeightTotal sources +
        globalCrossWeight targets sources := by
  induction targets with
  | nil => simp [globalReverseWeightTotal, globalCrossWeight]
  | cons target targets ih =>
    change globalCrossWeight [target] (targets ++ sources) +
        globalReverseWeightTotal (targets ++ sources) = _
    rw [ih]
    have hx : globalCrossWeight [target] (targets ++ sources) =
        globalCrossWeight [target] targets + globalCrossWeight [target] sources := by
      simp [globalCrossWeight, List.map_append, List.sum_append]
    have hy : globalCrossWeight (target :: targets) sources =
        globalCrossWeight [target] sources + globalCrossWeight targets sources := by
      unfold globalCrossWeight
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      rw [map_sum_add]
      simp
    rw [hx, hy]
    simp only [globalReverseWeightTotal]
    omega

private theorem globalCrossWeight_eq_zero_of_disjoint
    (targets sources : List Step)
    (hdisj : ∀ target ∈ targets, ∀ source ∈ sources,
      target.edge ≠ source.edge) : globalCrossWeight targets sources = 0 := by
  unfold globalCrossWeight
  apply List.sum_eq_zero
  intro x hx
  rcases List.mem_map.mp hx with ⟨source, hs, rfl⟩
  cases hk : source.kind with
  | global =>
    have htargets : (targets.map fun target => weight source target).sum = 0 := by
      apply List.sum_eq_zero
      intro y hy
      rcases List.mem_map.mp hy with ⟨target, ht, rfl⟩
      have hne := hdisj target ht source hs
      simp [weight, Kind.nondef, own, hk, hne.symm]
    simp [hk, htargets]
  | quiet => simp [Kind.g, hk]
  | left => simp [Kind.g, hk]
  | right => simp [Kind.g, hk]
  | both => simp [Kind.g, hk]

inductive PairStepBlocks : List (List Step) → Prop
  | nil : PairStepBlocks []
  | cons {e : Pair} {block : List Step} {blocks : List (List Step)}
      (hlen : block.length ≤ 2)
      (hedge : ∀ s ∈ block, s.edge = e)
      (hdisj : ∀ s ∈ blocks.flatten, s.edge ≠ e)
      (htail : PairStepBlocks blocks) : PairStepBlocks (block :: blocks)

/-- The extra own-pair contribution in the reverse estimate for both-type
sources. It is separate from endpoint-neighbour contributions. -/
def bothOwnCrossWeight (targets sources : List Step) : Nat :=
  (sources.map fun source => source.kind.bothBit *
    (targets.map (eligibleOwn source)).sum).sum

def bothOwnReverseWeightTotal : List Step → Nat
  | [] => 0
  | target :: sources => bothOwnCrossWeight [target] sources +
      bothOwnReverseWeightTotal sources

theorem bothOwnReverseWeightTotal_append (targets sources : List Step) :
    bothOwnReverseWeightTotal (targets ++ sources) =
      bothOwnReverseWeightTotal targets + bothOwnReverseWeightTotal sources +
        bothOwnCrossWeight targets sources := by
  induction targets with
  | nil => simp [bothOwnReverseWeightTotal, bothOwnCrossWeight]
  | cons target targets ih =>
    change bothOwnCrossWeight [target] (targets ++ sources) +
        bothOwnReverseWeightTotal (targets ++ sources) = _
    rw [ih]
    have hx : bothOwnCrossWeight [target] (targets ++ sources) =
        bothOwnCrossWeight [target] targets + bothOwnCrossWeight [target] sources := by
      simp [bothOwnCrossWeight, List.map_append, List.sum_append]
    have hy : bothOwnCrossWeight (target :: targets) sources =
        bothOwnCrossWeight [target] sources + bothOwnCrossWeight targets sources := by
      unfold bothOwnCrossWeight
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      rw [map_sum_add]
      simp
    rw [hx, hy]
    simp only [bothOwnReverseWeightTotal]
    omega

theorem bothOwnCrossWeight_eq_zero_of_disjoint
    (targets sources : List Step)
    (hdisj : ∀ target ∈ targets, ∀ source ∈ sources,
      target.edge ≠ source.edge) : bothOwnCrossWeight targets sources = 0 := by
  unfold bothOwnCrossWeight
  apply List.sum_eq_zero
  intro x hx
  rcases List.mem_map.mp hx with ⟨source, hs, rfl⟩
  cases hk : source.kind with
  | global => simp [Kind.bothBit, hk]
  | quiet => simp [Kind.bothBit, hk]
  | left => simp [Kind.bothBit, hk]
  | right => simp [Kind.bothBit, hk]
  | both =>
    have hz : (targets.map (eligibleOwn source)).sum = 0 := by
      apply List.sum_eq_zero
      intro y hy
      rcases List.mem_map.mp hy with ⟨target, ht, rfl⟩
      have hne := hdisj target ht source hs
      simp [eligibleOwn, own, hne.symm]
    simp [Kind.bothBit, hk, hz]

def bothDoubleBlock (block : List Step) : Nat :=
  if block.length = 2 && block.all (fun s => s.kind == .both) then 1 else 0

def defectBlockIndicator (block : List Step) : Nat :=
  if block.length != 0 && !(block.all (fun s => s.kind.nondef)) then 1 else 0

theorem bothOwnReverseWeightTotal_pairBlock (e : Pair) (block : List Step)
    (hlen : block.length ≤ 2) (hedge : ∀ s ∈ block, s.edge = e) :
    bothOwnReverseWeightTotal block + bothDoubleBlock block ≤
      defectBlockIndicator block := by
  cases block with
  | nil => simp [bothOwnReverseWeightTotal, bothDoubleBlock, defectBlockIndicator]
  | cons s rest =>
    cases rest with
    | nil =>
      simp [bothOwnReverseWeightTotal, bothOwnCrossWeight, bothDoubleBlock,
        defectBlockIndicator]
    | cons t tail =>
      have htail : tail = [] := by
        cases tail with
        | nil => rfl
        | cons u us => simp at hlen
      subst tail
      have hst : s.edge = t.edge :=
        (hedge s (by simp)).trans (hedge t (by simp)).symm
      cases hs : s.kind <;> cases ht : t.kind <;>
        simp [bothOwnReverseWeightTotal, bothOwnCrossWeight, bothDoubleBlock,
          defectBlockIndicator, hs, ht, Kind.nondef, Kind.bothBit, eligibleOwn,
          own, hst] <;> omega

theorem bothDoubleBlock_eq_two_both_count (block : List Step)
    (hlen : block.length ≤ 2) :
    bothDoubleBlock block =
      if block.countP (fun s => s.kind.bothBit == 1) = 2 then 1 else 0 := by
  cases block with
  | nil => simp [bothDoubleBlock]
  | cons s rest =>
    cases rest with
    | nil =>
      cases hs : s.kind <;> simp [bothDoubleBlock, Kind.bothBit, hs]
    | cons t tail =>
      have htail : tail = [] := by
        cases tail with
        | nil => rfl
        | cons u us => simp at hlen
      subst tail
      cases hs : s.kind <;> cases ht : t.kind <;>
        simp [bothDoubleBlock, Kind.bothBit, hs, ht]

def bothDoubleBlocks (blocks : List (List Step)) : Nat :=
  (blocks.map bothDoubleBlock).sum

theorem bothDoubleBlocks_eq_two_countP {blocks : List (List Step)}
    (h : PairStepBlocks blocks) :
    bothDoubleBlocks blocks =
      blocks.countP (fun b => b.countP (fun s => s.kind.bothBit == 1) = 2) := by
  induction h with
  | nil => simp [bothDoubleBlocks]
  | @cons e block blocks hlen hedge hdisj htail ih =>
    simp only [bothDoubleBlocks, List.map_cons, List.sum_cons,
      List.countP_cons, bothDoubleBlock_eq_two_both_count (block := block) hlen]
    simp only [decide_eq_true_eq]
    have hi : (blocks.map bothDoubleBlock).sum =
        blocks.countP (fun b => b.countP (fun s => s.kind.bothBit == 1) = 2) := by
      simpa [bothDoubleBlocks] using ih
    omega

theorem bothOwnReverseWeightTotal_pairBlocks {blocks : List (List Step)}
    (h : PairStepBlocks blocks) :
    bothOwnReverseWeightTotal blocks.flatten + bothDoubleBlocks blocks ≤
      blocks.countP (fun b => b.length != 0 && !(b.all (fun s => s.kind.nondef))) := by
  induction h with
  | nil => simp [bothOwnReverseWeightTotal, bothDoubleBlocks]
  | @cons e block blocks hlen hedge hdisj htail ih =>
    have hlocal := bothOwnReverseWeightTotal_pairBlock e block hlen hedge
    have hcross : bothOwnCrossWeight block blocks.flatten = 0 := by
      apply bothOwnCrossWeight_eq_zero_of_disjoint
      intro s hs t ht heq
      have hs' := hedge s hs
      have ht' := hdisj t ht
      exact ht' (heq.symm.trans hs')
    rw [List.flatten_cons, bothOwnReverseWeightTotal_append, hcross]
    simp only [bothDoubleBlocks] at ih
    simp only [bothDoubleBlocks, List.map_cons, List.sum_cons, List.countP_cons]
    by_cases hd : block.length != 0 && !(block.all (fun s => s.kind.nondef))
    · simp [defectBlockIndicator, hd] at hlocal ⊢
      omega
    · simp [defectBlockIndicator, hd] at hlocal ⊢
      omega

theorem globalReverseWeightTotal_pairBlocks {blocks : List (List Step)}
    (h : PairStepBlocks blocks) :
    globalReverseWeightTotal blocks.flatten ≤ blocks.length := by
  induction h with
  | nil => simp [globalReverseWeightTotal]
  | @cons e block blocks hlen hedge hdisj htail ih =>
    have hblock : globalReverseWeightTotal block ≤ 1 := by
      cases block with
      | nil => simp [globalReverseWeightTotal]
      | cons s rest =>
        cases rest with
        | nil => simp [globalReverseWeightTotal, globalCrossWeight]
        | cons t rest =>
          have hrest : rest = [] := by
            cases rest with
            | nil => rfl
            | cons u us => simp at hlen
          subst rest
          have hst : s.edge = t.edge := by
            exact (hedge s (by simp)).trans (hedge t (by simp)).symm
          have hcount : (s :: [t]).countP (fun z => z.edge == s.edge) ≤ 2 := by
            simp [hst]
          have hc := globalCrossWeight_singleton_le_one (target := s) (sources := [t]) hcount
          simpa [globalReverseWeightTotal, globalCrossWeight] using hc
    have hcross : globalCrossWeight block blocks.flatten = 0 := by
      apply globalCrossWeight_eq_zero_of_disjoint
      intro s hs t ht
      intro heq
      have hs' := hedge s hs
      have ht' := hdisj t ht
      exact ht' (heq.symm.trans hs')
    rw [List.flatten_cons, globalReverseWeightTotal_append]
    rw [hcross]
    simp only [List.length_cons]
    omega

def reversePairEntries (basis : Pair → Option (V × V)) (es : List Pair) :
    List (Entry V) := es.flatMap fun e => (pairSlots basis e).reverse

noncomputable def contextualPairStepBlocks (basis : Pair → Option (V × V)) :
    List Pair → List (Entry V) → List (List Step)
  | [], _ => []
  | e :: es, base =>
      stepsAfter K (reversePairEntries basis es ++ base) ((pairSlots basis e).reverse) ::
        contextualPairStepBlocks basis es base

theorem contextualPairStepBlocks_flatten (basis : Pair → Option (V × V))
    (es : List Pair) (base : List (Entry V)) :
    (contextualPairStepBlocks (K := K) basis es base).flatten =
      stepsAfter K base (reversePairEntries basis es) := by
  induction es with
  | nil => simp [contextualPairStepBlocks, reversePairEntries, stepsAfter, termsAfter]
  | cons e es ih =>
    simp only [contextualPairStepBlocks, List.flatten_cons, reversePairEntries,
      List.flatMap_cons]
    rw [ih, stepsAfter_append]
    rfl

theorem reversePairEntries_edges_mem (basis : Pair → Option (V × V))
    {es : List Pair} {ex : Entry V}
    (h : ex ∈ reversePairEntries basis es) : ex.1 ∈ es := by
  rcases List.mem_flatMap.mp h with ⟨e, he, hslot⟩
  cases hb : basis e with
  | none => simp [reversePairEntries, pairSlots, hb] at hslot
  | some uw =>
    obtain ⟨u,w⟩ := uw
    simp [pairSlots, hb] at hslot
    rcases hslot with hslot | hslot <;> cases hslot <;> simpa using he

theorem contextualPairStepBlocks_edge_aligned (basis : Pair → Option (V × V))
    (es : List Pair) (base : List (Entry V)) :
    List.Forall₂ (fun e block => ∀ s ∈ block, s.edge = e) es
      (contextualPairStepBlocks (K := K) basis es base) := by
  induction es with
  | nil => exact List.Forall₂.nil
  | cons e es ih =>
      apply List.Forall₂.cons
      · intro s hs
        have hm : s.edge ∈
            (stepsAfter K (reversePairEntries basis es ++ base)
              ((pairSlots basis e).reverse)).map Step.edge :=
          List.mem_map.mpr ⟨s, hs, rfl⟩
        rw [stepsAfter_edge_map] at hm
        rcases List.mem_map.mp hm with ⟨ex, hex, hedge⟩
        have he : ex.1 = e := by
          cases hb : basis e with
          | none => simp [pairSlots, hb] at hex
          | some uw =>
            obtain ⟨u,w⟩ := uw
            simp [pairSlots, hb] at hex
            rcases hex with h | h <;> cases h <;> rfl
        exact hedge.symm.trans he
      · exact ih

theorem contextualPairStepBlocks_good (basis : Pair → Option (V × V))
    {es : List Pair} (base : List (Entry V)) (hnodup : es.Nodup) :
    PairStepBlocks (contextualPairStepBlocks (K := K) basis es base) := by
  induction es with
  | nil => exact PairStepBlocks.nil
  | cons e es ih =>
      have htail : es.Nodup := (List.nodup_cons.mp hnodup).2
      have hblocks := ih htail
      apply PairStepBlocks.cons (e := e)
      · simp [contextualPairStepBlocks, stepsAfter_length, List.length_reverse]
        cases hb : basis e with
        | none => simp [pairSlots, hb]
        | some uw => obtain ⟨u,w⟩ := uw; simp [pairSlots, hb]
      · intro s hs
        have hm : s.edge ∈
            (stepsAfter K (reversePairEntries basis es ++ base)
              ((pairSlots basis e).reverse)).map Step.edge :=
          List.mem_map.mpr ⟨s, hs, rfl⟩
        rw [stepsAfter_edge_map] at hm
        rcases List.mem_map.mp hm with ⟨ex, hex, hedge⟩
        have he : ex.1 = e := by
          cases hb : basis e with
          | none => simp [pairSlots, hb] at hex
          | some uw =>
            obtain ⟨u,w⟩ := uw
            simp [pairSlots, hb] at hex
            rcases hex with h | h <;> cases h <;> rfl
        exact hedge.symm.trans he
      · intro s hs
        have hflat := contextualPairStepBlocks_flatten (K := K) basis es base
        rw [hflat] at hs
        have hm : s.edge ∈ (stepsAfter K base (reversePairEntries basis es)).map Step.edge :=
          List.mem_map.mpr ⟨s, hs, rfl⟩
        rw [stepsAfter_edge_map] at hm
        rcases List.mem_map.mp hm with ⟨ex, hex, hedge⟩
        have hef := reversePairEntries_edges_mem basis hex
        have henot : e ∉ es := by
          intro he
          exact (List.nodup_cons.mp hnodup).1 he
        have hneq : ex.1 ≠ e := by
          intro hEq
          apply henot
          simpa [hEq] using hef
        intro hEq
        apply hneq
        calc
          ex.1 = s.edge := hedge
          _ = e := hEq
      · exact hblocks

theorem globalReverseWeightTotal_pairBlocks_nondef {blocks : List (List Step)}
    (h : PairStepBlocks blocks) :
    globalReverseWeightTotal blocks.flatten ≤
      blocks.countP (fun b => b.length != 0 && b.all (fun s => s.kind.nondef)) := by
  induction h with
  | nil => simp [globalReverseWeightTotal]
  | @cons e block blocks hlen hedge hdisj htail ih =>
    have hblock : globalReverseWeightTotal block ≤
        (if block.length != 0 && block.all (fun s => s.kind.nondef) then 1 else 0) := by
      cases block with
      | nil => simp [globalReverseWeightTotal]
      | cons s rest =>
        cases rest with
        | nil =>
          simp [globalReverseWeightTotal, globalCrossWeight]
        | cons t rest =>
          have hrest : rest = [] := by
            cases rest with
            | nil => rfl
            | cons u us => simp at hlen
          subst rest
          have hst : s.edge = t.edge :=
            (hedge s (by simp)).trans (hedge t (by simp)).symm
          cases hsK : s.kind <;> cases htK : t.kind <;>
            simp [globalReverseWeightTotal, globalCrossWeight, weight,
              Kind.g, Kind.nondef, own, hst, hsK, htK]
    have hcross : globalCrossWeight block blocks.flatten = 0 := by
      apply globalCrossWeight_eq_zero_of_disjoint
      intro s hs t ht heq
      have hs' := hedge s hs
      have ht' := hdisj t ht
      exact ht' (heq.symm.trans hs')
    rw [List.flatten_cons, globalReverseWeightTotal_append, hcross]
    simp only [List.countP_cons]
    by_cases hgood : block.length != 0 && block.all (fun s => s.kind.nondef)
    · simp [hgood] at hblock ⊢
      omega
    · simp [hgood] at hblock ⊢
      omega

theorem globalReverseWeightTotal_pairBlocks_nonempty {blocks : List (List Step)}
    (h : PairStepBlocks blocks) :
    globalReverseWeightTotal blocks.flatten ≤ blocks.countP (fun b => b.length != 0) := by
  induction h with
  | nil => simp [globalReverseWeightTotal]
  | @cons e block blocks hlen hedge hdisj htail ih =>
    have hblock : globalReverseWeightTotal block ≤
        (if block.length = 0 then 0 else 1) := by
      cases block with
      | nil => simp [globalReverseWeightTotal]
      | cons s rest =>
        cases rest with
        | nil => simp [globalReverseWeightTotal, globalCrossWeight]
        | cons t rest =>
          have hrest : rest = [] := by
            cases rest with
            | nil => rfl
            | cons u us => simp at hlen
          subst rest
          have hst : s.edge = t.edge := by
            exact (hedge s (by simp)).trans (hedge t (by simp)).symm
          have hcount : (s :: [t]).countP (fun z => z.edge == s.edge) ≤ 2 := by
            simp [hst]
          have hc := globalCrossWeight_singleton_le_one (target := s) (sources := [t]) hcount
          simpa [globalReverseWeightTotal, globalCrossWeight] using hc
    have hcross : globalCrossWeight block blocks.flatten = 0 := by
      apply globalCrossWeight_eq_zero_of_disjoint
      intro s hs t ht
      intro heq
      have hs' := hedge s hs
      have ht' := hdisj t ht
      exact ht' (heq.symm.trans hs')
    rw [List.flatten_cons, globalReverseWeightTotal_append]
    rw [hcross]
    simp only [List.countP_cons]
    by_cases hzero : block.length = 0
    · have hempty : block = [] := by
        cases block with
        | nil => rfl
        | cons s ss => simp at hzero
      subst block
      simp at hblock ⊢
      omega
    · simp [hzero] at hblock ⊢
      omega

theorem reversePairEntries_reverse_eq_placed (basis : Pair → Option (V × V)) :
    reversePairEntries basis allowed.reverse = placed basis := by
  unfold reversePairEntries placed
  induction allowed with
  | nil => rfl
  | cons e es ih =>
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.reverse_append]
    rw [ih]
    simp

theorem contextualPairStepBlocks_nonempty_count (basis : Pair → Option (V × V))
    (es : List Pair) (base : List (Entry V)) :
    (contextualPairStepBlocks (K := K) basis es base).countP
        (fun b => b.length != 0) = es.countP (fun e => (basis e).isSome) := by
  induction es with
  | nil => simp [contextualPairStepBlocks]
  | cons e es ih =>
    cases hb : basis e <;>
      simp [contextualPairStepBlocks, List.countP_cons, stepsAfter_length,
        pairSlots, List.length_reverse, hb, ih]

noncomputable def placedDefectPairCount (basis : Pair → Option (V × V)) : Nat :=
  (contextualPairStepBlocks (K := K) basis allowed.reverse []).countP
    (fun b => b.length != 0 && !(b.all (fun s => s.kind.nondef)))

theorem placed_both_own_pair_budget (basis : Pair → Option (V × V)) :
    bothOwnReverseWeightTotal (stepsAfter K [] (placed basis)) +
      bothDoubleBlocks (contextualPairStepBlocks (K := K) basis allowed.reverse []) ≤
      placedDefectPairCount (K := K) basis := by
  have hflat := contextualPairStepBlocks_flatten (K := K) basis allowed.reverse []
  have hnodup : allowed.reverse.Nodup := by
    simpa using (List.nodup_reverse.mpr allowed_nodup)
  have hgood := contextualPairStepBlocks_good (K := K) basis [] hnodup
  rw [reversePairEntries_reverse_eq_placed] at hflat
  rw [← hflat]
  exact bothOwnReverseWeightTotal_pairBlocks hgood

private theorem pairBlock_nonempty_partition (blocks : List (List Step)) :
    blocks.countP (fun b => b.length != 0) =
      blocks.countP (fun b => b.length != 0 && b.all (fun s => s.kind.nondef)) +
      blocks.countP (fun b => b.length != 0 && !(b.all (fun s => s.kind.nondef))) := by
  induction blocks with
  | nil => simp
  | cons b blocks ih =>
    by_cases hne : b.length != 0 <;>
      by_cases hgood : b.all (fun s => s.kind.nondef) <;>
      simp [List.countP_cons, hne, hgood, ih] <;> omega

theorem globalReverseWeightTotal_placed_le_nondefPairCount
    (basis : Pair → Option (V × V)) :
    globalReverseWeightTotal (stepsAfter K [] (placed basis)) ≤
      (contextualPairStepBlocks (K := K) basis allowed.reverse []).countP
        (fun b => b.length != 0 && b.all (fun s => s.kind.nondef)) := by
  have hflat := contextualPairStepBlocks_flatten (K := K) basis allowed.reverse []
  have hnodup : allowed.reverse.Nodup := by
    simpa using (List.nodup_reverse.mpr allowed_nodup)
  have hgood := contextualPairStepBlocks_good (K := K) basis [] hnodup
  rw [reversePairEntries_reverse_eq_placed] at hflat
  rw [← hflat]
  exact globalReverseWeightTotal_pairBlocks_nondef hgood

theorem globalReverseWeightTotal_placed_le_activeCount
    (basis : Pair → Option (V × V)) :
    globalReverseWeightTotal (stepsAfter K [] (placed basis)) ≤
      allowed.countP (fun e => (basis e).isSome) := by
  have hflat := contextualPairStepBlocks_flatten (K := K) basis allowed.reverse []
  have hnodup : allowed.reverse.Nodup := by
    simpa using (List.nodup_reverse.mpr allowed_nodup)
  have hgood := contextualPairStepBlocks_good (K := K) basis [] hnodup
  have hcount := contextualPairStepBlocks_nonempty_count (K := K) basis allowed.reverse []
  rw [reversePairEntries_reverse_eq_placed] at hflat
  rw [← hflat]
  have hbound := globalReverseWeightTotal_pairBlocks_nonempty hgood
  rw [hcount] at hbound
  simpa using hbound

theorem globalReverseWeightTotal_placed_add_defectPairCount_le_activeCount
    (basis : Pair → Option (V × V)) :
    globalReverseWeightTotal (stepsAfter K [] (placed basis)) +
        placedDefectPairCount (K := K) basis ≤
      allowed.countP (fun e => (basis e).isSome) := by
  have hg := globalReverseWeightTotal_placed_le_nondefPairCount (K := K) basis
  have hpartition := pairBlock_nonempty_partition
    (contextualPairStepBlocks (K := K) basis allowed.reverse [])
  have hcount := contextualPairStepBlocks_nonempty_count
    (K := K) basis allowed.reverse []
  have hsplit : allowed.countP (fun e => (basis e).isSome) =
      (contextualPairStepBlocks (K := K) basis allowed.reverse []).countP
          (fun b => b.length != 0 && b.all (fun s => s.kind.nondef)) +
        placedDefectPairCount (K := K) basis := by
    dsimp [placedDefectPairCount]
    calc
      _ = (allowed.reverse).countP (fun e => (basis e).isSome) := by simp
      _ = _ := hcount.symm.trans hpartition
  dsimp [placedDefectPairCount] at hg ⊢
  calc
    _ ≤ _ := Nat.add_le_add_right hg _
    _ = _ := hsplit.symm

theorem globalReverseWeightTotal_placed_le_pairCount
    (basis : Pair → Option (V × V)) :
    globalReverseWeightTotal (stepsAfter K [] (placed basis)) ≤ allowed.length := by
  have hle : allowed.countP (fun e => (basis e).isSome) ≤ allowed.length :=
    List.countP_le_length
  exact (globalReverseWeightTotal_placed_le_activeCount (K := K) basis).trans hle

theorem singleReverseWeightTotal_append (targets sources : List Step) :
    singleReverseWeightTotal (targets ++ sources) =
      singleReverseWeightTotal targets + singleReverseWeightTotal sources +
        singleCrossWeight targets sources := by
  induction targets with
  | nil => simp [singleReverseWeightTotal, singleCrossWeight]
  | cons target targets ih =>
    change singleCrossWeight [target] (targets ++ sources) +
        singleReverseWeightTotal (targets ++ sources) = _
    rw [ih]
    have hx : singleCrossWeight [target] (targets ++ sources) =
        singleCrossWeight [target] targets + singleCrossWeight [target] sources := by
      simp [singleCrossWeight, List.map_append, List.sum_append]
    have hy : singleCrossWeight (target :: targets) sources =
        singleCrossWeight [target] sources + singleCrossWeight targets sources := by
      unfold singleCrossWeight
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      rw [map_sum_add]
      simp
    rw [hx, hy]
    simp only [singleReverseWeightTotal]
    omega

theorem bothReverseWeightTotal_append (targets sources : List Step) :
    bothReverseWeightTotal (targets ++ sources) =
      bothReverseWeightTotal targets + bothReverseWeightTotal sources +
        bothCrossWeight targets sources := by
  induction targets with
  | nil => simp [bothReverseWeightTotal, bothCrossWeight]
  | cons target targets ih =>
    change bothCrossWeight [target] (targets ++ sources) +
        bothReverseWeightTotal (targets ++ sources) = _
    rw [ih]
    have hx : bothCrossWeight [target] (targets ++ sources) =
        bothCrossWeight [target] targets + bothCrossWeight [target] sources := by
      simp [bothCrossWeight, List.map_append, List.sum_append]
    have hy : bothCrossWeight (target :: targets) sources =
        bothCrossWeight [target] sources + bothCrossWeight targets sources := by
      unfold bothCrossWeight
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      rw [map_sum_add]
      simp
    rw [hx, hy]
    simp only [bothReverseWeightTotal]
    omega

theorem globalReverseWeightTotal_le_globalCount (xs : List Step) :
    globalReverseWeightTotal xs ≤ xs.length * (xs.map fun s => s.kind.g).sum := by
  induction xs with
  | nil => simp [globalReverseWeightTotal]
  | cons target sources ih =>
    simp only [globalReverseWeightTotal, List.length_cons, List.map_cons, List.sum_cons]
    have hcross := globalCrossWeight_le_count [target] sources
    simp at hcross
    have hsum := Nat.add_le_add hcross ih
    have hcount : (sources.map fun s => s.kind.g).sum ≤
        target.kind.g + (sources.map fun s => s.kind.g).sum := by omega
    have hmul := Nat.mul_le_mul_left (sources.length + 1) hcount
    calc
      _ ≤ (sources.map fun s => s.kind.g).sum +
          sources.length * (sources.map fun s => s.kind.g).sum := hsum
      _ = (sources.length + 1) * (sources.map fun s => s.kind.g).sum := by
        rw [Nat.add_mul]
        simp [Nat.add_comm]
      _ ≤ (sources.length + 1) *
          (target.kind.g + (sources.map fun s => s.kind.g).sum) := hmul

theorem termsAfter_nondefPi_le_reverseWeightTotal (xs : List (Entry V))
    (hsorted : ∀ z ∈ xs, z.1.1 < z.1.2) :
    ((termsAfter K [] xs).map Term.nondefPi).sum ≤
      reverseWeightTotal (stepsAfter K [] xs) := by
  induction xs with
  | nil => simp [termsAfter, stepsAfter, reverseWeightTotal]
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    have he := hsorted (e,x) (by simp)
    have htail : ∀ z ∈ xs, z.1.1 < z.1.2 := fun z hz => hsorted z (by simp [hz])
    let t := termOf K e x xs
    have hhead : Term.nondefPi t ≤
        ((stepsAfter K [] xs).map fun s => weight s t.step).sum := by
      by_cases hn : t.step.kind.nondef = true
      · simpa [Term.nondefPi, t, hn] using
          termOf_pi_le_reverseWeight (K := K) e x xs he htail hn
      · have hf : t.step.kind.nondef = false := Bool.eq_false_of_not_eq_true hn
        simp [Term.nondefPi, t, hf]
    have hrec := ih htail
    simp only [termsAfter, List.map_cons, List.sum_cons, stepsAfter,
      reverseWeightTotal] at ⊢
    simpa [t, stepsAfter] using Nat.add_le_add hhead hrec

theorem placed_nondefPi_le_reverseWeightTotal (basis : Pair → Option (V × V)) :
    ((termsAfter K [] (placed basis)).map Term.nondefPi).sum ≤
      reverseWeightTotal (stepsAfter K [] (placed basis)) := by
  apply termsAfter_nondefPi_le_reverseWeightTotal
  intro z hz
  exact allowed_member_sorted z.1 (placed_member_edge_allowed basis z hz)

/-- Count globally independent earlier vectors whose pairs meet `p`. This
makes explicit the combinatorial summand controlled by `rank_bound`. -/
noncomputable def globalIncrements (K : Type*) [Field K] [Module K V]
    (p : Pair → Bool) : List (Entry V) → Nat
  | [] => 0
  | (e,x) :: xs => globalIncrements K p xs +
      if p e then (typeOf K xs e x).g else 0

/-- As above, but with a fixed earlier base sequence. -/
noncomputable def globalIncrementsAfter (K : Type*) [Field K] [Module K V]
    (p : Pair → Bool) (base : List (Entry V)) : List (Entry V) → Nat
  | [] => 0
  | (e,x) :: xs => globalIncrementsAfter K p base xs +
      if p e then (typeOf K (xs ++ base) e x).g else 0

theorem growth_eq_globalIncrements (K : Type*) [Field K] [Module K V]
    (p : Pair → Bool) (xs : List (Entry V)) :
    growth K p allPairs xs = globalIncrements K p xs := by
  induction xs with
  | nil => rfl
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    simp only [growth, globalIncrements, ih]
    by_cases hp : p e
    · simp [hp, typeOf]
    · simp [hp]

theorem growthAfter_eq_globalIncrementsAfter (K : Type*) [Field K] [Module K V]
    (p : Pair → Bool) (base xs : List (Entry V)) :
    growthAfter K p allPairs base xs = globalIncrementsAfter K p base xs := by
  induction xs with
  | nil => rfl
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    simp only [growthAfter, globalIncrementsAfter, ih]
    by_cases hp : p e
    · simp [hp, typeOf]
    · simp [hp]

theorem finrank_global_after (base xs : List (Entry V)) :
    finrank K (spanPrefix K allPairs (xs ++ base)) =
      finrank K (spanPrefix K allPairs base) +
        globalIncrementsAfter K allPairs base xs := by
  rw [finrank_prefix_after, growthAfter_eq_globalIncrementsAfter]

theorem termsAfter_global_sum (base xs : List (Entry V)) :
    ((termsAfter K base xs).map (fun t => t.step.kind.g)).sum =
      globalIncrementsAfter K allPairs base xs := by
  induction xs with
  | nil => rfl
  | cons ex xs ih =>
    obtain ⟨e,x⟩ := ex
    simp only [termsAfter, List.map_cons, List.sum_cons, globalIncrementsAfter, ih]
    have hg := (termOf_classify_bits (K := K) e x (xs ++ base)).1
    simp [allPairs, hg]
    omega

theorem finrank_termsAfter (base xs : List (Entry V)) :
    finrank K (spanPrefix K allPairs (xs ++ base)) =
      finrank K (spanPrefix K allPairs base) +
        ((termsAfter K base xs).map (fun t => t.step.kind.g)).sum := by
  rw [finrank_global_after, termsAfter_global_sum]

theorem finrank_stepsAfter_global (base xs : List (Entry V)) :
    finrank K (spanPrefix K allPairs (xs ++ base)) =
      finrank K (spanPrefix K allPairs base) +
        ((stepsAfter K base xs).map fun s => s.kind.g).sum := by
  have h := finrank_termsAfter (K := K) base xs
  simpa [stepsAfter, List.map_map, Function.comp_def] using h

theorem stepsAfter_local_defect_count (base xs : List (Entry V)) :
    ((stepsAfter K base xs).map fun s => s.kind.l₁ + s.kind.l₂).sum =
      2 * ((stepsAfter K base xs).map fun s => s.kind.g).sum +
        ((stepsAfter K base xs).map fun s => s.kind.singleBit).sum +
        2 * ((stepsAfter K base xs).map fun s => s.kind.bothBit).sum := by
  have hkind (k : Kind) : k.l₁ + k.l₂ = 2 * k.g + k.singleBit + 2 * k.bothBit := by
    cases k <;> rfl
  induction stepsAfter K base xs with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.sum_cons]
    have hs := hkind s.kind
    omega

theorem placed_defect_count_identity (basis : Pair → Option (V × V)) :
    2 * finrank K (spanPrefix K allPairs (placed basis)) +
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
      2 * ((stepsAfter K [] (placed basis)).map fun s => s.kind.bothBit).sum =
      ((stepsAfter K [] (placed basis)).map
        fun s => s.kind.l₁ + s.kind.l₂).sum := by
  have hlocal := stepsAfter_local_defect_count (K := K) [] (placed basis)
  have hrank := finrank_stepsAfter_global (K := K) [] (placed basis)
  have hrank' : finrank K (spanPrefix K allPairs (placed basis)) =
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.g).sum := by
    have h0 : finrank K (⊥ : Submodule K V) = 0 := finrank_bot K V
    have hh := hrank
    rw [List.append_nil] at hh
    have hspan : spanPrefix K allPairs ([] : List (Entry V)) = ⊥ := rfl
    rw [hspan, h0, zero_add] at hh
    exact hh
  rw [hrank']
  omega

theorem placed_defect_formula (basis : Pair → Option (V × V)) :
    ((stepsAfter K [] (placed basis)).map
      (fun s => s.kind.l₁ + s.kind.l₂)).sum -
        2 * finrank K (spanPrefix K allPairs (placed basis)) =
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
        2 * ((stepsAfter K [] (placed basis)).map fun s => s.kind.bothBit).sum := by
  have h := placed_defect_count_identity (K := K) basis
  omega

theorem placed_kind_rank_identity_length (basis : Pair → Option (V × V)) :
    finrank K (spanPrefix K allPairs (placed basis)) +
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.quietBit).sum +
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.bothBit).sum =
        (placed basis).length := by
  have hcount := stepsAfter_kind_counts_partition (K := K) [] (placed basis)
  have hrank := finrank_stepsAfter_global (K := K) [] (placed basis)
  have hrank' : finrank K (spanPrefix K allPairs (placed basis)) =
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.g).sum := by
    have h0 : finrank K (⊥ : Submodule K V) = 0 := finrank_bot K V
    have hh := hrank
    rw [List.append_nil] at hh
    have hspan : spanPrefix K allPairs ([] : List (Entry V)) = ⊥ := rfl
    rw [hspan, h0, zero_add] at hh
    exact hh
  rw [← hrank'] at hcount
  exact hcount

theorem placed_kind_rank_identity (basis : Pair → Option (V × V))
    (hcomplete : ∀ e ∈ allowed, ∃ u w, basis e = some (u,w)) :
    finrank K (spanPrefix K allPairs (placed basis)) +
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.quietBit).sum +
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.bothBit).sum = 56 := by
  have hcount := stepsAfter_kind_counts_partition (K := K) [] (placed basis)
  have hrank := finrank_stepsAfter_global (K := K) [] (placed basis)
  have hlen := placed_length_of_complete basis hcomplete
  have hrank' : finrank K (spanPrefix K allPairs (placed basis)) =
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.g).sum := by
    have h0 : finrank K (⊥ : Submodule K V) = 0 := finrank_bot K V
    have hh := hrank
    rw [List.append_nil] at hh
    have hspan : spanPrefix K allPairs ([] : List (Entry V)) = ⊥ := rfl
    rw [hspan, h0, zero_add] at hh
    exact hh
  rw [← hrank', hlen] at hcount
  exact hcount

theorem termOf_global_zero_of_both (e : Pair) (x : V) (base : List (Entry V))
    (h : (termOf K e x base).step.kind = .both) :
    (typeOf K base e x).g = 0 := by
  have hb := (termOf_classify_bits (K := K) e x base).1
  rw [h] at hb
  simpa [Kind.g] using hb.symm

theorem finrank_global_no_increment (e : Pair) (x : V) (base : List (Entry V))
    (hg : (typeOf K base e x).g = 0) :
    finrank K (spanPrefix K allPairs ((e,x) :: base)) =
      finrank K (spanPrefix K allPairs base) := by
  have hi : indicator (spanPrefix K allPairs base) x = 0 := hg
  have hs : spanPrefix K allPairs ((e,x) :: base) =
      (K ∙ x) ⊔ spanPrefix K allPairs base := by simp [spanPrefix, allPairs]
  rw [hs, finrank_insert, hi]
  simp

theorem finrank_termsAfter_both (e : Pair) (x : V) (base later : List (Entry V))
    (h : (termOf K e x base).step.kind = .both) :
    finrank K (spanPrefix K allPairs (later ++ (e,x) :: base)) =
      finrank K (spanPrefix K allPairs base) +
        ((termsAfter K ((e,x) :: base) later).map
          (fun t => t.step.kind.g)).sum := by
  have hg := termOf_global_zero_of_both (K := K) e x base h
  rw [finrank_global_after, finrank_global_no_increment (K := K) e x base hg,
    termsAfter_global_sum]

theorem termOf_both_reverse_rank_identity (e : Pair) (x : V)
    (base later : List (Entry V))
    (h : (termOf K e x base).step.kind = .both) :
    finrank K (spanPrefix K allPairs base) +
        ((termsAfter K ((e,x) :: base) later).map
          (fun t => t.step.kind.g)).sum =
      finrank K (spanPrefix K allPairs (later ++ (e,x) :: base)) := by
  exact (finrank_termsAfter_both (K := K) e x base later h).symm

theorem termOf_both_reverse_bound_exact (basis : Pair → Option (V × V))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis)
    (hkind : (termOf K e x base).step.kind = .both) :
    (termOf K e x base).w +
        ((stepsAfter K ((e,x) :: base) later).map
          (weight (termOf K e x base).step)).sum ≤
      finrank K (spanPrefix K allPairs (later ++ (e,x) :: base)) +
        ((stepsAfter K ((e,x) :: base) later).map
          (fun s => s.kind.quietBit)).sum +
        ((stepsAfter K ((e,x) :: base) later).map
          (eligibleOwn (termOf K e x base).step)).sum := by
  let ls := stepsAfter K ((e,x) :: base) later
  have hk := termOf_both_reverse_rank_identity (K := K) e x base later hkind
  have hk' : (termOf K e x base).w + (ls.map fun s => s.kind.g).sum =
      finrank K (spanPrefix K allPairs (later ++ (e,x) :: base)) := by
    simpa [termOf, ls, stepsAfter, List.map_map, Function.comp_def] using hk
  have he := allowed_member_sorted e (placed_member_edge_allowed basis (e,x) (by
    rw [← hseq]
    exact List.mem_append_right _ (List.mem_cons_self)))
  have hlater := stepsAfter_ordered_of_split (K := K) basis e x base later hseq
  have hr := reverse_both hkind he ls hlater
    (termOf K e x base).w
    (finrank K (spanPrefix K allPairs (later ++ (e,x) :: base)))
    ((ls.map fun s => s.kind.quietBit).sum)
    ((ls.map (eligibleOwn (termOf K e x base).step)).sum) hk' le_rfl le_rfl
  simpa [ls] using hr

theorem termOf_both_reverse_bound (basis : Pair → Option (V × V))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis)
    (hkind : (termOf K e x base).step.kind = .both) :
    (termOf K e x base).w +
        ((stepsAfter K ((e,x) :: base) later).map
          (weight (termOf K e x base).step)).sum ≤
      finrank K (spanPrefix K allPairs (later ++ (e,x) :: base)) +
        ((stepsAfter K ((e,x) :: base) later).map
          (fun s => s.kind.quietBit)).sum + 1 := by
  let ls := stepsAfter K ((e,x) :: base) later
  have hk := termOf_both_reverse_rank_identity (K := K) e x base later hkind
  have hk' : (termOf K e x base).w + (ls.map fun s => s.kind.g).sum =
      finrank K (spanPrefix K allPairs (later ++ (e,x) :: base)) := by
    simpa [termOf, ls, stepsAfter, List.map_map, Function.comp_def] using hk
  have ho := termOf_eligibleOwn_bound (K := K) basis e x base later hseq
  have hcur : (e,x) ∈ placed basis := by
    rw [← hseq]
    exact List.mem_append_right _ (List.mem_cons_self)
  have he := allowed_member_sorted e (placed_member_edge_allowed basis (e,x) hcur)
  have hlater := stepsAfter_ordered_of_split (K := K) basis e x base later hseq
  have hr := reverse_both hkind he ls hlater
    (termOf K e x base).w
    (finrank K (spanPrefix K allPairs (later ++ (e,x) :: base)))
    ((ls.map fun s => s.kind.quietBit).sum) 1 hk' le_rfl ho
  simpa [ls] using hr

theorem termOf_both_reverse_count_bound (basis : Pair → Option (V × V))
    (hcomplete : ∀ e ∈ allowed, ∃ u w, basis e = some (u,w))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis)
    (hkind : (termOf K e x base).step.kind = .both) :
    (termOf K e x base).w +
        ((stepsAfter K ((e,x) :: base) later).map
          (weight (termOf K e x base).step)).sum +
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.bothBit).sum ≤ 57 := by
  let rest := (e,x) :: base
  let full := stepsAfter K [] (placed basis)
  let laterSteps := stepsAfter K rest later
  have hsplit : full = laterSteps ++ stepsAfter K [] rest := by
    dsimp [full, laterSteps, rest]
    rw [← hseq]
    simpa [List.append_nil] using
      (stepsAfter_append (K := K) ([] : List (Entry V)) later ((e,x) :: base))
  have hcounts := placed_kind_rank_identity (K := K) basis hcomplete
  have hquiet : (full.map fun s => s.kind.quietBit).sum =
      (laterSteps.map fun s => s.kind.quietBit).sum +
        ((stepsAfter K [] rest).map fun s => s.kind.quietBit).sum := by
    rw [hsplit, List.map_append, List.sum_append]
  have hbound := termOf_both_reverse_bound (K := K) basis e x base later hseq hkind
  dsimp [full, laterSteps, rest] at hcounts hquiet hbound ⊢
  rw [hseq] at hbound
  have hqle : ((stepsAfter K ((e,x) :: base) later).map
      (fun s => s.kind.quietBit)).sum ≤
      ((stepsAfter K [] (placed basis)).map
        (fun s => s.kind.quietBit)).sum := by
    calc
      _ = ((stepsAfter K ((e,x) :: base) later).map
          (fun s => s.kind.quietBit)).sum := rfl
      _ ≤ ((stepsAfter K ((e,x) :: base) later).map
          (fun s => s.kind.quietBit)).sum +
          ((stepsAfter K [] ((e,x) :: base)).map
            (fun s => s.kind.quietBit)).sum := Nat.le_add_right _ _
      _ = ((stepsAfter K [] (placed basis)).map
          (fun s => s.kind.quietBit)).sum := hquiet.symm
  have hbase : finrank K (spanPrefix K allPairs (placed basis)) +
      ((stepsAfter K ((e,x) :: base) later).map
        (fun s => s.kind.quietBit)).sum +
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.bothBit).sum ≤ 56 := by
    omega
  omega

/-- Candidate-count exponent before adding the containment factors. -/
def Term.candidates (D : Int) (t : Term) : Int :=
  match t.step.kind with
  | .global => 2 * D - t.v₁ - t.v₂ + t.pi
  | .quiet => t.pi
  | .left => t.v₂
  | .right => t.v₁
  | .both => t.w

def Term.containmentCorrection (t : Term) : Int :=
  (t.step.kind.l₁ : Int) * t.v₁ + (t.step.kind.l₂ : Int) * t.v₂

def Term.residual (t : Term) : Int :=
  match t.step.kind with
  | .global | .quiet => t.pi
  | .left | .right => (t.v₁ : Int) + t.v₂
  | .both => (t.w : Int) + t.v₁ + t.v₂

theorem termOf_single_residual_charge (basis : Pair → Option (V × V))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis)
    (hk : (termOf K e x base).step.kind = .left ∨
      (termOf K e x base).step.kind = .right) :
    Term.residual (termOf K e x base) +
      (((stepsAfter K ((e,x) :: base) later).map
        (weight (termOf K e x base).step)).sum : Int) ≤ 23 := by
  have h := termOf_single_budget (K := K) basis e x base later hseq hk
  have hres : Term.residual (termOf K e x base) =
      ((termOf K e x base).v₁ + (termOf K e x base).v₂ : Nat) := by
    rcases hk with h | h <;> simp [Term.residual, h]
  rw [hres]
  exact_mod_cast h

theorem termOf_both_residual_count_bound (basis : Pair → Option (V × V))
    (hcomplete : ∀ e ∈ allowed, ∃ u w, basis e = some (u,w))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis)
    (hk : (termOf K e x base).step.kind = .both) :
    (termOf K e x base).w + (termOf K e x base).v₁ +
      (termOf K e x base).v₂ +
      ((stepsAfter K ((e,x) :: base) later).map
        (weight (termOf K e x base).step)).sum +
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.bothBit).sum ≤
      2 * degree e.1 + 2 * degree e.2 - 2 + 57 := by
  have hc := termOf_local_split_caps (K := K) basis e x base later hseq
  have hlocal : (termOf K e x base).v₁ + (termOf K e x base).v₂ + 2 ≤
      2 * degree e.1 + 2 * degree e.2 := by omega
  have hr := termOf_both_reverse_count_bound (K := K) basis hcomplete
    e x base later hseq hk
  have hnat : (termOf K e x base).w + (termOf K e x base).v₁ +
      (termOf K e x base).v₂ +
      ((stepsAfter K ((e,x) :: base) later).map
        (weight (termOf K e x base).step)).sum +
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.singleBit).sum +
      ((stepsAfter K [] (placed basis)).map fun s => s.kind.bothBit).sum ≤
      (2 * degree e.1 + 2 * degree e.2 - 2) + 57 := by
    omega
  exact hnat

theorem termOf_both_residual_charge (basis : Pair → Option (V × V))
    (e : Pair) (x : V) (base later : List (Entry V))
    (hseq : later ++ (e,x) :: base = placed basis)
    (hk : (termOf K e x base).step.kind = .both) :
    Term.residual (termOf K e x base) +
      (((stepsAfter K ((e,x) :: base) later).map
        (weight (termOf K e x base).step)).sum : Int) ≤
      (2 * degree e.1 + 2 * degree e.2 - 2 : Nat) +
        finrank K (spanPrefix K allPairs (placed basis)) +
        ((stepsAfter K ((e,x) :: base) later).map
          (fun s => s.kind.quietBit)).sum + 1 := by
  have hc := termOf_local_split_caps (K := K) basis e x base later hseq
  have hlocal : (termOf K e x base).v₁ + (termOf K e x base).v₂ + 2 ≤
      2 * degree e.1 + 2 * degree e.2 := by
    omega
  have hr := termOf_both_reverse_bound (K := K) basis e x base later hseq hk
  rw [hseq] at hr
  have hnat : (termOf K e x base).w + (termOf K e x base).v₁ +
        (termOf K e x base).v₂ +
        ((stepsAfter K ((e,x) :: base) later).map
          (weight (termOf K e x base).step)).sum ≤
      (2 * degree e.1 + 2 * degree e.2 - 2) +
        finrank K (spanPrefix K allPairs (placed basis)) +
        ((stepsAfter K ((e,x) :: base) later).map
          (fun s => s.kind.quietBit)).sum + 1 := by
    omega
  have hres : Term.residual (termOf K e x base) =
      ((termOf K e x base).w + (termOf K e x base).v₁ +
        (termOf K e x base).v₂ : Nat) := by
    simp [Term.residual, hk]
  rw [hres]
  exact_mod_cast hnat

def Term.defectResidual (t : Term) : Nat :=
  match t.step.kind with
  | .global | .quiet => 0
  | .left | .right => t.v₁ + t.v₂
  | .both => t.w + t.v₁ + t.v₂

theorem Term.residual_decompose (t : Term) :
    t.residual = (Term.nondefPi t : Int) + Term.defectResidual t := by
  cases h : t.step.kind <;>
    simp [Term.residual, Term.nondefPi, Term.defectResidual, Kind.nondef, h]

theorem placed_residual_le_defectParts (basis : Pair → Option (V × V)) :
    ((termsAfter K [] (placed basis)).map Term.residual).sum ≤
      (reverseWeightTotal (stepsAfter K [] (placed basis)) : Int) +
        (((termsAfter K [] (placed basis)).map Term.defectResidual).sum : Int) := by
  have hpi := placed_nondefPi_le_reverseWeightTotal (K := K) basis
  have hsum : ((termsAfter K [] (placed basis)).map Term.residual).sum =
      (((termsAfter K [] (placed basis)).map Term.nondefPi).sum : Int) +
        (((termsAfter K [] (placed basis)).map Term.defectResidual).sum : Int) := by
    induction termsAfter K [] (placed basis) with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, Term.residual_decompose, Nat.cast_add] at ⊢
      rw [ih]
      ring
  rw [hsum]
  exact Int.add_le_add_right (by exact_mod_cast hpi) _

theorem placed_residual_le_typedReverseParts
    (basis : Pair → Option (V × V)) :
    ((termsAfter K [] (placed basis)).map Term.residual).sum ≤
      (globalReverseWeightTotal (stepsAfter K [] (placed basis)) : Int) +
        (singleReverseWeightTotal (stepsAfter K [] (placed basis)) : Int) +
        (bothReverseWeightTotal (stepsAfter K [] (placed basis)) : Int) +
        (((termsAfter K [] (placed basis)).map Term.defectResidual).sum : Int) := by
  have h := placed_residual_le_defectParts (K := K) basis
  rw [reverseWeightTotal_type_split] at h
  exact h

theorem placed_residual_le_activeTypedReverseParts (basis : Pair → Option (V × V)) :
    ((termsAfter K [] (placed basis)).map Term.residual).sum ≤
      (globalReverseWeightTotal (stepsAfter K [] (placed basis)) : Int) +
        (singleReverseWeightTotal (stepsAfter K [] (placed basis)) : Int) +
        (bothReverseWeightTotal (stepsAfter K [] (placed basis)) : Int) +
        (((termsAfter K [] (placed basis)).map Term.defectResidual).sum : Int) := by
  exact placed_residual_le_typedReverseParts (K := K) basis

theorem Term.cancel (D : Int) (t : Term) :
    t.candidates D + t.containmentCorrection = 2 * D * t.step.kind.g + t.residual := by
  cases h : t.step.kind <;>
    simp [Term.candidates, Term.containmentCorrection, Term.residual, h, Kind.g, Kind.l₁, Kind.l₂] <;>
    omega

/-- Summing the per-vector candidate cancellation gives the sequential
exponent identity. This leaves the combinatorial residual estimate separate. -/
theorem Term.cancel_sum (D : Int) (ts : List Term) :
    (ts.map fun t => t.candidates D).sum +
      (ts.map Term.containmentCorrection).sum =
    (ts.map fun t => 2 * D * t.step.kind.g).sum +
      (ts.map Term.residual).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    calc
      _ = (t.candidates D + t.containmentCorrection) +
          ((ts.map fun t => t.candidates D).sum + (ts.map Term.containmentCorrection).sum) := by ring
      _ = (2 * D * t.step.kind.g + t.residual) +
          ((ts.map fun t => 2 * D * t.step.kind.g).sum + (ts.map Term.residual).sum) := by
        rw [Term.cancel D t, ih]
      _ = _ := by ring

end
end Sidorenko
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


