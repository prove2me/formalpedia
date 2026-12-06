-- Prove2me | solution 1 for PvsNP.grouped_CRT_profiles_complete_positive_period
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T02:34:44.76111+00:00
-- url     : https://prove2.me/submissions/065a0e5f-e33e-4eb2-9bbf-f1e0f6365bbf

import Mathlib

set_option autoImplicit false
open scoped BigOperators

set_option autoImplicit false

namespace PvsNP.MarkerCRTProfiles

open scoped BigOperators

/-- Every residue vector has a representative in the positive complete period. -/
theorem positive_residue_witness {k : ℕ} (modulus : Fin k → ℕ)
    (positive : ∀ i, 0 < modulus i)
    (coprime : Pairwise (fun i j => (modulus i).Coprime (modulus j)))
    (residue : Fin k → ℕ) (small : ∀ i, residue i < modulus i) :
    ∃ x : ℕ, 0 < x ∧ x ≤ ∏ i, modulus i ∧
      ∀ i, x % modulus i = residue i := by
  classical
  let modsNonzero := fun (i : Fin k) (_ : i ∈ Finset.univ) => (positive i).ne'
  have modsCoprime : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).Pairwise
      (fun i j => (modulus i).Coprime (modulus j)) := by
    intro i _ j _ different
    exact coprime different
  let z := Nat.chineseRemainderOfFinset residue modulus Finset.univ modsNonzero modsCoprime
  let period := ∏ i, modulus i
  have bound : z.val < period :=
    Nat.chineseRemainderOfFinset_lt_prod residue modulus modsNonzero modsCoprime
  let x : ℕ := if z.val = 0 then period else z.val
  have inRange : 0 < x ∧ x ≤ period := by
    dsimp [x]
    split_ifs <;> omega
  refine ⟨x, inRange.1, inRange.2, ?_⟩
  intro i
  have modPreserved : x % modulus i = z.val % modulus i := by
    by_cases hz : z.val = 0
    · unfold x
      rw [if_pos hz, hz, Nat.zero_mod]
      exact Nat.mod_eq_zero_of_dvd (Finset.dvd_prod_of_mem modulus (Finset.mem_univ i))
    · simp [x, hz]
  have matching : z.val % modulus i = residue i % modulus i :=
    z.prop i (Finset.mem_univ i)
  rw [modPreserved, matching, Nat.mod_eq_of_lt (small i)]

/-- Divisibility tests with pairwise coprime moduli realize every Boolean
profile on one positive complete residue interval. -/
theorem positive_witness {k : ℕ} (modulus : Fin k → ℕ)
    (large : ∀ i, 1 < modulus i)
    (coprime : Pairwise (fun i j => (modulus i).Coprime (modulus j)))
    (profile : Fin k → Bool) :
    ∃ x : ℕ, 0 < x ∧ x ≤ ∏ i, modulus i ∧
      ∀ i, decide (x % modulus i = 0) = profile i := by
  let residue (i : Fin k) : ℕ := if profile i then 0 else 1
  have small (i : Fin k) : residue i < modulus i := by
    have hi := large i
    dsimp [residue]
    split_ifs <;> omega
  obtain ⟨x, hpos, range, pattern⟩ :=
    positive_residue_witness modulus (fun i => by have := large i; omega) coprime residue small
  refine ⟨x, hpos, range, ?_⟩
  intro i
  rw [pattern]
  cases hp : profile i <;> simp [residue, hp]

/-- The projected observation stream of the countdown covers all binary words
of window length k once the initializer is at least one complete period. -/
theorem all_profiles_occur {k : ℕ} (modulus : Fin k → ℕ)
    (large : ∀ i, 1 < modulus i)
    (coprime : Pairwise (fun i j => (modulus i).Coprime (modulus j)))
    (initial : ℕ) (enough : ∏ i, modulus i ≤ initial)
    (profile : Fin k → Bool) :
    List.ofFn profile <:+:
      ((List.range initial).reverse.map (· + 1)).flatMap
        (fun x => List.ofFn (fun i => decide (x % modulus i = 0))) := by
  obtain ⟨x, positive, small, agrees⟩ := positive_witness modulus large coprime profile
  have member : x ∈ (List.range initial).reverse.map (· + 1) := by
    refine List.mem_map.mpr ⟨x - 1, ?_, by omega⟩
    rw [List.mem_reverse, List.mem_range]
    omega
  have list_matches : List.ofFn (fun i => decide (x % modulus i = 0)) = List.ofFn profile :=
    congrArg List.ofFn (funext agrees)
  rw [← list_matches]
  exact List.infix_of_mem_flatten (List.mem_map_of_mem member)

/-- Full residue vectors are distinct on the positive complete residue interval. -/
theorem residue_vectors_injective_on {k : ℕ} (modulus : Fin k → ℕ)
    (coprime : Pairwise (fun i j => (modulus i).Coprime (modulus j))) :
    Set.InjOn (fun x => List.ofFn (fun i => x % modulus i))
      (Set.Icc 1 (∏ i, modulus i)) := by
  classical
  let indices := (Finset.univ : Finset (Fin k)).toList
  have nodup : indices.Nodup := Finset.nodup_toList _
  have listCoprime :
      indices.Pairwise (fun i j => (modulus i).Coprime (modulus j)) :=
    nodup.pairwise_of_forall_ne fun i _ j _ different => coprime different
  intro x hx y hy eqProfiles
  have vectorEq : (fun i => x % modulus i) = fun i => y % modulus i :=
    List.ofFn_injective eqProfiles
  have eqSmall (i : Fin k) : Nat.ModEq (modulus i) x y := congrFun vectorEq i
  have eqTotal : Nat.ModEq (∏ i, modulus i) x y := by
    have eqList := (Nat.modEq_list_map_prod_iff listCoprime).2 (fun i _ => eqSmall i)
    unfold indices at eqList
    rwa [Finset.prod_map_toList] at eqList
  have xRange := Set.mem_Icc.mp hx
  have yRange := Set.mem_Icc.mp hy
  exact le_antisymm (eqTotal.le_of_lt_add (by omega)) (eqTotal.symm.le_of_lt_add (by omega))

theorem count_distinct_residue_vectors {k : ℕ} (modulus : Fin k → ℕ)
    (coprime : Pairwise (fun i j => (modulus i).Coprime (modulus j))) :
    ((Finset.Icc 1 (∏ i, modulus i)).image
      (fun x => List.ofFn (fun i => x % modulus i))).card = ∏ i, modulus i := by
  rw [Finset.card_image_of_injOn]
  · simp
  · simpa only [Finset.coe_Icc] using residue_vectors_injective_on modulus coprime

/-- Every full residue profile in the complete interval occurs as a
contiguous block in the projected countdown. -/
theorem full_profile_occurs {k : ℕ} (modulus : Fin k → ℕ)
    (initial x : ℕ) (positive : 0 < x) (within : x ≤ initial) :
    List.ofFn (fun i => x % modulus i) <:+:
      ((List.range initial).reverse.map (· + 1)).flatMap
        (fun y => List.ofFn (fun i => y % modulus i)) := by
  have member : x ∈ (List.range initial).reverse.map (· + 1) := by
    refine List.mem_map.mpr ⟨x - 1, ?_, by omega⟩
    rw [List.mem_reverse, List.mem_range]
    omega
  exact List.infix_of_mem_flatten (List.mem_map_of_mem member)

end PvsNP.MarkerCRTProfiles

theorem solution {k : ℕ} (modulus width : Fin k → ℕ)
    (fits : ∀ i, 2 ^ width i ≤ modulus i)
    (coprime : Pairwise (fun i j => (modulus i).Coprime (modulus j))) :
    let period := ∏ i, modulus i
    (∀ pattern : (i : Fin k) → Fin (2 ^ width i),
      ∃ x : ℕ, 0 < x ∧ x ≤ period ∧
        ∀ i, (x % modulus i) % (2 ^ width i) = (pattern i).val) ∧
    ((Finset.Icc 1 period).image (fun x => List.ofFn (fun i => x % modulus i))).card = period := by
  constructor
  · intro pattern
    have modulusPos (i : Fin k) : 0 < modulus i :=
      (Nat.two_pow_pos _).trans_le (fits i)
    obtain ⟨x, pos, bound, residues⟩ :=
      PvsNP.MarkerCRTProfiles.positive_residue_witness modulus modulusPos coprime
        (fun i => (pattern i).val) (fun i => (pattern i).isLt.trans_le (fits i))
    refine ⟨x, pos, bound, ?_⟩
    intro i
    rw [residues i, Nat.mod_eq_of_lt (pattern i).isLt]
  · exact PvsNP.MarkerCRTProfiles.count_distinct_residue_vectors modulus coprime
