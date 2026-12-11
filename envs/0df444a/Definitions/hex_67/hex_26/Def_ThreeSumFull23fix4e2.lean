-- Prove2me | Definitions.hex_67.hex_26.Def_ThreeSumFull23fix4e2
-- name    : ThreeSumFull23fix4e2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:39:51.43869+00:00
-- url     : https://prove2.me/theorems/67261dcc-5eea-5d46-a75e-0d29877038bf
-- title:
--   ThreeSumFull23fix4e2
-- statement:
--   ThreeSumFull23fix4e2 is section (b) of the three-sum 23fix4e keeper (TernaryPairedSelector), following ThreeSumFull23fix4e1. Its sole first import is the published SERVER module Definitions.Def_ThreeSumFull23fix4e1 (PUBLISHED run515 1st poll, job dc840a35-36b0-4fe9-bfc7-fad4004cf493, theorem_id 3df68605-3fe9-5f65-b9b7-273f248b763c, server sha c961772c == posted). Bytes are keeper lines 85-170 (section b; no heartbeat line in section b, sole keeper hb3000000 L23 was section a/e1 only, deleted there — removal-first, hb NONE). Formalization Note: Definitions-chunk submission; sole L1 import Definitions.Def_ThreeSumFull23fix4e1 SERVER exact per metadata; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats absent); gate515 own olean-deleted rebuild EXIT0 Built Definitions.Def_ThreeSumFull23fix4e2 (3.4s) WALL 6.42s <=180s pinned v4.33.1 shared-cache threesum sandbox (sandbox byte-identical, sha asserted; sandbox-clear 0s, cwd-scoped pgrep first), FULL64 recomputed fresh == metadata handoffs/three-sum-23fix4e2-successor/metadata.json (38d8740b).

import Definitions.hex_3d.hex_f6.Def_ThreeSumFull23fix4e1


import Mathlib
import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Lemmas
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.FieldTheory.Finite.GaloisField

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.TernaryPairedSelector (from Submission/Submission/ThreeSum/TernaryPairedSelector.lean) -/

/-! Simultaneous exact normalized selection. A zero upper normalizer is
handled using nonnegativity, rather than dividing by zero or assuming the
potential is positive. The score uses only rational arithmetic. -/

namespace ThreeSum.TernaryPairedSelector
open Finset
open scoped BigOperators

variable {Ω : Type*} [DecidableEq Ω]

def score (f : Fin 3 → Ω → ℚ) (normalizer : Fin 3 → ℚ) (seed : Ω) : ℚ :=
  ∑ i, if normalizer i = 0 then 0 else f i seed / normalizer i

theorem exists_three_objectives (S : Finset Ω) (hS : S.Nonempty)
    (f : Fin 3 → Ω → ℚ) (normalizer : Fin 3 → ℚ)
    (hf : ∀ i seed, 0 ≤ f i seed) (hN : ∀ i, 0 ≤ normalizer i)
    (havg : ∀ i, (∑ seed ∈ S, f i seed) ≤ S.card*normalizer i) :
    ∃ seed ∈ S, ∀ i, f i seed ≤ 3*normalizer i := by
  let term := fun i seed => if normalizer i = 0 then 0 else f i seed / normalizer i
  have ht0 (i : Fin 3) (seed : Ω) : 0 ≤ term i seed := by
    dsimp [term]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hf i seed) (hN i)
  have hsum (i : Fin 3) : (∑ seed ∈ S, term i seed) ≤ S.card := by
    by_cases hn : normalizer i = 0
    · simp [term,hn]
    · have hp : 0 < normalizer i := lt_of_le_of_ne (hN i) (Ne.symm hn)
      simpa [term,hn,← sum_div] using (div_le_iff₀ hp).mpr (havg i)
  have hscore : (∑ seed ∈ S, score f normalizer seed) ≤ ∑ _seed ∈ S, (3 : ℚ) := by
    unfold score
    rw [sum_comm]
    calc
      _ ≤ ∑ _i : Fin 3, (S.card : ℚ) := sum_le_sum fun i _ => hsum i
      _ = _ := by simp; ring
  obtain ⟨seed,hseed,hs⟩ := exists_le_of_sum_le hS hscore
  refine ⟨seed,hseed, ?_⟩
  intro i
  by_cases hn : normalizer i = 0
  · have hle : f i seed ≤ ∑ seed ∈ S, f i seed :=
      single_le_sum (fun a ha => hf i a) hseed
    have hh := havg i
    simp only [hn,mul_zero] at hh ⊢
    exact hle.trans hh
  · have hp : 0 < normalizer i := lt_of_le_of_ne (hN i) (Ne.symm hn)
    have ht : term i seed ≤ score f normalizer seed :=
      single_le_sum (fun j hj => ht0 j seed) (mem_univ i)
    have hh : f i seed / normalizer i ≤ 3 := by
      simpa [term,hn] using ht.trans hs
    exact (div_le_iff₀ hp).mp hh

/-- The exact integer test used by the actual selector. Its three expected
contractions each carry the factor three from conditioning on admissibility;
simultaneous selection therefore gives the paid factor nine. -/
theorem exists_cross_multiplied (S : Finset Ω) (hS : S.Nonempty)
    (f : Fin 3 → Ω → ℕ) (numerator denominator : Fin 3 → ℕ)
    (hd : ∀ i, 0 < denominator i)
    (havg : ∀ i, denominator i*(∑ seed ∈ S, f i seed) ≤ 3*S.card*numerator i) :
    ∃ seed ∈ S, ∀ i, denominator i*f i seed ≤ 9*numerator i := by
  have hden (i : Fin 3) : (0 : ℚ) < denominator i := by exact_mod_cast hd i
  obtain ⟨seed,hseed,hscore⟩ := exists_three_objectives S hS
    (fun i seed => (f i seed : ℚ))
    (fun i => 3*(numerator i : ℚ)/(denominator i : ℚ))
    (by intro i seed; positivity) (by intro i; positivity) (by
      intro i
      have hh : (denominator i : ℚ)*(∑ seed ∈ S, (f i seed : ℚ)) ≤
          3*(S.card : ℚ)*(numerator i : ℚ) := by exact_mod_cast havg i
      have hh' : (∑ seed ∈ S, (f i seed : ℚ)) ≤
          3*(S.card : ℚ)*(numerator i : ℚ)/(denominator i : ℚ) :=
        (le_div_iff₀ (hden i)).mpr (by nlinarith [hh])
      convert hh' using 1 <;> ring)
  refine ⟨seed,hseed, ?_⟩
  intro i
  have hh := hscore i
  have he : (3 : ℚ)*(3*(numerator i : ℚ)/(denominator i : ℚ)) =
      9*(numerator i : ℚ)/(denominator i : ℚ) := by ring
  rw [he] at hh
  have hmul := (le_div_iff₀ (hden i)).mp hh
  have hm : (denominator i : ℚ)*(f i seed : ℚ) ≤ 9*(numerator i : ℚ) := by nlinarith
  exact_mod_cast hm

end ThreeSum.TernaryPairedSelector
end


