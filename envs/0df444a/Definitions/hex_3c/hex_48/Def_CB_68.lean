-- Prove2me | Definitions.hex_3c.hex_48.Def_CB_68
-- name    : CB_68
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:16:46.535842+00:00
-- url     : https://prove2.me/theorems/3c48f54b-fefe-5e06-a952-5f2590b81ac8
-- title:
--   Coordinating Boundaries library, part 68
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.MRG.Final`, `Stub:CoordBoundaries.Throughput.M1.exists_cands1` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_63`, `Definitions.Def_CB_17`, `Definitions.Def_CB_31`, `Definitions.Def_CB_32`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_6f.hex_6f.Def_CB_63
import Definitions.hex_ea.hex_46.Def_CB_17
import Definitions.hex_bf.hex_b2.Def_CB_31
import Definitions.hex_7e.hex_dc.Def_CB_32

section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.MRG
open Alg M1 Struct
theorem candsLK_polytime (corPtsL : ℕ × LInst → List ℕ)
    (hcor : ComputableInPolyTime corPtsL (encPair encNat encL) (encList encNat)) :
    ComputableInPolyTime (candsLK corPtsL (fun k => 4 * k ^ (k ^ 2 + 3)))
      (encPair encNat (encPair encNat (encPair encUnary encL))) (encList (encPair encPL encNat)) := by
  have heq : candsLK corPtsL (fun k => 4 * k ^ (k ^ 2 + 3)) = candsP corPtsL :=
    funext fun x => (candsP_eq corPtsL x).symm
  rw [heq]
  exact ComputableInPolyTime.of_tidy (candsP_pt corPtsL hcor.tidy)
theorem exists_cands1_final : ∃ cands : ℕ × ℕ × ℕ × LInst → List (PartL × ℕ),
    ComputableInPolyTime cands (encPair encNat (encPair encNat (encPair encUnary encL)))
      (encList (encPair encPL encNat)) ∧
    ∀ q : ℕ, 100 ≤ q → ∀ mb : ℕ, ∃ H0 e Kc : ℕ, ∀ Δ : ℕ, 1 ≤ Δ → ∀ I : Instance, I.Valid → 1 ≤ I.m →
      I.m ≤ mb → H0 * Δ ≤ OPT I → ∀ fuel : ℕ, ((I.n + 2) * (Δ + 2)) ^ e ≤ fuel →
      (∀ cd ∈ cands (q, Δ, fuel, ofInst I), cd.2 ≤ Kc * Δ) ∧
      ∃ cd ∈ cands (q, Δ, fuel, ofInst I), ∃ P : Partition I.T, PartOf cd.1 P ∧ 1 ≤ cd.2 ∧
        ∃ O : Sched I, P.Certifies q Δ cd.2 O := by
  obtain ⟨corPtsL, hspec, hpoly⟩ := Struct.exists_cor
  exact exists_cands1_of corPtsL _ hspec (candsLK_polytime corPtsL hpoly)
end CoordBoundaries.Throughput.MRG
namespace CoordBoundaries.Throughput.MRG
end CoordBoundaries.Throughput.MRG
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M1
open Alg Smp
theorem exists_cands1 : ∃ cands : ℕ × ℕ × ℕ × LInst → List (PartL × ℕ),
    ComputableInPolyTime cands (encPair encNat (encPair encNat (encPair encUnary encL)))
      (encList (encPair encPL encNat)) ∧
    ∀ q : ℕ, 100 ≤ q → ∀ mb : ℕ, ∃ H0 e Kc : ℕ, ∀ Δ : ℕ, 1 ≤ Δ → ∀ I : Instance, I.Valid → 1 ≤ I.m →
      I.m ≤ mb → H0 * Δ ≤ OPT I → ∀ fuel : ℕ, ((I.n + 2) * (Δ + 2)) ^ e ≤ fuel →
      (∀ cd ∈ cands (q, Δ, fuel, ofInst I), cd.2 ≤ Kc * Δ) ∧
      ∃ cd ∈ cands (q, Δ, fuel, ofInst I), ∃ P : Partition I.T, PartOf cd.1 P ∧ 1 ≤ cd.2 ∧
        ∃ O : Sched I, P.Certifies q Δ cd.2 O := by
  first
  | exact @CoordBoundaries.Throughput.MRG.exists_cands1_final
  | exact CoordBoundaries.Throughput.MRG.exists_cands1_final
  | (apply CoordBoundaries.Throughput.MRG.exists_cands1_final <;> assumption)
end CoordBoundaries.Throughput.M1
end


