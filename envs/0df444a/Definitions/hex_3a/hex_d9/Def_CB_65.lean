-- Prove2me | Definitions.hex_3a.hex_d9.Def_CB_65
-- name    : CB_65
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:38:51.121126+00:00
-- url     : https://prove2.me/theorems/3ad9e3a9-da8f-59e3-9784-a8d4d993dd52
-- title:
--   Coordinating Boundaries library, part 65
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.LM3.Main`, `Stub:CoordBoundaries.Throughput.Alg.exists_lm` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_60`, `Definitions.Def_CB_64`, `Definitions.Def_CB_21`, `Definitions.Def_CB_38`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_ab.hex_19.Def_CB_60
import Definitions.hex_c6.hex_e6.Def_CB_64
import Definitions.hex_d5.hex_0d.Def_CB_21
import Definitions.hex_03.hex_74.Def_CB_38

section
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
namespace CoordBoundaries.Throughput.LM3
open Alg Smp LM LPS
theorem exists_lm : ∃ (lm : ℕ × LInst × List Bool → LSched) (M0 H0 e : ℕ),
    ComputableInPolyTime lm (encPair encUnary (encPair encL encBits)) encS ∧
    ∀ I : Instance, I.Valid → M0 ≤ I.m → H0 ≤ OPT I → ∀ fuel R : ℕ, (I.n + 2) ^ e ≤ fuel →
      fuel ≤ R →
      5 / 6 * (OPT I : ℝ) ≤ avgC R (fun cs => ((clean (ofInst I) (lm (fuel, ofInst I, cs))).length : ℝ)) := by
  obtain ⟨candL, K0, ec, hcp, hok, hspec⟩ := exists_cand
  obtain ⟨f, hfp, hf⟩ := exists_solver
  let cand : ℕ × LInst → List (ℕ × ℕ) := fun y => candL (120, K0 120, y.1, y.2)
  have hc : ComputableTidilyInPolyTime cand (encPair encUnary encL) encE :=
    hcp.tidy.comp ((const 120).prod ((const (K0 120)).prod ((fst _ _).prod (snd _ _))))
  refine ⟨lmOf cand f, 20 ^ 3, 120 ^ 3, ec 120 + 11,
    (lmOf_pt cand hc f hfp.tidy).computableInPolyTime, ?_⟩
  intro I hI hm hO fuel R hfuel hR
  refine lm_correct cand f hf (fun fuel L => hok _) (ec 120) (fun I hI hO fuel hfuel => ?_) I hI hm hO fuel R hfuel hR
  have := hspec 120 (by norm_num) I hI hO fuel hfuel
  push_cast at this
  exact this
end CoordBoundaries.Throughput.LM3
end
section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Alg
open Smp
theorem exists_lm : ∃ (lm : ℕ × LInst × List Bool → LSched) (M0 H0 e : ℕ),
    ComputableInPolyTime lm (encPair encUnary (encPair encL encBits)) encS ∧
    ∀ I : Instance, I.Valid → M0 ≤ I.m → H0 ≤ OPT I → ∀ fuel R : ℕ, (I.n + 2) ^ e ≤ fuel →
      fuel ≤ R →
      5 / 6 * (OPT I : ℝ) ≤ avgC R (fun cs => ((clean (ofInst I) (lm (fuel, ofInst I, cs))).length : ℝ)) := by
  first
  | exact @CoordBoundaries.Throughput.LM3.exists_lm
  | exact CoordBoundaries.Throughput.LM3.exists_lm
  | (apply CoordBoundaries.Throughput.LM3.exists_lm <;> assumption)
end CoordBoundaries.Throughput.Alg
end


