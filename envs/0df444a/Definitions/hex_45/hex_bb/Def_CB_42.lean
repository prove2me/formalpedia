-- Prove2me | Definitions.hex_45.hex_bb.Def_CB_42
-- name    : CB_42
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:59:03.837875+00:00
-- url     : https://prove2.me/theorems/45bb18a3-cea7-57f7-932a-128e4ec7a57e
-- title:
--   Coordinating Boundaries library, part 42
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.R2.Final` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_21`, `Definitions.Def_CB_41`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_d5.hex_0d.Def_CB_21
import Definitions.hex_de.hex_86.Def_CB_41

section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M1
open Alg
theorem exists_lp1' : ∃ lp1 : PartL × CfgL × LInst → Option (List (List (ℕ × ℕ)) × PiL),
    ComputableInPolyTime lp1 (encPair encPL (encPair encCfg encL)) (encOption (encPair encXQ encPiL)) ∧
    ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (K : ℕ) (pl : PartL) (cfg : CfgL), PartOf pl P →
      CfgOK I P K cfg → ∃ xq πq, lp1 (pl, cfg, ofInst I) = some (xq, πq) ∧
        ∃ (s : ConfigSol I P K) (π : Finset (Fin P.len) → Tuple I P → ℝ),
          Rep I P K cfg xq πq s π ∧ s.FullConsistent π ∧
          ∀ (q Δ : ℕ) (O : Sched I), P.Certifies q Δ K O → ((scheduled O).card : ℝ) ≤ s.F := by
  obtain ⟨f, hfp, hfs⟩ := LPS.exists_solver
  refine ⟨R2.lp1F f, R2.lp1F_poly f hfp, ?_⟩
  intro I hI P K pl cfg _ hcfg
  exact R2.lp1F_correct hcfg f hfs hI pl
end CoordBoundaries.Throughput.M1
#print axioms CoordBoundaries.Throughput.M1.exists_lp1'
end


