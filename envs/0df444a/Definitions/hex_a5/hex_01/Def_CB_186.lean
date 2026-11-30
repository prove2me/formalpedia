-- Prove2me | Definitions.hex_a5.hex_01.Def_CB_186
-- name    : CB_186
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T05:10:48.742455+00:00
-- url     : https://prove2.me/theorems/a5015a02-fc6c-5c49-a217-f361e6bf2f23
-- title:
--   Coordinating Boundaries library, part 186
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.R3.Main`, `Stub:CoordBoundaries.Throughput.M1.exists_alg1` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_185`, `Definitions.Def_CB_126`, `Definitions.Def_CB_17`, `Definitions.Def_CB_23`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_06.hex_1a.Def_CB_185
import Definitions.hex_71.hex_8a.Def_CB_126
import Definitions.hex_ea.hex_46.Def_CB_17
import Definitions.hex_01.hex_3d.Def_CB_23

section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp
abbrev encA1 : (Dat × LInst × ℕ × List Bool) ↪ List Bool := encPair encD (encPair encL (encPair encUnary encBits))
theorem a1F_poly : ComputableInPolyTime a1F encA1 encS := by
  have hrun := runSeq_polytime encPrm wtR wtR_poly (fun p => (encPrm p).length + 1)
    (PolyBounded.of_forall_le 2 1 (fun p => by simp only [pow_one]; omega)) wtR_len
  have hD : ComputableInPolyTime (fun x : Dat × LInst × ℕ × List Bool => x.1) encA1 encD := by fun_prop
  have hL : ComputableInPolyTime (fun x : Dat × LInst × ℕ × List Bool => x.2.1) encA1 encL := by fun_prop
  have hp : ComputableInPolyTime (fun x : Dat × LInst × ℕ × List Bool => prm x.1 x.2.1) encA1 encPrm := by
    have h := prm_poly.comp (hD.prod hL); exact h
  have hb : ComputableInPolyTime (fun x : Dat × LInst × ℕ × List Bool => x.2.2.1) encA1 encUnary := by
    fun_prop
  have hn : ComputableInPolyTime (fun x : Dat × LInst × ℕ × List Bool => x.1.1.2.length) encA1 encUnary :=
    lenU' (by fun_prop)
  have hT : ComputableInPolyTime (fun x : Dat × LInst × ℕ × List Bool => 2 * x.1.1.2.length) encA1 encUnary := by
    fun_prop
  have hc : ComputableInPolyTime (fun x : Dat × LInst × ℕ × List Bool => x.2.2.2) encA1 encBits := by
    fun_prop
  have hin := hp.prod ((hb.prod hT).prod hc)
  have hr := hrun.comp hin
  have hh : ComputableInPolyTime (fun x : Dat × LInst × ℕ × List Bool =>
      runSeq (wtR (prm x.1 x.2.1)) x.2.2.1 (2 * x.1.1.2.length) [] x.2.2.2) encA1 (encList encNat) := hr
  have h := outG' hD hL hh
  exact h
theorem exists_alg1_proof : ∃ a1 : (PartL × CfgL × List (List (ℕ × ℕ)) × PiL) × LInst × ℕ × List Bool → LSched,
    ComputableInPolyTime a1
      (encPair (encPair encPL (encPair encCfg (encPair encXQ encPiL))) (encPair encL (encPair encUnary encBits)))
      encS ∧
    ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (K : ℕ) (pl : PartL) (cfg : CfgL)
      (xq : List (List (ℕ × ℕ))) (πq : PiL) (s : ConfigSol I P K) (π : Finset (Fin P.len) → Tuple I P → ℝ),
      PartOf pl P → Rep I P K cfg xq πq s π → s.FullConsistent π →
      ∃ (X : Finset (Fin I.n × Fin I.n)) (side : Fin I.n → Bool) (μ : Tuple I P → ℝ),
        s.IsMaximalCrossMatching X ∧ s.SideRule side ∧ IsLaw P K μ ∧ s.HasMarginals μ ∧
        Separates P μ (s.coordSet X ∅) ∧
        ∀ b R : ℕ, 2 * P.len * b ≤ R →
          (∑ w ∈ outcomes P K ×ˢ outcomes P K,
              s.prodProb w.1 * μ w.2 * (max (s.Ax w.1) (s.Akeep side (s.coordSet X ∅) w.2) : ℝ)) -
            2 * P.len * ((cfg.map List.length).sum + 1) * I.n / 2 ^ b ≤
          avgC R (fun cs => ((clean (ofInst I) (a1 ((pl, cfg, xq, πq), ofInst I, b, cs))).length : ℝ)) :=
  ⟨a1F, a1F_poly, a1F_correct⟩
end R3
end CoordBoundaries.Throughput
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M1
open Alg Smp
theorem exists_alg1 : ∃ a1 : (PartL × CfgL × List (List (ℕ × ℕ)) × PiL) × LInst × ℕ × List Bool → LSched,
    ComputableInPolyTime a1
      (encPair (encPair encPL (encPair encCfg (encPair encXQ encPiL))) (encPair encL (encPair encUnary encBits)))
      encS ∧
    ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (K : ℕ) (pl : PartL) (cfg : CfgL)
      (xq : List (List (ℕ × ℕ))) (πq : PiL) (s : ConfigSol I P K) (π : Finset (Fin P.len) → Tuple I P → ℝ),
      PartOf pl P → Rep I P K cfg xq πq s π → s.FullConsistent π →
      ∃ (X : Finset (Fin I.n × Fin I.n)) (side : Fin I.n → Bool) (μ : Tuple I P → ℝ),
        s.IsMaximalCrossMatching X ∧ s.SideRule side ∧ IsLaw P K μ ∧ s.HasMarginals μ ∧
        Separates P μ (s.coordSet X ∅) ∧
        ∀ b R : ℕ, 2 * P.len * b ≤ R →
          (∑ w ∈ outcomes P K ×ˢ outcomes P K,
              s.prodProb w.1 * μ w.2 * (max (s.Ax w.1) (s.Akeep side (s.coordSet X ∅) w.2) : ℝ)) -
            2 * P.len * ((cfg.map List.length).sum + 1) * I.n / 2 ^ b ≤
          avgC R (fun cs => ((clean (ofInst I) (a1 ((pl, cfg, xq, πq), ofInst I, b, cs))).length : ℝ)) := by
  first
  | exact @CoordBoundaries.Throughput.R3.exists_alg1_proof
  | exact CoordBoundaries.Throughput.R3.exists_alg1_proof
  | (apply CoordBoundaries.Throughput.R3.exists_alg1_proof <;> assumption)
end CoordBoundaries.Throughput.M1
end


