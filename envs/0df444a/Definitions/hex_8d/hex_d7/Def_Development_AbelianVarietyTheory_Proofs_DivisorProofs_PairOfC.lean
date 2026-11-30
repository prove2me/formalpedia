-- Prove2me | Definitions.hex_8d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairOfC
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairOfC
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:04:02.365783+00:00
-- url     : https://prove2.me/theorems/8dd71f0f-0a71-5974-9e7c-3029a2f23d5d
-- title:
--   Pair Of C
-- statement:
--   Definitions and structural lemmas for Pair Of C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairOfC.lean

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.LKCx
variable {p : ℕ} [Fact p.Prime]
def RegEl (G : HTGroup p) (y : G.Cˣ) : Prop :=
  (minpoly G.F (y : G.C)).natDegree = G.n ∧ (minpoly G.F (y : G.C)).Separable
def pairOf {G : HTGroup p} (F : Form G) (r : grp G F.β) (h : RegEl G (r : G.Cˣ × ℚˣ).1) : Pair G :=
  ⟨F.β, (r : G.Cˣ × ℚˣ).1, (r : G.Cˣ × ℚˣ).2, F.sym, r.2.1, h, F.trivAf, F.trivR⟩
end GlobalTheory.LKCx
namespace GlobalTheory.LKCx
variable {p : ℕ} [Fact p.Prime]
open GlobalTheory.LKTrip.Example GlobalTheory.LKMid.Example in

example : ∃ (h : RegEl (ex 1 one_ne_zero) exPair.γ),
    pairOf (Form.ofPair exPair) ⟨(exPair.γ, exPair.c), exPair.sim, by show (0:ℚ) < 5; norm_num⟩ h = exPair :=
  ⟨exPair.reg, rfl⟩
end GlobalTheory.LKCx


