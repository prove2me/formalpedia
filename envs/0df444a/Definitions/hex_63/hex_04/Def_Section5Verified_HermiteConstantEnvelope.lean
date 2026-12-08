-- Prove2me | Definitions.hex_63.hex_04.Def_Section5Verified_HermiteConstantEnvelope
-- name    : Section5Verified_HermiteConstantEnvelope
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-08T13:31:38.371115+00:00
-- url     : https://prove2.me/theorems/6304745b-d9c3-5ea7-aea8-493a459e4c8f
-- title:
--   Uniform literal bounds for the Hermite threshold compiler
-- statement:
--   Collect the word bounds used by the fixed-point compiler for the grid step, clipping bounds, phase period, packet scales, and polynomial coefficient tables.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, proof of Lemma 23

import Definitions.hex_25.hex_3d.Def_Section5Verified_HermitePortableTrace

namespace HermiteIntegerEvaluator

def ConstantEnvelope (H K q : ℕ) (C : Constants) : Prop :=
  100 ≤ H ∧ K+1 ≤ H ∧ 2^q ≤ H ∧
  C.gridStep.natAbs ≤ H ∧ C.boundU.natAbs ≤ H ∧ C.period.natAbs ≤ H ∧ C.lowExpScale ≤ H ∧
  (∀ w ≤ q, (C.packetScale w).natAbs ≤ H) ∧
  (∀ j ≤ K, ∀ k < K, ((C.lowCoefficients k).getD j 0).natAbs ≤ H) ∧
  (∀ a ∈ C.arctanCoefficients, a.natAbs ≤ H) ∧
  (∀ a ∈ C.cosCoefficients, a.natAbs ≤ H) ∧
  (∀ a ∈ C.sinCoefficients, a.natAbs ≤ H) ∧
  (∀ a ∈ C.expCoefficients, a.natAbs ≤ H)

end HermiteIntegerEvaluator


