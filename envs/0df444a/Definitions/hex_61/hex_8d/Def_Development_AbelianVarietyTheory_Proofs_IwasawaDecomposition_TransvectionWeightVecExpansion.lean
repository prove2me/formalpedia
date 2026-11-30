-- Prove2me | Definitions.hex_61.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TransvectionWeightVecExpansion
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TransvectionWeightVecExpansion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T13:01:50.85122+00:00
-- url     : https://prove2.me/theorems/618d5bec-cf3f-55bc-9a46-c291427b5b45
-- title:
--   Transvection Weight Vec Expansion
-- statement:
--   Definitions and structural lemmas for Transvection Weight Vec Expansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TransvectionWeightVecExpansion.lean

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_34.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialRepTransvectionEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.AlgWtHW
namespace GlobalTheory.UnipotentWeights
noncomputable def tGL {n : ℕ} {i j : Fin n} (h : i ≠ j) (c : ℂ) : GL (Fin n) ℂ :=
  ⟨transvection i j c, transvection i j (-c),
    by rw [transvection_mul_transvection_same i j h]; simp,
    by rw [transvection_mul_transvection_same i j h]; simp⟩
end GlobalTheory.UnipotentWeights
namespace GlobalTheory.UnipotentWeights
end GlobalTheory.UnipotentWeights
namespace GlobalTheory
end GlobalTheory


