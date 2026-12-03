-- Prove2me | Definitions.hex_af.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanCommutingIsometriesBounded
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanCommutingIsometriesBounded
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T08:26:29.51593+00:00
-- url     : https://prove2.me/theorems/af71eff8-80e3-58a2-ae72-1b7f162bebe7
-- title:
--   Cartan Commuting Isometries Bounded
-- statement:
--   Definitions and structural lemmas for Cartan Commuting Isometries Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanCommutingIsometriesBounded.lean

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
namespace GlobalTheory.CartanBound
open Matrix
def cq {n : ℕ} (M θ : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : ℝ := ((θ *ᵥ x) ⬝ᵥ M *ᵥ star x).re
end GlobalTheory.CartanBound
namespace GlobalTheory
end GlobalTheory
end


