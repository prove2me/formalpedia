-- Prove2me | Definitions.hex_73.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftedCapelliDeterminantSubleadingCoeffTrace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftedCapelliDeterminantSubleadingCoeffTrace
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T20:57:01.704571+00:00
-- url     : https://prove2.me/theorems/7317bb1a-902f-5736-8a01-efd215741bbf
-- title:
--   Shifted Capelli Determinant Subleading Coeff Trace
-- statement:
--   Definitions and structural lemmas for Shifted Capelli Determinant Subleading Coeff Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftedCapelliDeterminantSubleadingCoeffTrace.lean

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
namespace GlobalTheory.CapelliNext
open Finset
variable {A : Type} [Ring A] [Algebra ℂ A]
def shiftCoeff (d : ℕ) (p q : A) (c : ℕ → A) : ℕ → A :=
  fun i => (Nat.casesOn i 0 (fun j => p * c j) : A) + (if i < d + 1 then q * c i else 0)
end GlobalTheory.CapelliNext
namespace GlobalTheory.CapelliNext
open Finset
end GlobalTheory.CapelliNext


