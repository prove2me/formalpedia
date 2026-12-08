-- Prove2me | Definitions.hex_87.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraExistsReproducingTestFunctionGL
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraExistsReproducingTestFunctionGL
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T06:54:14.535626+00:00
-- url     : https://prove2.me/theorems/87d82c00-9d64-5839-abb9-dba85e0d19c8
-- title:
--   Harish Chandra Exists Reproducing Test Function GL
-- statement:
--   Definitions and structural lemmas for Harish Chandra Exists Reproducing Test Function GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraExistsReproducingTestFunctionGL.lean

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_de.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZeroMemSphSpace
import Definitions.hex_01.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarishChandraReproducingFunctionGLinfinityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep
namespace GlobalTheory.HCAlphaGL
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.HCAlphaGL
end


