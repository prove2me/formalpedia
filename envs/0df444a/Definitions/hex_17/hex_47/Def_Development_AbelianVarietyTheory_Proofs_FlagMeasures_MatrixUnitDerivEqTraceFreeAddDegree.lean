-- Prove2me | Definitions.hex_17.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatrixUnitDerivEqTraceFreeAddDegree
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatrixUnitDerivEqTraceFreeAddDegree
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T22:13:08.537158+00:00
-- url     : https://prove2.me/theorems/1747a6f1-b0f3-54f8-ac43-706a389f6923
-- title:
--   Matrix Unit Deriv Eq Trace Free Add Degree
-- statement:
--   Definitions and structural lemmas for Matrix Unit Deriv Eq Trace Free Add Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MatrixUnitDerivEqTraceFreeAddDegree.lean

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.CentralLetter
variable {n : ℕ}
end GlobalTheory.CentralLetter
end


