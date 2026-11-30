-- Prove2me | Definitions.hex_86.hex_24.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitFormulaDirichletZerosRightHalf
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitFormulaDirichletZerosRightHalf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T03:22:30.800157+00:00
-- url     : https://prove2.me/theorems/86245043-f02e-5f84-a514-6e08f1407a1d
-- title:
--   Explicit Formula Dirichlet Zeros Right Half
-- statement:
--   Definitions and structural lemmas for Explicit Formula Dirichlet Zeros Right Half, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitFormulaDirichletZerosRightHalf.lean

import Mathlib
import Definitions.hex_50.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ZerosDisc
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_e4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZerosInWindowFiniteAndPosOrder
import Definitions.hex_5a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZeroSymmetry
import Definitions.hex_47.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumIndicatorLeZsumR
import Definitions.hex_22.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogDerivSeriesOfExplicit
import Definitions.hex_f2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZeroCountHolds
import Definitions.hex_b3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitFormulaClosedStatement
import Definitions.hex_28.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DirichletLZerosEqPrimitiveCharacterZerosStatement
import Definitions.hex_6b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDirichletLFunctionZeroGapNearOneStatement
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_Mem_An_ZeroWindow_finite_and_one_le_zmult

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology GlobalTheory.Lin
open scoped Classical
namespace GlobalTheory.ExplicitFormulaRight
open GlobalTheory.Mem.An
theorem zfin {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t T : ℝ) :
    (zerosIn χ t T).Finite := (ZeroWindow.finite_and_one_le_zmult q χ t T).1
end GlobalTheory.ExplicitFormulaRight


