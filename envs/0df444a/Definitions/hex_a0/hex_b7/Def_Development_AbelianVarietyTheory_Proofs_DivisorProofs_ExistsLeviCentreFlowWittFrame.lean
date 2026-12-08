-- Prove2me | Definitions.hex_a0.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviCentreFlowWittFrame
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviCentreFlowWittFrame
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T04:17:23.288844+00:00
-- url     : https://prove2.me/theorems/a0b73d2d-9d33-5e25-855e-4e78256a202f
-- title:
--   Exists Levi Centre Flow Witt Frame
-- statement:
--   Definitions and structural lemmas for Exists Levi Centre Flow Witt Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviCentreFlowWittFrame.lean

import Mathlib
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_19.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealIdeleFlow
import Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousSplitTorusSection
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusElementUnique
import Definitions.hex_c8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusElementMul
import Definitions.hex_89.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusInLeviParabolic
import Definitions.hex_a9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicFrameTorusElementMatrixEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.ResidueFlow
open Matrix GlobalTheory.StdPar GlobalTheory.IdTorus
open Formalism.UG (cT)
open GlobalTheory.Doubling (conjUnit)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
end GlobalTheory.ResidueFlow
end


