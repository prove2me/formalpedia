-- Prove2me | Definitions.hex_07.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviDecompositionGradedIsotropicFlag
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviDecompositionGradedIsotropicFlag
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T22:52:54.039647+00:00
-- url     : https://prove2.me/theorems/07f030d2-ec96-568e-b1c0-2bc8594d8201
-- title:
--   Levi Decomposition Graded Isotropic Flag
-- statement:
--   Definitions and structural lemmas for Levi Decomposition Graded Isotropic Flag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviDecompositionGradedIsotropicFlag.lean

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_40.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeightPreservingPartNonLoweringUnitStatement
import Definitions.hex_f6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicFlagStabilizerNotLowerWeightStatement
import Definitions.hex_88.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OppositeIsotropicFlagStabilizerNotRaiseWeightStatement
import Definitions.hex_af.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIsotropicFlagLeviOfKeepsWeightsStatement
import Definitions.hex_29.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusElementMemIsotropicFlagLeviStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct
open GlobalTheory.Mem.UnipCocompact
open Formalism.UG (cT)
noncomputable section
namespace GlobalTheory.LeviFlag
end GlobalTheory.LeviFlag


