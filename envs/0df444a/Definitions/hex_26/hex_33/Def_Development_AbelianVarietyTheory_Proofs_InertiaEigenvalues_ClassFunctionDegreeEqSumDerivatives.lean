-- Prove2me | Definitions.hex_26.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassFunctionDegreeEqSumDerivatives
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassFunctionDegreeEqSumDerivatives
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:25:30.774607+00:00
-- url     : https://prove2.me/theorems/26337398-1b8a-51ff-8707-f95620aba4b1
-- title:
--   Class Function Degree Eq Sum Derivatives
-- statement:
--   Definitions and structural lemmas for Class Function Degree Eq Sum Derivatives, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ClassFunctionDegreeEqSumDerivatives.lean

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_87.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicClassFunBlockDiagonalEqSumDerivatives
import Definitions.hex_b5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GgOneAndIsClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
namespace GlobalTheory.GLq.DegDer
variable {g : ℕ} [Fact g.Prime]
end GlobalTheory.GLq.DegDer


