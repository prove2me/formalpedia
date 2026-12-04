-- Prove2me | Definitions.hex_ac.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfInvertiblePeriodMatrix
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfInvertiblePeriodMatrix
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T21:52:00.706033+00:00
-- url     : https://prove2.me/theorems/ac0a72a7-ed28-552d-9d70-a53fd65da0eb
-- title:
--   Is De Rham Of Invertible Period Matrix
-- statement:
--   Definitions and structural lemmas for Is De Rham Of Invertible Period Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsDeRhamOfInvertiblePeriodMatrix.lean

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_b9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInvariantsEqOfInvertiblePeriodMatrixStatement
import Definitions.hex_5a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorProductBasisCoordinatesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst GlobalTheory.PMon TensorProduct Module
open scoped Formalism.Per
namespace GlobalTheory.PMon
end GlobalTheory.PMon


