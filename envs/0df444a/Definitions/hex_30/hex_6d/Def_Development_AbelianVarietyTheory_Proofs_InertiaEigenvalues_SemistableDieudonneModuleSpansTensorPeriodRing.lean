-- Prove2me | Definitions.hex_30.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableDieudonneModuleSpansTensorPeriodRing
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableDieudonneModuleSpansTensorPeriodRing
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T06:09:55.623234+00:00
-- url     : https://prove2.me/theorems/306dccd2-e362-5b7f-946c-6cda57ebb3b0
-- title:
--   Semistable Dieudonne Module Spans Tensor Period Ring
-- statement:
--   Definitions and structural lemmas for Semistable Dieudonne Module Spans Tensor Period Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemistableDieudonneModuleSpansTensorPeriodRing.lean

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_cf.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSemistablePeriodMatrixOfIsSemistableStatement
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
namespace GlobalTheory.Pst
end GlobalTheory.Pst


