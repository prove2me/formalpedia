-- Prove2me | Definitions.hex_56.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CellLintegral
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CellLintegral
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-09T17:45:54.166108+00:00
-- url     : https://prove2.me/theorems/56dbdf99-0cdc-5ff2-ae17-0a09ad206fda
-- title:
--   Cell Lintegral
-- statement:
--   Definitions and structural lemmas for Cell Lintegral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CellLintegral.lean

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_b8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaDecompositionOffFinsetStatement
import Definitions.hex_74.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaCellsDisjointOffFinsetStatement
import Definitions.hex_60.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenAdelicUnipotentTimesIntegralOutsideSetStatement
import Definitions.hex_6e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralUniformizerTorusTranslateUnipotentQuotiStatement
import Definitions.hex_dd.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSumUnfoldingOfComplexInvariantIntegrableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal
namespace GlobalTheory.CellDec
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
end GlobalTheory.CellDec


