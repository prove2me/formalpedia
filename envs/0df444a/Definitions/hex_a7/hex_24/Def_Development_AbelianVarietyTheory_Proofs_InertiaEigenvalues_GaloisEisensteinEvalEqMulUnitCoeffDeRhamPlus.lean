-- Prove2me | Definitions.hex_a7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisEisensteinEvalEqMulUnitCoeffDeRhamPlus
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisEisensteinEvalEqMulUnitCoeffDeRhamPlus
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:17:22.562945+00:00
-- url     : https://prove2.me/theorems/a724a784-c80d-50eb-bf98-bd75fa6b77c4
-- title:
--   Galois Eisenstein Eval Eq Mul Unit Coeff De Rham Plus
-- statement:
--   Definitions and structural lemmas for Galois Eisenstein Eval Eq Mul Unit Coeff De Rham Plus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisEisensteinEvalEqMulUnitCoeffDeRhamPlus.lean

import Mathlib
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
namespace GlobalTheory.GalStep
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.GalStep


