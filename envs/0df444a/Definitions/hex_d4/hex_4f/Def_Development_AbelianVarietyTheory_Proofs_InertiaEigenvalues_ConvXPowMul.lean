-- Prove2me | Definitions.hex_d4.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConvXPowMul
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConvXPowMul
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T15:40:20.358478+00:00
-- url     : https://prove2.me/theorems/d44f10f1-d79b-5a70-a6ff-6a5514f2e58b
-- title:
--   Conv XPow Mul
-- statement:
--   Definitions and structural lemmas for Conv XPow Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConvXPowMul.lean

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionsSpanFullLattice
import Definitions.hex_8a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibility
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
namespace GlobalTheory.NL.Approx
section Series
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]
end Series
end GlobalTheory.NL.Approx


