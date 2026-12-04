-- Prove2me | Definitions.hex_e1.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_TiltFrobeniusTeichmullerAction
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_TiltFrobeniusTeichmullerAction
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T20:15:05.488411+00:00
-- url     : https://prove2.me/theorems/e1c883e7-634b-54fd-a23a-a2024dc63196
-- title:
--   Tilt Frobenius Teichmuller Action
-- statement:
--   Definitions and structural lemmas for Tilt Frobenius Teichmuller Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/TiltFrobeniusTeichmullerAction.lean

import Definitions.hex_a2.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_WdDefs
import Definitions.hex_df.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalLetter
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module Topology Polynomial
namespace UpperTheory.V.Af.Wd
variable {l : ℕ} [hl : Fact l.Prime]
end UpperTheory.V.Af.Wd


