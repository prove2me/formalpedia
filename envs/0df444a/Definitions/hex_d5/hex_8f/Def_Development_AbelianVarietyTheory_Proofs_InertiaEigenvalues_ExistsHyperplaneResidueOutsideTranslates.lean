-- Prove2me | Definitions.hex_d5.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHyperplaneResidueOutsideTranslates
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHyperplaneResidueOutsideTranslates
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T13:07:29.173578+00:00
-- url     : https://prove2.me/theorems/d58fd6b2-4349-47b7-96c9-386f72ec1ba2
-- title:
--   Exists Hyperplane Residue Outside Translates
-- statement:
--   Definitions and structural lemmas for Exists Hyperplane Residue Outside Translates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHyperplaneResidueOutsideTranslates.lean

import Mathlib
import Definitions.hex_d6.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsResidueAnnihilatorOfNotStandardColumnFormAStatement
import Definitions.hex_45.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidueTopFactorThroughBottomStatement
import Definitions.hex_d4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrMatrixProjPreimageStatement
import Definitions.hex_a1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlFactorFromBlocksModUniformizerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators


