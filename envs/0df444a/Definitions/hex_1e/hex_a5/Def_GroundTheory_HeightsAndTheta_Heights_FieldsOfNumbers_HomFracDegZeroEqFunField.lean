-- Prove2me | Definitions.hex_1e.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_HomFracDegZeroEqFunField
-- name    : GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_HomFracDegZeroEqFunField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T23:30:43.884906+00:00
-- url     : https://prove2.me/theorems/1ea5c46a-81a3-44b4-9e1b-1cf95fbfc807
-- title:
--   Hom Frac Deg Zero Eq Fun Field
-- statement:
--   Definitions and structural lemmas for Hom Frac Deg Zero Eq Fun Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FieldsOfNumbers/HomFracDegZeroEqFunField.lean

import Mathlib
import Definitions.hex_3c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Statements
import Definitions.hex_01.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PfContractedHypothesesExample
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.FieldNumbers
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
section
variable {F : Type*} [Field F] {K : Type*} {ι : K → Type*}
variable [DecidableEq K]
end
end GroundTheory.Heights₂.Heights.FieldNumbers


