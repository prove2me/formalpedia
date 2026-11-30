-- Prove2me | Definitions.hex_5f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H2BoundedTwist
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H2BoundedTwist
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:46:30.397293+00:00
-- url     : https://prove2.me/theorems/5f294fc3-400d-469c-acc5-588df0e65ce9
-- title:
--   H2 Bounded Twist
-- statement:
--   Definitions and structural lemmas for H2 Bounded Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/H2BoundedTwist.lean

import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
noncomputable section
namespace GlobalTheory.CyclotomicH2Bound
open GlobalTheory.ShapeNeg
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end GlobalTheory.CyclotomicH2Bound


