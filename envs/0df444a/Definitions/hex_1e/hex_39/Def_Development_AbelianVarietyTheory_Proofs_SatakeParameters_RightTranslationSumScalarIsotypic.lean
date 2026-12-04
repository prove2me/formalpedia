-- Prove2me | Definitions.hex_1e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RightTranslationSumScalarIsotypic
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_RightTranslationSumScalarIsotypic
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T02:17:19.194577+00:00
-- url     : https://prove2.me/theorems/1e39d082-063c-5152-a2ef-7aee41dcf8d7
-- title:
--   Right Translation Sum Scalar Isotypic
-- statement:
--   Definitions and structural lemmas for Right Translation Sum Scalar Isotypic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RightTranslationSumScalarIsotypic.lean

import Mathlib
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut
noncomputable section
namespace GlobalTheory.SumTransIso
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
end GlobalTheory.SumTransIso


