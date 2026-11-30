-- Prove2me | Definitions.hex_0e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOpenLocalization
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOpenLocalization
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:58:23.374091+00:00
-- url     : https://prove2.me/theorems/0e60a738-1930-5521-9585-efaf3b1f9bb3
-- title:
--   Torsion Point Open Localization
-- statement:
--   Definitions and structural lemmas for Torsion Point Open Localization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointOpenLocalization.lean

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenPullbackLocalizationSpreadsStatement
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeSpreadsOutFromLocalizationStatement
import Definitions.hex_a8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenInfBasicOpenIsoTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor


