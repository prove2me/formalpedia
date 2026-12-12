-- Prove2me | Definitions.hex_e4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertHomCompatibleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertHomCompatibleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:08:46.653696+00:00
-- url     : https://prove2.me/theorems/e497858e-cec6-5f84-8e0d-c65b064eb0f3
-- title:
--   Appell Humbert Hom Compatible Statement
-- statement:
--   Definitions and structural lemmas for Appell Humbert Hom Compatible Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppellHumbertHomCompatibleStatement.lean

import Mathlib
import Definitions.hex_fa.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertHomCompatible
import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory


