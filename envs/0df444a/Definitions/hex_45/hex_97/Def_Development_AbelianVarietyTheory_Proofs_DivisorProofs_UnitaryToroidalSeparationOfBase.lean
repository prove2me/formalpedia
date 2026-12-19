-- Prove2me | Definitions.hex_45.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToroidalSeparationOfBase
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToroidalSeparationOfBase
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T11:48:02.003506+00:00
-- url     : https://prove2.me/theorems/4597cdc3-7231-5b61-9529-2e1cf2de2589
-- title:
--   Unitary Toroidal Separation Of Base
-- statement:
--   Definitions and structural lemmas for Unitary Toroidal Separation Of Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryToroidalSeparationOfBase.lean

import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_3e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdlAlongComapEq
import Definitions.hex_ef.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleTwistNormalisedBlowupNoetherianDomain
import Definitions.hex_a1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIntegralCompactificationsExistStatement
import Definitions.hex_b3.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCompactificationExistsBoundaryIdealStatement
import Definitions.hex_ee.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparationNormalizedBlowupUnitaryCompactificatioStatement
import Definitions.hex_a8.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreNormalProjectiveAmpleCharZeroStatement
import Definitions.hex_04.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormBl
import Definitions.hex_1e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefIntersectionNumberNonnegSubscheme
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
noncomputable section
namespace GlobalTheory.UPoincTop
end GlobalTheory.UPoincTop


