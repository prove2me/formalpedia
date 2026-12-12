-- Prove2me | Definitions.hex_f4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginLocalRingNoetherianFreeUnitSectionConormalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginLocalRingNoetherianFreeUnitSectionConormalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:41:59.214181+00:00
-- url     : https://prove2.me/theorems/f444815e-42a1-5361-a729-c270b76ee30d
-- title:
--   Origin Local Ring Noetherian Free Unit Section Conormal Statement
-- statement:
--   Definitions and structural lemmas for Origin Local Ring Noetherian Free Unit Section Conormal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OriginLocalRingNoetherianFreeUnitSectionConormalStatement.lean

import Mathlib
import Definitions.hex_25.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginLocalRingNoetherianFreeUnitSectionConormal
import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_fe.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalRingDualNumber
import Definitions.hex_b4.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupSchemeStalkEvalAtOriginOriginStalkConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.Heat GlobalTheory.FormalOrigin
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CoordsOrigin


