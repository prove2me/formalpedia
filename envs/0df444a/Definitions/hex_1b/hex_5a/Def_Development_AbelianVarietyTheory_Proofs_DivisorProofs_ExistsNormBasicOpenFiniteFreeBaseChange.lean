-- Prove2me | Definitions.hex_1b.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormBasicOpenFiniteFreeBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormBasicOpenFiniteFreeBaseChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:55:03.346229+00:00
-- url     : https://prove2.me/theorems/1b5a0c4c-3558-5f64-8e11-72249da74104
-- title:
--   Exists Norm Basic Open Finite Free Base Change
-- statement:
--   Definitions and structural lemmas for Exists Norm Basic Open Finite Free Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormBasicOpenFiniteFreeBaseChange.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ef.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRangeAppOfFlatBaseChangeEqualised
import Definitions.hex_b9.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormNotMemIffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.Mum.NormBC
open TensorProduct
end GlobalTheory.Mum.NormBC
namespace GlobalTheory.Mum.NormBC
open TensorProduct
end GlobalTheory.Mum.NormBC


