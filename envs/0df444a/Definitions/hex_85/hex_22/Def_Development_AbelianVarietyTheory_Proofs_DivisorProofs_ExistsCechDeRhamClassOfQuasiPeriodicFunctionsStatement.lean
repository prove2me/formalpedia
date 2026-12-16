-- Prove2me | Definitions.hex_85.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechDeRhamClassOfQuasiPeriodicFunctionsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechDeRhamClassOfQuasiPeriodicFunctionsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:22:27.385983+00:00
-- url     : https://prove2.me/theorems/8522f04a-0974-5d0f-b829-644b63e9f7ae
-- title:
--   Exists Cech De Rham Class Of Quasi Periodic Functions Statement
-- statement:
--   Definitions and structural lemmas for Exists Cech De Rham Class Of Quasi Periodic Functions Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCechDeRhamClassOfQuasiPeriodicFunctionsStatement.lean

import Mathlib
import Definitions.hex_74.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechDeRhamClassOfQuasiPeriodicFunctions
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory


