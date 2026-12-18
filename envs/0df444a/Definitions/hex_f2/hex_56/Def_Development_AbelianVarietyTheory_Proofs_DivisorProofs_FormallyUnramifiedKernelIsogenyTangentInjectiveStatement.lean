-- Prove2me | Definitions.hex_f2.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyUnramifiedKernelIsogenyTangentInjectiveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyUnramifiedKernelIsogenyTangentInjectiveStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T04:02:05.552586+00:00
-- url     : https://prove2.me/theorems/f2563d0e-8b1a-5329-a782-d980b7a4d594
-- title:
--   Formally Unramified Kernel Isogeny Tangent Injective Statement
-- statement:
--   Definitions and structural lemmas for Formally Unramified Kernel Isogeny Tangent Injective Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormallyUnramifiedKernelIsogenyTangentInjectiveStatement.lean

import Mathlib
import Definitions.hex_66.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyUnramifiedKernelIsogenyTangentInjective
import Mathlib
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionBySetPowOfDivisibleNumberFieldStatement
import Definitions.hex_87.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIsAlgClosedStatement
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_97.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionGeometricPointsEqPowTwoDim
import Definitions.hex_2d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsogenyAndPrimeDvdDegOfDvdNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev
open scoped TensorProduct
open GlobalTheory.AV GlobalTheory.AV.AbVar
open scoped CategoryTheory.Obj CategoryTheory.MonObj


