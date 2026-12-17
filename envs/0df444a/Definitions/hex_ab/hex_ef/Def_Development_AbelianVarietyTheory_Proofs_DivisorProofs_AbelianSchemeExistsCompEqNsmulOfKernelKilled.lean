-- Prove2me | Definitions.hex_ab.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeExistsCompEqNsmulOfKernelKilled
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeExistsCompEqNsmulOfKernelKilled
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:23:31.232258+00:00
-- url     : https://prove2.me/theorems/abefac4b-3fa4-5b13-851a-e236a9ea68f3
-- title:
--   Abelian Scheme Exists Comp Eq Nsmul Of Kernel Killed
-- statement:
--   Definitions and structural lemmas for Abelian Scheme Exists Comp Eq Nsmul Of Kernel Killed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeExistsCompEqNsmulOfKernelKilled.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_31.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiInverseDeg
import Definitions.hex_8e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOfIsFiniteOfDimEqAbelianVarietyHom
import Definitions.hex_fd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsogenyKernelFiniteAlgebraFinrankEqDegree
import Definitions.hex_87.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelPartOrderPrimeToP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AV.AbVar.KilledInverse
open GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.AV.KerPart GlobalTheory.AV.AbVar.InvDegInverse
variable {k : Type} [Field k]
end GlobalTheory.AV.AbVar.KilledInverse
namespace GlobalTheory.AV
end GlobalTheory.AV


