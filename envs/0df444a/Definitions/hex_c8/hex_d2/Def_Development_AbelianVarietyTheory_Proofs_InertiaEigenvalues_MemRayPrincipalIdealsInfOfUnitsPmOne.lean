-- Prove2me | Definitions.hex_c8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRayPrincipalIdealsInfOfUnitsPmOne
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRayPrincipalIdealsInfOfUnitsPmOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:59:36.738452+00:00
-- url     : https://prove2.me/theorems/c8d2fba9-d570-5d4d-bef5-1201692a52d5
-- title:
--   Mem Ray Principal Ideals Inf Of Units Pm One
-- statement:
--   Definitions and structural lemmas for Mem Ray Principal Ideals Inf Of Units Pm One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRayPrincipalIdealsInfOfUnitsPmOne.lean

import Mathlib
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
namespace GlobalTheory.RayPrincipalInf
open GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
variable {K : Type} [Field K] [NumberField K]
end GlobalTheory.RayPrincipalInf


