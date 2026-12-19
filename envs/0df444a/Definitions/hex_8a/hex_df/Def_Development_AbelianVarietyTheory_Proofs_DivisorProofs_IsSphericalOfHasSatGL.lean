-- Prove2me | Definitions.hex_8a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSphericalOfHasSatGL
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSphericalOfHasSatGL
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T15:25:49.629822+00:00
-- url     : https://prove2.me/theorems/8adff7e3-5dc8-50f8-8657-deb0d2366540
-- title:
--   Is Spherical Of Has Sat GL
-- statement:
--   Definitions and structural lemmas for Is Spherical Of Has Sat GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSphericalOfHasSatGL.lean

import Mathlib
import Definitions.hex_05.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologicalLocalComponentExponents
import Definitions.hex_45.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CohomologicalCsdTemperedUnrOfFull
import Definitions.hex_34.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSphericalTwistOfUnr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.GenericUnitary
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.TempSatUnr
open GlobalTheory.TempSat
end GlobalTheory.TempSatUnr


