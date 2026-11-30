-- Prove2me | Definitions.hex_96.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsSupLocalKummerNormsNeTop
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsSupLocalKummerNormsNeTop
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T12:57:11.382424+00:00
-- url     : https://prove2.me/theorems/96facfe4-5e7e-53ca-9109-ae3c0000a8fc
-- title:
--   SUnits Sup Local Kummer Norms Ne Top
-- statement:
--   Definitions and structural lemmas for SUnits Sup Local Kummer Norms Ne Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/SUnitsSupLocalKummerNormsNeTop.lean

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_09.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FirstInequalitySUnitsPrimeDegreeStatement
import Definitions.hex_d7.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitsMappingToPowersLeUnitsLocalKummerNormsStatement
import Definitions.hex_bc.hex_03.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowCountPlacesNotLocalPowerLeIndexStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
namespace GlobalTheory.CNorm
end GlobalTheory.CNorm


