-- Prove2me | Definitions.hex_e8.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NpOfFinrankPrimeOfIsPrimitiveRoot
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NpOfFinrankPrimeOfIsPrimitiveRoot
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T20:09:18.135678+00:00
-- url     : https://prove2.me/theorems/e80c4321-5a6f-558e-b231-27495a089888
-- title:
--   Np Of Finrank Prime Of Is Primitive Root
-- statement:
--   Definitions and structural lemmas for Np Of Finrank Prime Of Is Primitive Root, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/NpOfFinrankPrimeOfIsPrimitiveRoot.lean

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_8b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_KummerGalois
import Definitions.hex_12.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdmissiblePlacesContainingPrimeSupersetMon
import Definitions.hex_ce.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSupersetMemSUnits
import Definitions.hex_83.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitMemKummerNormsOfLocalNormsStatement
import Definitions.hex_69.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemUnitsLocalKummerNormsOfBaseChangeNormStatement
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


