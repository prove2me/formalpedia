-- Prove2me | Definitions.hex_af.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpreadTorsorToEtaleAlgebra
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpreadTorsorToEtaleAlgebra
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T10:43:12.561161+00:00
-- url     : https://prove2.me/theorems/af02ad06-b6d2-58c1-9fba-91a6220f85f9
-- title:
--   Spread Torsor To Etale Algebra
-- statement:
--   Definitions and structural lemmas for Spread Torsor To Etale Algebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpreadTorsorToEtaleAlgebra.lean

import Mathlib
import Definitions.hex_88.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivialIff
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFilteredColimitFiniteTypeIntRings
import Definitions.hex_a4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFibMapAlgebraMap
import Definitions.hex_73.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleFactorOfIndEtAtPrimeStatement
import Definitions.hex_e2.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZmodTorsorModelOfFilteredColimitStatement
import Definitions.hex_27.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleLiftGenericFibreOfFactorizationStatement
import Definitions.hex_34.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorBaseChangeZmodStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial CategoryTheory Limits
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.LocAcyc
end GlobalTheory.LocAcyc


