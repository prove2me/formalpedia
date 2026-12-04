-- Prove2me | Definitions.hex_71.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeCharCMSplitPlaceMulConjPlaceEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeCharCMSplitPlaceMulConjPlaceEqOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T11:49:54.315714+00:00
-- url     : https://prove2.me/theorems/71a4dca0-1fb9-5133-a7b3-2086a22f4a4c
-- title:
--   Unitary Hecke Char CMSplit Place Mul Conj Place Eq One
-- statement:
--   Definitions and structural lemmas for Unitary Hecke Char CMSplit Place Mul Conj Place Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryHeckeCharCMSplitPlaceMulConjPlaceEqOne.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
import Definitions.hex_a6.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterThetaInvariantExponent
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.BCT.SplitChar
end GlobalTheory.BCT.SplitChar


