-- Prove2me | Definitions.hex_07.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalLetterRealExponentEqZeroIffIsUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalLetterRealExponentEqZeroIffIsUnitary
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T09:23:33.456202+00:00
-- url     : https://prove2.me/theorems/0765aa86-1dcc-517b-8a11-a69b68535705
-- title:
--   Cuspidal Letter Real Exponent Eq Zero Iff Is Unitary
-- statement:
--   Definitions and structural lemmas for Cuspidal Letter Real Exponent Eq Zero Iff Is Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalLetterRealExponentEqZeroIffIsUnitary.lean

import Mathlib
import Definitions.hex_9e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableAutomorphicSpace
import Definitions.hex_c8.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfIsBaseChange
import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Definitions.hex_48.hex_3c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__SquareIntegrableSegment_bbefeb6d10c2f3c2
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_b1.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitCentreDerivativeCommuteCentralEigen
import Definitions.hex_9c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdelicAbsValueCpowCharacter
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehDataUnique
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.ResW GlobalTheory.Published
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.ResW
end GlobalTheory.ResW


