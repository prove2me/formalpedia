-- Prove2me | Definitions.hex_4e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDegreeAdelicSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDegreeAdelicSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:48:22.873261+00:00
-- url     : https://prove2.me/theorems/4ebe6337-5b02-50de-b5ff-4bd2607ae4b2
-- title:
--   Hermitian Degree Adelic Sum
-- statement:
--   Definitions and structural lemmas for Hermitian Degree Adelic Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianDegreeAdelicSum.lean

import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_07.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullLatticeContainsScaledBasisStatement
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledStandardLatticePadicSumStatement
import Definitions.hex_2e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePadicGradingDetStatement
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullLatticePrimeToPBasisStatement
import Definitions.hex_11.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePadicGradingCompareStatement
import Definitions.hex_61.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicProductFormulaStatement
import Definitions.hex_ad.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPadicValNatLogEqLogStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead
open scoped ComplexOrder
namespace GlobalTheory.LieRead
end GlobalTheory.LieRead


