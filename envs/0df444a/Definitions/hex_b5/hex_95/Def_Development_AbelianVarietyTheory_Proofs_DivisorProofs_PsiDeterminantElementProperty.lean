-- Prove2me | Definitions.hex_b5.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiDeterminantElementProperty
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiDeterminantElementProperty
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:21:09.017616+00:00
-- url     : https://prove2.me/theorems/b595bf7e-19b9-5049-9ef3-0f7733dfa76a
-- title:
--   Psi Determinant Element Property
-- statement:
--   Definitions and structural lemmas for Psi Determinant Element Property, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiDeterminantElementProperty.lean

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_bd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfElementThetaCompatibleStatement
import Definitions.hex_e0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeadDet
import Definitions.hex_7e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeadMulUnique
import Definitions.hex_17.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTensorExists
import Definitions.hex_c3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantFrameComparisonUnitStatement
import Definitions.hex_68.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantValuationOrderStatement
import Definitions.hex_26.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantValuationOrderSumStatement
import Definitions.hex_12.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantValuationIotaScalarStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
namespace GlobalTheory.DetInv
end GlobalTheory.DetInv


