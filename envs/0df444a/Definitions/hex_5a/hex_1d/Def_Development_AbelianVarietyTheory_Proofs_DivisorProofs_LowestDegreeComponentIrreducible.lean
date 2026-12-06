-- Prove2me | Definitions.hex_5a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentIrreducible
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentIrreducible
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T23:00:42.522519+00:00
-- url     : https://prove2.me/theorems/5a1dada8-f4c8-5f70-9c0f-c5a8f98148d8
-- title:
--   Lowest Degree Component Irreducible
-- statement:
--   Definitions and structural lemmas for Lowest Degree Component Irreducible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestDegreeComponentIrreducible.lean

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_22.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsStableDisjoint
import Definitions.hex_30.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JointHighestWeightHarmonicMultiplicityOneCoverin
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_ef.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFockAct1Diag
import Definitions.hex_8e.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionRowCapelliFormulaStatement
import Definitions.hex_ab.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliHighestWeightVanishingStatement
import Definitions.hex_35.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointHighestStatement
import Definitions.hex_04.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowIrreducibleKStableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
namespace GlobalTheory.LowIrr
open MvPolynomial Formalism.BasicNotions.TH
end GlobalTheory.LowIrr


