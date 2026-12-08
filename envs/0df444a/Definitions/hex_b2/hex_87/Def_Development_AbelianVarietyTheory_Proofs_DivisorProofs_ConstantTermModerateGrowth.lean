-- Prove2me | Definitions.hex_b2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermModerateGrowth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermModerateGrowth
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T02:11:54.331899+00:00
-- url     : https://prove2.me/theorems/b287a2ab-ee61-5781-ac95-124f4d6aef8f
-- title:
--   Constant Term Moderate Growth
-- statement:
--   Definitions and structural lemmas for Constant Term Moderate Growth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermModerateGrowth.lean

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscreteTopologyRatN
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_25.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSlowlyIncreasing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.AutGrowth
namespace GlobalTheory.ConstTermGrowth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.ConstTermGrowth
end


