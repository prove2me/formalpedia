-- Prove2me | solution 1 for GlobalTheory.Core.Int.Model.vAdd_eq_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:16:25.04282+00:00
-- url     : https://prove2.me/submissions/d55f8bca-7986-47d1-984c-0d49f8151a00

import Mathlib
import Definitions.hex_21.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PerIntOnAmb
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_cc.hex_29.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowF
import Definitions.hex_b3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGapNonemptyAndRecordNonempty
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumeratorIdealOfAntiInvariantDivisor
import Definitions.hex_47.hex_80.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AdmissiblePeriodOfPeriodInt
import Theorems.hex_f2.hex_3b.Thm_GlobalTheory_NumeratorIdeal_valuation_eq_count


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Int GlobalTheory.Core.Int.Model
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable (D : D7) (u : D.what₂.Word)
variable {D}
namespace GlobalTheory.Core.Int.Model
theorem _root_.solution (w : D.what₂.places.Pl) {y : D.what₂.LL} (hy : y ≠ 0) :
    vAdd (D.plEq w) y = FractionalIdeal.count D.what₂.LL (D.plEq w)
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 D.what₂.LL)) y) := by
  unfold vAdd
  rw [NumeratorIdeal.valuation_eq_count _ _ hy, WithZero.log_exp, neg_neg]
end GlobalTheory.Core.Int.Model
