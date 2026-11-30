-- Prove2me | solution 1 for GlobalTheory.MomentParseval.sum_vecMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:05:49.07084+00:00
-- url     : https://prove2.me/submissions/63fd41d8-6cd6-40d9-9f3b-c8cd6e2cbff0

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_6e.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_MulVecBvecApply
import Definitions.hex_10.hex_36.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumNormSqHermTranslatesOrthonormal
import Theorems.hex_5d.hex_1d.Thm_GlobalTheory_MomentParseval_sum_norm_sq_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.MomentParseval
namespace GlobalTheory.MomentParseval
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℂ) (hV : V * Vᴴ = 1) (y : ι → ℂ) :
    ∑ e, ‖(star y ᵥ* V) e‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [sum_norm_sq_eq, sum_norm_sq_eq, Matrix.star_vecMul, star_star, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hV, Matrix.one_mulVec, dotProduct_comm]
end GlobalTheory.MomentParseval
