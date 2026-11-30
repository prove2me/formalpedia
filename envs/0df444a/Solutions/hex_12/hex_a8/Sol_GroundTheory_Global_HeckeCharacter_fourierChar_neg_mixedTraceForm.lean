-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.fourierChar_neg_mixedTraceForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:34:33.420127+00:00
-- url     : https://prove2.me/submissions/b1879ab7-871d-4a1f-9ca3-7945c90e959a

import Mathlib
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
import Definitions.hex_42.hex_99.Def_GroundTheory_GlobalFields_TateThesis_GaussianComplexFourier
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_21.hex_25.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierInfinite
import Theorems.hex_46.hex_10.Thm_GroundTheory_Global_addChar_map_finsetSum
import Theorems.hex_d6.hex_63.Thm_P2M_GroundTheory_Global_mixedTraceForm_apply__be78fc251b6f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace MeasureTheory Complex ComplexConjugate NumberField.mixedEmbedding
open scoped Real FourierTransform Classical
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution (x y : mixedSpace K) :
    ((𝐞 (-mixedTraceForm K x y) : Circle) : ℂ) =
      (∏ w : {w // IsReal w}, ((𝐞 (-(x.1 w * y.1 w)) : Circle) : ℂ)) *
        ∏ w : {w // IsComplex w}, ((𝐞 (-(2 * (x.2 w * y.2 w).re)) : Circle) : ℂ) := by
  rw [mixedTraceForm_apply', neg_add, AddChar.map_add_eq_mul, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, addChar_map_finsetSum, addChar_map_finsetSum, Circle.coe_mul]
  congr 1 <;> exact map_prod Circle.coeHom _ _
end GroundTheory.Global.HeckeCharacter
