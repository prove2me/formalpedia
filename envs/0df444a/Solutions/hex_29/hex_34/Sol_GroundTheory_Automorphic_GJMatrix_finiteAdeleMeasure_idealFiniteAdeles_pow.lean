-- Prove2me | solution 1 for GroundTheory.Automorphic.GJMatrix.finiteAdeleMeasure_idealFiniteAdeles_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:08:43.948644+00:00
-- url     : https://prove2.me/submissions/e1def1db-7e5e-4f62-8dc4-561b56bcf12d

import Mathlib
import Definitions.hex_04.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_AdelicFourier2TensorCosetIndicatorAlgebraMap
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_3f.hex_1a.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixInfinite
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Theorems.hex_36.hex_fa.Thm_GroundTheory_Global_finiteAdeleMeasure_idealFiniteAdeles_toReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure
  Filter
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic.GJMatrix
theorem _root_.solution (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ((finiteAdeleMeasure K (idealFiniteAdeles J)).toReal : ℂ) ^ Fintype.card ι =
      (((∏ _i : ι, ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
          √|(discr K : ℝ)|))⁻¹ : ℝ) : ℂ) := by
  rw [finiteAdeleMeasure_idealFiniteAdeles_toReal, Finset.prod_const, Finset.card_univ,
    Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  push_cast
  rw [← mul_inv, inv_pow]
end GroundTheory.Automorphic.GJMatrix
