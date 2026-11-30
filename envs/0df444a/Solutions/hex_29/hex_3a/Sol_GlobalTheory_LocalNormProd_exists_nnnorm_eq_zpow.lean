-- Prove2me | solution 1 for GlobalTheory.LocalNormProd.exists_nnnorm_eq_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:11:01.323465+00:00
-- url     : https://prove2.me/submissions/630e8e23-b276-478f-a7e4-192db196a6f1

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleNormProductInteger

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.LocalNormProd
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
namespace GlobalTheory.LocalNormProd
theorem _root_.solution (x : Fv F v) (hx : x ≠ 0) :
    ∃ n : ℤ, ‖x‖₊ = (Ideal.absNorm v.asIdeal : ℝ≥0) ^ n := by
  have h0 : (Valued.v x : WithZero (Multiplicative ℤ)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  refine ⟨Multiplicative.toAdd (WithZero.unzero h0), ?_⟩
  rw [← WithZeroMulInt.toNNReal_neg_apply (NumberField.HeightOneSpectrum.absNorm_ne_zero v) h0]
  exact NNReal.eq (NumberField.FinitePlace.norm_def v x)
end GlobalTheory.LocalNormProd
