-- Prove2me | solution 1 for GlobalTheory.ZetaPartial.invSq_le_half
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:33:03.711194+00:00
-- url     : https://prove2.me/submissions/4163cb21-b8d1-4c13-bb1d-5b1db952ef3d

import Mathlib
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_1a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLFactorProductBounded
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
namespace GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
section Product
variable {K : Type} [Field K] [NumberField K]
private theorem portHelper64a1e6e9c806 (w : HeightOneSpectrum (𝓞 K)) : 1 < Ideal.absNorm w.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm w
end Product
end GlobalTheory.LFun
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ZetaPartial
open Formalism.L2.Host (aboveF)
variable {E : Type} [Field E] [NumberField E]

theorem solution (w : HeightOneSpectrum (𝓞 E)) : invSq w ≤ 1 / 2 := by
  have hN : (1 : ℝ) < ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) := by exact_mod_cast GlobalTheory.LFun.portHelper64a1e6e9c806 w
  have hN2 : (2 : ℝ) ≤ ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) := by
    have := GlobalTheory.LFun.portHelper64a1e6e9c806 w
    exact_mod_cast this
  unfold invSq
  calc ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ (-(2 : ℝ)) ≤ ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num)
    _ = ((Ideal.absNorm w.asIdeal : ℕ) : ℝ)⁻¹ := Real.rpow_neg_one _
    _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hN2
    _ = 1 / 2 := by norm_num
