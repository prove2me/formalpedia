-- Prove2me | Definitions.hex_4f.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ArchimedeanDerivatives_HasFDerivAtExpF
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ArchimedeanDerivatives_HasFDerivAtExpF
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:40:44.304739+00:00
-- url     : https://prove2.me/theorems/4fdeb8d7-5395-5296-93dc-14eaf2e47cb2
-- title:
--   Has FDeriv At Exp F
-- statement:
--   Definitions and structural lemmas for Has FDeriv At Exp F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ArchimedeanSchwartz/ArchimedeanDerivatives/HasFDerivAtExpF.lean

import Definitions.hex_99.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ShiftOf
import Definitions.hex_c7.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ArchimedeanDerivatives_IntegralHWMul
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep
open scoped ContDiff
namespace UpperTheory.V.Z.Inf.FourDH
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def pairL (y : Lie K n) : Lie K n →L[ℝ] ℝ :=
  ∑ w : InfinitePlace K, ∑ a : Fin n, ∑ b : Fin n, Complex.reCLM.comp (y b a w •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : InfinitePlace K => ℂ) w).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Cinf K) b).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → Cinf K) a))))
def expF (e : ℝ) (y : Lie K n) (x : Lie K n) : ℂ := Complex.exp (Complex.I * e * (pairL y x : ℂ))
variable [IsTotallyComplex K]
end UpperTheory.V.Z.Inf.FourDH


