-- Prove2me | solution 1 for GlobalTheory.UnrEuler.eulerProd_eq_of_param_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:37:42.999659+00:00
-- url     : https://prove2.me/submissions/41233d43-b3eb-4ec3-bbff-6c3adce199ae

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTorsionPointCompat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
section Factor
end Factor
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
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
open GlobalTheory GlobalTheory.UnrEuler
theorem solution {K : Type} [Field K] [NumberField K]
    {T T' : Set (HeightOneSpectrum (𝓞 K))} {c : Fam K} (hT : T' ⊆ T) (h : ∀ w ∈ T, w ∉ T' → c w = 0) (s : ℂ) :
    eulerProd T' c s = eulerProd T c s := by
  have e1 := tprod_subtype T'ᶜ (fun w => locL c w s)
  have e2 := tprod_subtype Tᶜ (fun w => locL c w s)
  refine e1.trans (Eq.trans (tprod_congr fun w => ?_) e2.symm)
  by_cases h1 : w ∈ T'
  · rw [Set.mulIndicator_of_notMem (by simpa using h1), Set.mulIndicator_of_notMem (by simpa using hT h1)]
  · by_cases h2 : w ∈ T
    · rw [Set.mulIndicator_of_mem (by simpa using h1), Set.mulIndicator_of_notMem (by simpa using h2), locL,
        h w h2 h1, eulerFac_zero]
    · rw [Set.mulIndicator_of_mem (by simpa using h1), Set.mulIndicator_of_mem (by simpa using h2)]
