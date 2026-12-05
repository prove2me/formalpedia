-- Prove2me | solution 1 for GlobalTheory.UnrEuler.IdealPart.nrm_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:04:58.073033+00:00
-- url     : https://prove2.me/submissions/374139c5-64b3-44a4-b484-06da0f379a92

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_9c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateGroupPointsInjectiveMul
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
open GlobalTheory GlobalTheory.UnrEuler GlobalTheory.UnrEuler.IdealPart
theorem solution {E : Type} [Field E] [NumberField E] {𝔞 : FractionalIdeal (𝓞 E)⁰ E} (h : 𝔞 ≠ 0)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (hS : ∀ w, FractionalIdeal.count E w 𝔞 ≠ 0 → w ∈ S) :
    nrm 𝔞 = ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) ^ FractionalIdeal.count E w 𝔞 := by
  have h1 := FractionalIdeal.finprod_heightOneSpectrum_factorization' E h
  rw [finprod_eq_prod_of_mulSupport_subset (s := S)] at h1
  · unfold nrm
    conv_lhs => rw [← h1]
    rw [map_prod]
    simp only [map_zpow₀, FractionalIdeal.coeIdeal_absNorm]
    push_cast
    rfl
  · intro w hw
    refine Finset.mem_coe.2 (hS w fun h0 => hw ?_)
    simp [h0]
