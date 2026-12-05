-- Prove2me | solution 1 for GlobalTheory.PlaneSkewIdeal.valuation_le_one_of_trace
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:12:10.383731+00:00
-- url     : https://prove2.me/submissions/573251d9-e005-4ec2-aa31-030be6a127cc

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_25.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentCoprimeAtGoodPlacesStatement
import Definitions.hex_a1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprimeLt
import Theorems.hex_66.hex_9b.Thm_GlobalTheory_UnrEuler_diffE_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open scoped nonZeroDivisors Matrix TensorProduct
open Formalism.L2.Host (aboveF)
noncomputable section
open GlobalTheory GlobalTheory.PlaneSkewIdeal
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
theorem solution (hw : FractionalIdeal.count E w (diffE E) = 0) {x : E}
    (hx : ∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E (o * x))) : w.valuation E x ≤ 1 := by
  have h1 : x ∈ (diffE E)⁻¹ := by
    unfold diffE
    rw [coeIdeal_differentIdeal ℤ ℚ, inv_inv, FractionalIdeal.mem_dual (one_ne_zero : (1 : FractionalIdeal (𝓞 E)⁰ E) ≠ 0)]
    intro a ha
    obtain ⟨o, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 ha
    rw [Algebra.traceForm_apply, mul_comm]
    obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx o)
    exact ⟨k, hk⟩
  have h2 : ¬ differentIdeal ℤ (𝓞 E) ≤ w.asIdeal := fun hle => by
    have := FractionalIdeal.count_mono E w (diffE_ne_zero (E := E))
      ((FractionalIdeal.coeIdeal_le_coeIdeal E).2 hle)
    rw [hw, FractionalIdeal.count_self] at this
    omega
  obtain ⟨d, hd, hdw⟩ := SetLike.not_le_iff_exists.1 h2
  have h3 : algebraMap (𝓞 E) E d * x ∈ (1 : FractionalIdeal (𝓞 E)⁰ E) := by
    rw [← mul_inv_cancel₀ (diffE_ne_zero (E := E))]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_coeIdeal_of_mem _ hd) h1
  obtain ⟨m, hm⟩ := (FractionalIdeal.mem_one_iff _).1 h3
  have h4 : w.valuation E (algebraMap (𝓞 E) E m) ≤ 1 := w.valuation_le_one (K := E) m
  rwa [hm, map_mul, (w.valuation_eq_one_iff_notMem (K := E)).2 hdw, one_mul] at h4
