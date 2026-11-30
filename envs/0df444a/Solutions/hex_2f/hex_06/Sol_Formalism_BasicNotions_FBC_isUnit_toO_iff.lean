-- Prove2me | solution 1 for Formalism.BasicNotions.FBC.isUnit_toO_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:57:43.70882+00:00
-- url     : https://prove2.me/submissions/ff5f44d6-de35-4376-8dd5-500379c321e5

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_d3.hex_7f.Thm_Formalism_BasicNotions_FBC_toO_spec
import Theorems.hex_21.hex_99.Thm_Formalism_BasicNotions_FBC_isUnit_of_val_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.FBC
open TensorProduct IsLocalRing
open IsDedekindDomain
variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (w : HeightOneSpectrum A)
  {O Kf : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf]
  (σ : K →+* Kf) (hσ : ∀ x : K, w.valuation K x ≤ 1 ↔ σ x ∈ Set.range (algebraMap O Kf))
namespace Formalism.BasicNotions.FBC
theorem _root_.solution (a : A) : IsUnit (toO w σ hσ a) ↔ a ∉ w.asIdeal := by
  constructor
  · intro h ha
    have hlt : w.valuation K (algebraMap A K a) < 1 := (w.valuation_lt_one_iff_mem a).2 ha
    obtain ⟨d, hd⟩ := h.exists_right_inv
    have ha0 : algebraMap A K a ≠ 0 := by
      intro h0
      have := congrArg (algebraMap O Kf) hd
      rw [map_mul, toO_spec, h0, map_zero, zero_mul, map_one] at this
      exact zero_ne_one this
    have h1 : σ (algebraMap A K a)⁻¹ = algebraMap O Kf d := by
      have := congrArg (algebraMap O Kf) hd
      rw [map_mul, toO_spec, map_one] at this
      rw [map_inv₀]
      exact inv_eq_of_mul_eq_one_right this
    have h2 : w.valuation K (algebraMap A K a)⁻¹ ≤ 1 := (hσ _).2 ⟨d, h1.symm⟩
    rw [map_inv₀] at h2
    have h3 : (1 : WithZero (Multiplicative ℤ)) ≤ w.valuation K (algebraMap A K a) := by
      have hv0 : w.valuation K (algebraMap A K a) ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
      exact (inv_le_one₀ (zero_lt_iff.2 hv0)).1 h2
    exact absurd hlt (not_lt.2 h3)
  · intro ha
    exact isUnit_of_val_one w σ hσ _ ((HeightOneSpectrum.valuation_eq_one_iff_notMem w).2 ha) _ (toO_spec w σ hσ a)
end Formalism.BasicNotions.FBC
