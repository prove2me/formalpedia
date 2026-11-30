-- Prove2me | solution 1 for GroundTheory.Global.mem_fractionalIdeal_iff_forall_valuation_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:00:36.382071+00:00
-- url     : https://prove2.me/submissions/77ba5f28-a745-4cf1-b785-ea303cdbcaa0

import Mathlib
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_25.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_TraceLatticePoisson
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Theorems.hex_40.hex_b1.Thm_GroundTheory_Global_valuation_le_of_mem_fractionalIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  MeasureTheory Measure Filter WithZero
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (k : K) :
    k ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ↔ ∀ v : HeightOneSpectrum (𝓞 K),
      v.valuation K k ≤ exp (-FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K)) := by
  refine ⟨fun hk v ↦ valuation_le_of_mem_fractionalIdeal v hk, fun hk ↦ ?_⟩
  rw [← inv_inv (I : FractionalIdeal (𝓞 K)⁰ K),
    FractionalIdeal.mem_inv_iff (inv_ne_zero I.ne_zero)]
  intro y hy
  have hint : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K (k * y) ≤ 1 := by
    intro v
    have h2 := valuation_le_of_mem_fractionalIdeal v hy
    rw [FractionalIdeal.count_inv] at h2
    rw [map_mul]
    calc v.valuation K k * v.valuation K y
        ≤ exp (-FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K)) *
          exp (- -FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K)) :=
          mul_le_mul' (hk v) h2
      _ = 1 := by rw [← exp_add, neg_neg, neg_add_cancel, exp_zero]
  obtain ⟨r, hr⟩ := mem_integers_of_valuation_le_one (R := 𝓞 K) K (k * y) hint
  exact (FractionalIdeal.mem_one_iff _).mpr ⟨r, hr⟩
end GroundTheory.Global
