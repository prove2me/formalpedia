-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.KP.kr_away_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:21:36.036726+00:00
-- url     : https://prove2.me/submissions/413d4154-7d5e-4e5b-8501-7c6bd9a230c5

import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_40.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorLatticeScaling
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_47.hex_ba.Def_Formalism_GrowthSums_FactorialBaseGrowth_Coarse
import Definitions.hex_14.hex_ae.Def_Formalism_GrowthSums_FactorialBaseGrowth_Harmonic
import Definitions.hex_7a.hex_64.Def_Formalism_GrowthSums_FactorialBaseGrowth_LogCoef
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Definitions.hex_0e.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialExpansionCoeffZeroOfDeg
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_e7.hex_c7.Def_Lemmata_MiscLemmasE_Imports
import Definitions.hex_17.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_InitialMinorTransposeMemHighestWeight
import Theorems.hex_2d.hex_96.Thm_Formalism_MainNotions_G_Joints_KP_kr_away_pow_dvd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.KP
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {R : Type} [CommRing R] [IsDomain R]
namespace Formalism.MainNotions.G.Joints.KP
theorem _root_.solution (s q : R) (hq : Prime q) (hs : ¬ q ∣ s) : Prime (algebraMap R (Localization.Away s) q) := by
  have hs0 : s ≠ 0 := fun h0 => hs (h0 ▸ dvd_zero q)
  have hinj : Function.Injective (algebraMap R (Localization.Away s)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hs0)
  have hdvd : ∀ x : R, algebraMap R (Localization.Away s) q ∣ algebraMap R (Localization.Away s) x → q ∣ x := by
    intro x hx
    have := kr_away_pow_dvd s q hq hs 1 x (by rwa [pow_one])
    rwa [pow_one] at this
  refine ⟨fun h0 => hq.ne_zero (hinj (h0.trans (map_zero _).symm)), fun hu => ?_, fun a b hab => ?_⟩
  · have h1 : algebraMap R (Localization.Away s) q ∣ algebraMap R (Localization.Away s) 1 := by
      rw [map_one]; exact hu.dvd
    exact hq.not_isUnit (isUnit_of_dvd_one (hdvd 1 h1))
  · obtain ⟨⟨a0, t1⟩, ha⟩ := IsLocalization.surj (Submonoid.powers s) a
    obtain ⟨⟨b0, t2⟩, hb⟩ := IsLocalization.surj (Submonoid.powers s) b
    have ha' : a * algebraMap R (Localization.Away s) t1 = algebraMap R (Localization.Away s) a0 := ha
    have hb' : b * algebraMap R (Localization.Away s) t2 = algebraMap R (Localization.Away s) b0 := hb
    have hu1 : IsUnit (algebraMap R (Localization.Away s) (t1 : R)) := IsLocalization.map_units _ t1
    have hu2 : IsUnit (algebraMap R (Localization.Away s) (t2 : R)) := IsLocalization.map_units _ t2
    have h1 : algebraMap R (Localization.Away s) q ∣ algebraMap R (Localization.Away s) (a0 * b0) := by
      rw [map_mul, ← ha', ← hb']
      have : a * algebraMap R (Localization.Away s) (t1 : R) * (b * algebraMap R (Localization.Away s) (t2 : R)) =
          a * b * (algebraMap R (Localization.Away s) (t1 : R) * algebraMap R (Localization.Away s) (t2 : R)) := by ring
      rw [this]
      exact Dvd.dvd.mul_right hab _
    rcases hq.dvd_or_dvd (hdvd _ h1) with h | h
    · left
      have h2 : algebraMap R (Localization.Away s) q ∣ a * algebraMap R (Localization.Away s) (t1 : R) := by
        rw [ha']; exact map_dvd _ h
      exact (hu1.dvd_mul_right).1 h2
    · right
      have h2 : algebraMap R (Localization.Away s) q ∣ b * algebraMap R (Localization.Away s) (t2 : R) := by
        rw [hb']; exact map_dvd _ h
      exact (hu2.dvd_mul_right).1 h2
end Formalism.MainNotions.G.Joints.KP
