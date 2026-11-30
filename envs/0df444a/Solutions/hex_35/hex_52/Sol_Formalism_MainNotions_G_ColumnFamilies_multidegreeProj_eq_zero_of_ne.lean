-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.multidegreeProj_eq_zero_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:13:25.585923+00:00
-- url     : https://prove2.me/submissions/edc98c86-f89f-4883-a819-127234b16eeb

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
import Definitions.hex_7e.hex_42.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IsotypicSumInfStandardWordsOutsideEqBot
import Theorems.hex_3d.hex_96.Thm_Formalism_MainNotions_G_ColumnFamilies_coeff_multidegreeProj_of_multidegree_eq
import Theorems.hex_f1.hex_db.Thm_Formalism_MainNotions_G_Joints_polProj_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
variable {K : Type*} [Field K] {ι : Type*} {r : ℕ}
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (d d' : ι → ℕ) (hne : d' ≠ d) (H : MvPolynomial (ι × Fin r) K) (hH : H ∈ Pol K r d') :
    polProj K d H = 0 := by
  ext m
  rw [coeff_zero]
  by_cases hm : ∀ i, multideg m i = d i
  · rw [coeff_multidegreeProj_of_multidegree_eq d H m hm]
    by_contra hc
    have hmem : m ∈ H.support := MvPolynomial.mem_support_iff.2 hc
    have := ((MvPolynomial.mem_restrictSupport_iff _).1 hH) hmem
    apply hne
    funext i
    rw [← hm i]
    exact (this i).symm
  · by_contra hc
    have hmem : m ∈ (polProj K d H).support := MvPolynomial.mem_support_iff.2 hc
    exact hm (((MvPolynomial.mem_restrictSupport_iff _).1 (polProj_mem d H)) hmem)
end Formalism.MainNotions.G.ColumnFamilies
