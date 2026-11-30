-- Prove2me | solution 1 for GlobalTheory.FixedPrimeNorm.not_isSquare_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:47:49.714378+00:00
-- url     : https://prove2.me/submissions/219b152d-0184-41a0-b3d8-9448a9434cfc

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e1.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_SqSubLeNormSub
import Definitions.hex_42.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HeightOneSpectrumPlacesOverFiniteSet
import Definitions.hex_3d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_WithZeroEqOfLeExpIff
import Definitions.hex_02.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTwoPlacesOverOfIsSquareLocal
import Definitions.hex_1f.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOddOrderAtEvenElsewhere
import Definitions.hex_10.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuadraticCharNegOne
import Definitions.hex_b0.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRealSpanEqConjFixedPrimeMulRelNorm
import Theorems.hex_8e.hex_b8.Thm_GlobalTheory_FixedPrimeNorm_conj_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_64.hex_31.Thm_GlobalTheory_QNorm_conj_places_transitive
import Theorems.hex_b3.hex_5e.Thm_GlobalTheory_QNorm_two_places_of_isSquare


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.FixedPrimeNorm
open IsDedekindDomain UniqueFactorizationMonoid
open GlobalTheory.QNorm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {δ : F} {θ : E} {σ : E ≃ₐ[F] E}
namespace GlobalTheory.FixedPrimeNorm
theorem _root_.solution (hq : IsQuad δ θ σ) (s : 𝓞 E ≃+* 𝓞 E)
    (hs : ∀ x, ((s x : 𝓞 E) : E) = σ x) (w : HeightOneSpectrum (𝓞 E))
    (hw : w.asIdeal.map s = w.asIdeal) :
    ¬ IsSquare (algebraMap F ((w.under (𝓞 F)).adicCompletion F) δ) := by
  intro h
  have hss : ∀ x, s (s x) = x := fun x => RingOfIntegers.ext (by
    show ((s (s x) : 𝓞 E) : E) = x
    rw [hs, hs, conj_conj hq])
  have key : ∀ w' : HeightOneSpectrum (𝓞 E), w'.under (𝓞 F) = w.under (𝓞 F) → w' = w := by
    intro w' hw'
    rcases (conj_places_transitive F E δ θ σ hq).2 w w' hw' with h1 | h1
    · exact h1
    · ext x
      rw [← w'.valuation_lt_one_iff_mem (K := E)]
      erw [h1, ← hs]
      erw [w.valuation_lt_one_iff_mem (K := E)]
      constructor
      · intro h2
        rw [← hw, ← hss x]
        exact Ideal.mem_map_of_mem _ h2
      · intro h2
        rw [← hw]
        exact Ideal.mem_map_of_mem _ h2
  obtain ⟨w1, w2, hne, h1, h2⟩ := two_places_of_isSquare F E δ θ σ hq _ h
  exact hne ((key w1 h1).trans (key w2 h2).symm)
end GlobalTheory.FixedPrimeNorm
