-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_localization_span_singleton_dvr_7f6d44bcc003
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:56:47.779161+00:00
-- url     : https://prove2.me/submissions/d78a8b80-3b41-4f07-9217-5fd9a8d61591

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_a8.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PDiagonalLocalDVR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial IsLocalRing
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (a : A) (ha : a ≠ 0) [hP : (Ideal.span {a}).IsPrime] :
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {a})) ∧
      Irreducible (algebraMap A (Localization.AtPrime (Ideal.span {a})) a) := by
  set L := Localization.AtPrime (Ideal.span {a})
  have : IsDomain L :=
    IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {a}))
  have : IsNoetherianRing L :=
    IsLocalization.isNoetherianRing (Ideal.span {a}).primeCompl L inferInstance
  have hmax : maximalIdeal L = Ideal.span {algebraMap A L a} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {a}) L, Ideal.map_span,
      Set.image_singleton]
  have hinj : Function.Injective (algebraMap A L) :=
    IsLocalization.injective L (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {a}))
  have hne : algebraMap A L a ≠ 0 := (map_ne_zero_iff _ hinj).mpr ha
  have hnf : ¬ IsField L := by
    rw [isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot]
    exact hne
  have hdvr : IsDiscreteValuationRing L :=
    ((IsDiscreteValuationRing.TFAE L hnf).out 4 0).mp (⟨⟨_, hmax⟩⟩ : (maximalIdeal L).IsPrincipal)
  exact ⟨hdvr, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hmax⟩
end GroundTheory.Heights₂.Heights.FlagBundles
