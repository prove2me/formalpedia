-- Prove2me | solution 1 for GlobalTheory.IsoPull.qV_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:56:49.244961+00:00
-- url     : https://prove2.me/submissions/7022cbef-8f4b-437d-91c8-9faf8d01ce63

import Mathlib
import Definitions.hex_4c.hex_00.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_TendstoUnderCofinite
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingEquivPlaceCorrespondencePlaceUnder
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix
open GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.IsoPull
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
variable {e : K ≃+* M} {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 M)}
namespace GlobalTheory.IsoPull
theorem _root_.solution (h : Over e v w) : Formalism.UG.qV M w = Formalism.UG.qV K v := by
  have e1 : w.asIdeal = v.asIdeal.map (RingOfIntegers.mapRingEquiv e : 𝓞 K →+* 𝓞 M) := by
    rw [show v.asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingEquiv e : 𝓞 K →+* 𝓞 M) from Ideal.ext h]
    exact (Ideal.map_comap_of_surjective _ (RingEquiv.surjective _) _).symm
  exact (Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv e) e1).toEquiv).symm
end GlobalTheory.IsoPull
