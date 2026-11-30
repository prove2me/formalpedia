-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_BCMult_intersectionNumber_baseChange_fb64601cbaa9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:44:40.393892+00:00
-- url     : https://prove2.me/submissions/cbf0df25-f109-4f83-82a4-d8cfe1278046

import Mathlib
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
import Definitions.hex_bc.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PReducedCutLength
import Definitions.hex_24.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBCMult
import Theorems.hex_c5.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_Inter_BCMultProof_length_quot_map_of_flat_03ab90cf931e
import Theorems.hex_6d.hex_03.Thm_P2M_GroundTheory_Heights__Heights_Inter_BCMultProof_flat_map_ead5ae7ab6b8
import Theorems.hex_41.hex_98.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_intersectionNumber_baseChange_006254404d6b
import Theorems.hex_96.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_Inter_BCCommon_intersectionNumber_baseChange_d7573acd4eb7
import Theorems.hex_5d.hex_40.Thm_P2M_GroundTheory_Heights__Heights_Inter_BCDeg_intersectionNumber_baseChange_ff9a0aaa8a6f
import Theorems.hex_87.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_comap_extC_2984c1ec4fc9
import Theorems.hex_b2.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isRelevant_of_comap_4edecc5f4012
import Theorems.hex_94.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_sC_not_mem_a5e61ceac2f8
import Theorems.hex_96.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_Inter_ReducedCutLength_intersectionNumber_baseChange_461afd068e57
import Theorems.hex_aa.hex_85.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_length_localizedQuot_ne_top_a831a4f25617
import Theorems.hex_ff.hex_78.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_localizedQuot_subsingleton_of_not_le_5e934b8b52e3
import Theorems.hex_24.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_VerticalPartMultiplicity_length_localizedModule_quotient_981ab8107018
import Theorems.hex_c8.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_map_eq_maximalIdeal_of_isRadical_fa5b08ef435e
import Theorems.hex_19.hex_50.Thm_ReciprocityTheory_AnForm_R_comap_of_mem_minimalPrimes_extC
import Theorems.hex_7d.hex_ad.Thm_ReciprocityTheory_AnForm_R_extC_isRadical


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial IsLocalRing
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing)
noncomputable section
open BCMultProof BaseChange
namespace GroundTheory.Heights₂.Heights.Inter
namespace BCMult
theorem _root_.solution : BCMult.Statement := by
  intro K _ _ ι _ P0 e s a W Wa hP hs hsP hW hWa
  classical
  have := hP.1.isPrime
  have : W.IsPrime := hW.1.1.1
  have : Wa.IsPrime := hWa.1.1
  have hWc : Wa.comap (MvPolynomial.map (algebraMap ℚ ℂ)) = W :=
    ReciprocityTheory.AnForm.R.comap_of_mem_minimalPrimes_extC W Wa hWa
  have hrel : NumbersDVR.IsRelevant Wa := isRelevant_of_comap hW.2 hWc
  have hext : (P0 ⊔ Ideal.span {s}).map (MvPolynomial.map (algebraMap ℚ ℂ)) =
      extC P0 ⊔ Ideal.span {sC s} := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    rfl

  have hWaMin : Wa ∈ (extC P0 ⊔ Ideal.span {sC s}).minimalPrimes := by
    rw [← hext]
    refine ⟨⟨‹Wa.IsPrime›, (Ideal.map_mono hW.1.1.2).trans hWa.1.2⟩, fun Q hQ hQWa => ?_⟩
    have : Q.IsPrime := hQ.1
    have hle : Q.comap (MvPolynomial.map (algebraMap ℚ ℂ)) ≤ W := hWc ▸ Ideal.comap_mono hQWa
    have hge : W ≤ Q.comap (MvPolynomial.map (algebraMap ℚ ℂ)) :=
      hW.1.2 ⟨Ideal.IsPrime.comap _, Ideal.map_le_iff_le_comap.mp hQ.2⟩ hle
    exact hWa.2 ⟨this, Ideal.map_le_iff_le_comap.mpr hge⟩ hQWa

  have hcomp : (Localization.localRingHom W Wa (MvPolynomial.map (algebraMap ℚ ℂ)) hWc.symm).comp
      (algebraMap (MRing ι ℚ) (Localization.AtPrime W)) =
      (algebraMap (MRing ι ℂ) (Localization.AtPrime Wa)).comp
        (MvPolynomial.map (algebraMap ℚ ℂ)) :=
    RingHom.ext fun z => Localization.localRingHom_to_map _ _ _ hWc.symm z
  have hmaxL : (maximalIdeal (Localization.AtPrime W)).map
      (Localization.localRingHom W Wa (MvPolynomial.map (algebraMap ℚ ℂ)) hWc.symm) =
      maximalIdeal (Localization.AtPrime Wa) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal W (Localization.AtPrime W), Ideal.map_map, hcomp,
      ← Ideal.map_map]
    exact map_eq_maximalIdeal_of_isRadical (ReciprocityTheory.AnForm.R.extC_isRadical W) hWa
  have hflat := length_quot_map_of_flat
    (Localization.localRingHom W Wa (MvPolynomial.map (algebraMap ℚ ℂ)) hWc.symm)
    (RingHom.Flat.localRingHom flat_map Wa W hWc.symm) hmaxL
    ((P0 ⊔ Ideal.span {s}).map (algebraMap (MRing ι ℚ) (Localization.AtPrime W)))
  have hJ : ((P0 ⊔ Ideal.span {s}).map (algebraMap (MRing ι ℚ) (Localization.AtPrime W))).map
      (Localization.localRingHom W Wa (MvPolynomial.map (algebraMap ℚ ℂ)) hWc.symm) =
      (extC P0 ⊔ Ideal.span {sC s}).map (algebraMap (MRing ι ℂ) (Localization.AtPrime Wa)) := by
    rw [Ideal.map_map, hcomp, ← Ideal.map_map, hext]
  have h1 : NumbersDVR.multAt (P0 ⊔ Ideal.span {s}) W =
      NumbersDVR.multAt (extC P0 ⊔ Ideal.span {sC s}) Wa := by
    unfold NumbersDVR.multAt
    rw [ObjectsChow.VerticalPartMultiplicity.length_localizedModule_quotient,
      ObjectsChow.VerticalPartMultiplicity.length_localizedModule_quotient, ← hJ, hflat]

  have h2 : NumbersDVR.multAt (extC P0 ⊔ Ideal.span {sC s}) Wa =
      ∑ᶠ Z ∈ (extC P0).minimalPrimes, NumbersDVR.multAt (Z ⊔ Ideal.span {sC s}) Wa :=
    ReducedCutLength.intersectionNumber_baseChange (MRing ι ℂ) (extC P0) (sC s) Wa (ReciprocityTheory.AnForm.R.extC_isRadical P0)
      (fun _ hZ => sC_not_mem (comap_extC hZ) hsP) hWaMin
  have hfin : NumbersDVR.multAt (extC P0 ⊔ Ideal.span {sC s}) Wa ≠ ⊤ :=
    NumbersDVR.length_localizedQuot_ne_top _ Wa hWaMin

  have hterm : ∀ Z ∈ (extC P0).minimalPrimes, NumbersDVR.divCycle Z (sC s) Wa =
      ((NumbersDVR.multAt (Z ⊔ Ideal.span {sC s}) Wa).toNat : ℤ) := by
    intro Z hZ
    unfold NumbersDVR.divCycle
    by_cases hZW : Z ⊔ Ideal.span {sC s} ≤ Wa
    · have hm : Wa ∈ (Z ⊔ Ideal.span {sC s}).minimalPrimes :=
        ⟨⟨‹Wa.IsPrime›, hZW⟩, fun Q hQ hQW =>
          hWaMin.2 ⟨hQ.1, (sup_le_sup_right hZ.1.2 _).trans hQ.2⟩ hQW⟩
      rw [dif_pos ⟨hm, hrel⟩]
    · rw [dif_neg (fun h => hZW h.1.1.2)]
      unfold NumbersDVR.multAt
      rw [Module.length_eq_zero_iff.mpr (NumbersDVR.localizedQuot_subsingleton_of_not_le _ Wa hZW)]
      rfl
  have hL : NumbersDVR.divCycle P0 s W =
      ((NumbersDVR.multAt (P0 ⊔ Ideal.span {s}) W).toNat : ℤ) := by
    unfold NumbersDVR.divCycle
    rw [dif_pos (show W ∈ (P0 ⊔ Ideal.span {s}).minimalPrimes ∧ NumbersDVR.IsRelevant W from hW)]
  have hM : (extC P0).minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
  rw [hL, finsum_mem_congr rfl hterm, h1, h2]
  rw [h2] at hfin
  rw [finsum_mem_eq_finite_toFinset_sum _ hM] at hfin ⊢
  rw [ENat.toNat_sum fun Z hZ hZt => hfin (top_unique
    (hZt ▸ Finset.single_le_sum (fun _ _ => zero_le) hZ)), Nat.cast_sum,
    finsum_mem_eq_finite_toFinset_sum _ hM]
end BCMult
end GroundTheory.Heights₂.Heights.Inter
