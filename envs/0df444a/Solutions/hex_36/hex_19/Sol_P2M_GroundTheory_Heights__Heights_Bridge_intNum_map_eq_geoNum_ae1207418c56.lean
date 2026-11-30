-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Bridge_intNum_map_eq_geoNum_ae1207418c56
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:03:13.65614+00:00
-- url     : https://prove2.me/submissions/b74281b8-62e1-4fd6-af3e-7f7981f33d6c

import Mathlib
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_2d.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PIntNumPoint
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Theorems.hex_d5.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_Bridge_GeoNum_ker_red_0b1d28022722
import Theorems.hex_c2.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_Bridge_GeoNum_comap_map_eq_b61ea525f670
import Theorems.hex_f1.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Bridge_GeoNum_isRelevant_comap_iff_ac54f202c1a1
import Theorems.hex_66.hex_64.Thm_P2M_GroundTheory_Heights__Heights_Bridge_GeoNum_intNum_eq_geoNum_comap_82f1196bd47b
import Theorems.hex_f1.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiHomogIdeal_iff_08bad36ad538
import Theorems.hex_c6.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_relDim_eq_natCast_iff_cb89d927b72d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Bridge
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GroundTheory.Heights₂.Heights.FieldNumbers ReciprocityTheory.ChartRestriction.G
noncomputable section
open GeoNum
namespace GroundTheory.Heights₂.Heights.Bridge
theorem _root_.solution {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
    [∀ k, Fintype (ι k)] (p : ℕ) [Fact p.Prime] (n : ℕ) (V : Ideal (Geo.MRing ι))
    (hV : Geo.IsMultiProjPrime V) (hpV : (C (p : ℤ) : Geo.MRing ι) ∈ V)
    (hdim : ringKrullDim (Geo.MRing ι ⧸ V) = ((n + Fintype.card K : ℕ) : WithBot ℕ∞))
    (a : Fin n → K → ℤ) :
    intNum (ZMod p) (V.map (MvPolynomial.map (Int.castRingHom (ZMod p)))) a = Geo.geoNum n V a := by
  have hker : RingHom.ker (red (ι := ι) p) ≤ V := by
    rw [ker_red, Ideal.span_le, Set.singleton_subset_iff]
    exact hpV
  have hcm : (V.map (red p)).comap (red p) = V := comap_map_eq p hker
  have : V.IsPrime := hV.1
  have hQ : IsMultiProjPrime (V.map (red p)) := by
    refine ⟨Ideal.map_isPrime_of_surjective (red_surjective p) hker, ?_, ?_⟩
    · rw [isMultiHomogIdeal_iff]
      obtain ⟨S, hS, hVS⟩ := hV.2.1
      refine ⟨red p '' S, ?_, by rw [hVS, Ideal.map_span]⟩
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨b, hb⟩ := hS f hf
      exact ⟨b, fun m hm k => hb m (MvPolynomial.support_map_subset _ _ hm) k⟩
    · rw [← isRelevant_comap_iff p, hcm]
      exact hV.2.2
  have hd : relDim (V.map (red p)) = ((n : ℕ) : WithBot (WithTop ℤ)) := by
    rw [CutRegular.relDim_eq_natCast_iff, ← hdim]
    have := ringKrullDim_eq_of_ringEquiv (quotEquiv p (V.map (red p)))
    rw [hcm] at this
    exact this.symm
  have := intNum_eq_geoNum_comap p n _ hQ hd a
  rwa [hcm] at this
end GroundTheory.Heights₂.Heights.Bridge
