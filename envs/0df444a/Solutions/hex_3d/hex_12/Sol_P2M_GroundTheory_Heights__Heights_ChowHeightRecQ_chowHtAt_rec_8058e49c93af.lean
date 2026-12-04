-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_rec_8058e49c93af
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:21:50.926566+00:00
-- url     : https://prove2.me/submissions/e8511cf9-a61a-4a24-a94a-7bc70e6bd5e6

import Mathlib
import Definitions.hex_0c.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecQOfRecursion
import Definitions.hex_90.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecursion
import Definitions.hex_f1.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ContinuousHermNormGroup
import Definitions.hex_fa.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PBaseChangeAvoid
import Definitions.hex_3e.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_Imports
import Definitions.hex_44.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PChowHeightRecQ
import Theorems.hex_bc.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_IsMultiHomog_specFirst_e9679426b5b5
import Theorems.hex_3b.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_IsWeightedHomogeneous_map__27b43c6efe6a
import Theorems.hex_af.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_isMultiHomog_iff_0f52654b96e9
import Theorems.hex_34.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_map_specFirst_60810c1809b7
import Theorems.hex_10.hex_06.Thm_P2M_GroundTheory_Heights__Heights_isMultiHomog_iff_4e11cc8773b5
import Theorems.hex_7e.hex_73.Thm_P2M_GroundTheory_Heights__Heights_log_gaussNorm_support_finite_3084f6843453
import Theorems.hex_79.hex_67.Thm_P2M_GroundTheory_Heights__Heights_map_specFirst_7e0c3fb03085


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.ChowHeightRecQ
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsHorizontal divSupp multAt geoNum charOf arInt)
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.ChowHeightRecQ
theorem _root_.solution (hV : ChowFormSectionVertical.Statement) (hA : MahlerSection.Statement)
    (hB : ChowFormBaseChange.Statement) (hAv : BaseChangeAvoid.Statement) (h : HermNorm n) {e δ : ℕ}
    {I : Ideal (MvPolynomial (Fin n) ℚ)} {f : MvPolynomial (Fin (e + 1) × Fin n) ℚ} {u : Fin n → 𝓞 ℚ}
    (hI : IsProjPrime I) (hf : IsChowForm I (e + 1) f) (hδ : IsMultiHomog δ f)
    (hu : linForm (fun j => (u j : ℚ)) ∉ I) :
    chowHtAt h (e + 1) δ f =
      chowHtAt h e δ (specFirst f fun j => (u j : ℚ)) +
        (vertTerm I (e + 1) u -
          cycleIntegral h (fundCycle (I.map (MvPolynomial.map (Rat.castHom ℂ)))) e
            (fsLog h fun j => Rat.castHom ℂ (u j))) := by
  set u' : Fin n → ℚ := fun j => (u j : ℚ) with hu'
  set g := specFirst f u' with hg
  have hfin_f := log_gaussNorm_support_finite (K := ℚ) hf.1
  have hfin_g : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) =>
      Real.log (gaussNorm v g)).Finite := by
    by_cases hg0 : g = 0
    · have : (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) => Real.log (gaussNorm v g)) = 0 := by
        funext v
        rw [hg0]
        simp [gaussNorm]
        exact Or.inl rfl
      rw [this, Function.support_zero]
      exact Set.finite_empty
    · exact log_gaussNorm_support_finite hg0
  have hfinsum : ∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ), Real.log (gaussNorm v f) =
      (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ), Real.log (gaussNorm v g)) + vertTerm I (e + 1) u := by
    unfold vertTerm
    rw [← finsum_add_distrib hfin_g]
    · refine finsum_congr fun v => ?_
      rw [← hV ℚ n e I f u hI hf hu v]
      ring
    · refine Set.Finite.subset (hfin_f.union hfin_g) fun v hv => ?_
      rw [Function.mem_support, ← hV ℚ n e I f u hI hf hu v] at hv
      by_contra hcon
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hcon
      exact hv (by rw [hcon.1, hcon.2, sub_zero])
  have harch : mahler h (e + 1) (f.map (Rat.castHom ℂ)) =
      mahler h e (g.map (Rat.castHom ℂ)) - δ * (harmonic (n - 1) : ℝ) / 2 -
        cycleIntegral h (fundCycle (I.map (MvPolynomial.map (Rat.castHom ℂ)))) e
          (fsLog h fun j => Rat.castHom ℂ (u j)) := by
    obtain ⟨hprime, hcyc⟩ := hB ℚ n (e + 1) I f (Rat.castHom ℂ) hI hf
    have hδσ : IsMultiHomog δ (MvPolynomial.map (Rat.castHom ℂ) f) :=
      (isMultiHomog_iff _ _).mpr fun i =>
        IsWeightedHomogeneous.map' ((isMultiHomog_iff _ _).mp hδ i) (Rat.castHom ℂ)
    have h' := hA n e δ h _ _ (fun j => Rat.castHom ℂ (u j)) hprime hcyc hδσ
      (fun W hW => hAv ℚ n I u' (Rat.castHom ℂ) hI hu W hW)
    rw [hg, map_specFirst, h']
    ring
  unfold chowHtAt
  rw [hfinsum, harch]
  push_cast
  ring
end GroundTheory.Heights₂.Heights.ChowHeightRecQ
