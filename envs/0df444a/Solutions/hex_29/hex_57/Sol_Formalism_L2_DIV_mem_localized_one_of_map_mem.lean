-- Prove2me | solution 1 for Formalism.L2.DIV.mem_localized_one_of_map_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:55:16.033163+00:00
-- url     : https://prove2.me/submissions/e2ae1717-9122-43df-95d1-f076a61830d8

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_f2.hex_73.Thm_Formalism_L2_DIV_bc_coe_bcO
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_98.hex_a2.Thm_Formalism_L2_DIV_lc_mem_locP
import Theorems.hex_a3.hex_db.Thm_Formalism_L2_DIV_lc_mem_one_iff
import Theorems.hex_3c.hex_29.Thm_Formalism_L2_DIV_mem_localized_one_iff
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (j : K →+* K')
namespace Formalism.L2.DIV
theorem _root_.solution (w' : HeightOneSpectrum (𝓞 K')) {x : K}
    (h : j x ∈ Formalism.HermitianLatticesTheory.localization₂ w'.asIdeal (1 : Submodule (𝓞 K') K')) :
    x ∈ Formalism.HermitianLatticesTheory.localization₂ (bcBelow j w').asIdeal (1 : Submodule (𝓞 K) K) := by
  set w := bcBelow j w' with hw
  rw [mem_localized_one_iff]
  by_cases hx : x = 0
  · exact ⟨0, by rw [hx, map_zero]⟩
  rcases ValuationRing.isInteger_or_isInteger (Formalism.L2.Col.Ow w) x with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨r, hr⟩
  · by_cases hu : IsUnit r
    · obtain ⟨u, rfl⟩ := hu
      refine ⟨((u⁻¹ : (Formalism.L2.Col.Ow w)ˣ) : Formalism.L2.Col.Ow w), ?_⟩
      have h1 : algebraMap (Formalism.L2.Col.Ow w) K ((u⁻¹ : (Formalism.L2.Col.Ow w)ˣ) : Formalism.L2.Col.Ow w) *
          algebraMap (Formalism.L2.Col.Ow w) K (u : Formalism.L2.Col.Ow w) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      rw [hr] at h1
      field_simp at h1
      exact h1
    · exfalso
      obtain ⟨a, t, rfl⟩ := IsLocalization.exists_mk'_eq w.asIdeal.primeCompl r
      have ha : a ∈ w.asIdeal := by
        have h2 : IsLocalization.mk' (Formalism.L2.Col.Ow w) a t ∈ IsLocalRing.maximalIdeal (Formalism.L2.Col.Ow w) :=
          (IsLocalRing.mem_maximalIdeal _).2 hu
        exact (IsLocalization.AtPrime.mk'_mem_maximal_iff (Formalism.L2.Col.Ow w) w.asIdeal a t).1 h2
      have h1 : algebraMap (Formalism.L2.Col.Ow w) K (IsLocalization.mk' (Formalism.L2.Col.Ow w) a t) * algebraMap (𝓞 K) K (t : 𝓞 K)
          = algebraMap (𝓞 K) K a := by
        rw [IsScalarTower.algebraMap_apply (𝓞 K) (Formalism.L2.Col.Ow w) K, ← map_mul, IsLocalization.mk'_spec,
          ← IsScalarTower.algebraMap_apply]
      rw [hr] at h1
      have ht0 : algebraMap (𝓞 K) K (t : 𝓞 K) ≠ 0 := by
        intro h0
        have : (t : 𝓞 K) = 0 := FaithfulSMul.algebraMap_injective (𝓞 K) K (by rw [h0, map_zero])
        exact t.2 (this ▸ w.asIdeal.zero_mem)
      have h2 : algebraMap (𝓞 K) K (t : 𝓞 K) = algebraMap (𝓞 K) K a * x := by
        rw [← h1]; field_simp
      obtain ⟨s', hs', hsx⟩ := (lc_mem_locP _ _ _).1 h
      obtain ⟨c, hc⟩ := (lc_mem_one_iff _).1 hsx
      have h3 : s' * bcO j (t : 𝓞 K) = bcO j a * c := by
        apply FaithfulSMul.algebraMap_injective (𝓞 K') K'
        rw [map_mul, map_mul, bc_coe_bcO, bc_coe_bcO, hc, h2, map_mul, Algebra.smul_def]
        ring
      have h4 : s' * bcO j (t : 𝓞 K) ∈ w'.asIdeal := by
        rw [h3]
        exact Ideal.mul_mem_right _ _ ha
      rcases w'.isPrime.mem_or_mem h4 with h5 | h5
      · exact hs' h5
      · exact t.2 h5
end Formalism.L2.DIV
