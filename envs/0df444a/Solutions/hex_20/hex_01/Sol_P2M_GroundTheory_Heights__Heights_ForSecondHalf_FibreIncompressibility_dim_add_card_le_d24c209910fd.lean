-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreIncompressibility_dim_add_card_le_d24c209910fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:05:31.953025+00:00
-- url     : https://prove2.me/submissions/04b36c61-0f09-4e2f-85f3-2de24b79cf9e

import Mathlib
import Definitions.hex_87.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FibreIncompTrdeg
import Definitions.hex_1f.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreIncomp
import Definitions.hex_ac.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiProjPrimeImageZ
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_51.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogIdealChain
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_88.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FibreIncomp
import Theorems.hex_7e.hex_95.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreIncompressibility_algebraMap_injective_of_horizontal_87dc56f4d22c
import Theorems.hex_09.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreIncompressibility_comap_C_imageZ_7619ff6e0cce
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_70.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_proof_c7e248874611
import Theorems.hex_62.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreIncompressibility_trdeg_add_card_le_8e491c0ffaac
import Theorems.hex_61.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_proof_5fd7126bc8a9
import Theorems.hex_78.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Inter_PointVertical_imageVar_red_4af7b137111e
import Theorems.hex_a6.hex_01.Thm_P2M_GroundTheory_Heights__Heights_Inter_PointVertical_isMultiProjPrime_red_334bae5bc886
import Theorems.hex_da.hex_16.Thm_P2M_GroundTheory_Heights__Heights_Inter_PointVertical_ringKrullDim_red_100298646605
import Theorems.hex_9e.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_Inter_ProjectivePointVertical_proof_a79ac426f0e0
import Theorems.hex_f3.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardProjectivePoint_proof_8635eeb8fcd1
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_01.hex_17.Thm_ReciprocityTheory_CA_exists_dim_trdeg_field
import Theorems.hex_81.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_natCast_mem_of_charOf
import Theorems.hex_63.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_Geo_charOf_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GroundTheory.Heights₂.Heights.Inter.PointVertical
open GroundTheory.Heights₂.Heights.ForSecondHalf.FibreIncompressibility
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
namespace GroundTheory.Heights₂.Heights.ForSecondHalf.FibreIncompressibility
theorem _root_.solution {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')} (hv : IsBlockMap κ v)
    {W' : Ideal (MRing ι')} (hW' : IsMultiProjPrime W') :
    ringKrullDim (MRing ι ⧸ imageZ v W') + (Fintype.card (FibreBlock κ) : WithBot ℕ∞) ≤
      ringKrullDim (MRing ι' ⧸ W') := by
  classical
  have := hW'.1
  have : (imageZ v W').IsPrime := Ideal.comap_isPrime _ _
  by_cases hh : IsHorizontal W'
  · have hh' : IsHorizontal (imageZ v W') := by
      unfold IsHorizontal
      rw [comap_C_imageZ]
      exact hh
    have hD := IntDomainDim.proof (MRing ι' ⧸ W') (algebraMap_injective_of_horizontal W' hh)
    have hC := IntDomainDim.proof (MRing ι ⧸ imageZ v W') (algebraMap_injective_of_horizontal _ hh')
    have ht := trdeg_add_card_le (S := ℤ) hv W' hW'.2.1 hW'.2.2 (algebraMap_injective_of_horizontal _ hh')
    have ht' : Cardinal.toENat (Algebra.trdeg ℤ (MRing ι ⧸ imageZ v W')) + Fintype.card (FibreBlock κ) ≤
        Cardinal.toENat (Algebra.trdeg ℤ (MRing ι' ⧸ W')) := by
      have := OrderHomClass.mono Cardinal.toENat ht
      rw [map_add, Cardinal.toENat_nat] at this
      exact this
    rw [hD, hC]
    have h2 : Cardinal.toENat (Algebra.trdeg ℤ (MRing ι ⧸ imageZ v W')) + 1 + Fintype.card (FibreBlock κ) ≤
        Cardinal.toENat (Algebra.trdeg ℤ (MRing ι' ⧸ W')) + 1 := by
      rw [add_right_comm]
      gcongr
    exact_mod_cast h2
  · have hpr := charOf_prime hW'.1 hh
    set p := charOf W' with hpdef
    have : Fact p.Prime := ⟨hpr⟩
    have hp' : ((p : ℕ) : MRing ι') ∈ W' := ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.natCast_mem_of_charOf W'
    have hp : ((p : ℕ) : MRing ι) ∈ imageZ v W' := by
      show rename v ((p : ℕ) : MRing ι) ∈ W'
      simpa using hp'
    have hV := isMultiProjPrime_red p hW' hp'
    have := hV.1
    set V := W'.map (red p) with hVdef
    have : (V.comap (rename v : MRingOver (ZMod p) ι →ₐ[ZMod p] MRingOver (ZMod p) ι').toRingHom).IsPrime :=
      Ideal.comap_isPrime _ _
    have hinj : Function.Injective (algebraMap (ZMod p)
        (MRingOver (ZMod p) ι ⧸ V.comap (rename v : MRingOver (ZMod p) ι →ₐ[ZMod p] MRingOver (ZMod p) ι').toRingHom)) :=
      (algebraMap (ZMod p) _).injective
    have ht := trdeg_add_card_le (S := ZMod p) hv V hV.2.1 hV.2.2 hinj
    have : Algebra.FiniteType (ZMod p) (MRingOver (ZMod p) ι' ⧸ V) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ (ZMod p) V) (Ideal.Quotient.mkₐ_surjective (ZMod p) V)
    have : Algebra.FiniteType (ZMod p)
        (MRingOver (ZMod p) ι ⧸ V.comap (rename v : MRingOver (ZMod p) ι →ₐ[ZMod p] MRingOver (ZMod p) ι').toRingHom) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ (ZMod p) _) (Ideal.Quotient.mkₐ_surjective (ZMod p) _)
    obtain ⟨sD, hsD1, hsD2⟩ := ReciprocityTheory.CA.exists_dim_trdeg_field (K := ZMod p) (A := MRingOver (ZMod p) ι' ⧸ V)
    obtain ⟨sC, hsC1, hsC2⟩ := ReciprocityTheory.CA.exists_dim_trdeg_field (K := ZMod p)
      (A := MRingOver (ZMod p) ι ⧸ V.comap (rename v : MRingOver (ZMod p) ι →ₐ[ZMod p] MRingOver (ZMod p) ι').toRingHom)
    rw [hsD2, hsC2] at ht
    have hle : sC + Fintype.card (FibreBlock κ) ≤ sD := by exact_mod_cast ht
    have hDdim : ringKrullDim (MRing ι' ⧸ W') = sD := by rw [← ringKrullDim_red p hp', hsD1]
    have hCdim : ringKrullDim (MRing ι ⧸ imageZ v W') = sC := by
      rw [← ringKrullDim_red p hp, ← imageVar_red p v hp']
      exact hsC1
    rw [hDdim, hCdim]
    exact_mod_cast hle
end GroundTheory.Heights₂.Heights.ForSecondHalf.FibreIncompressibility
