-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.EffLat.deg_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:29:22.252236+00:00
-- url     : https://prove2.me/submissions/f0a340fa-c837-43e9-8856-697773012f29

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_48.hex_7b.Def_Development_WeilBound_CoreStatements_FlagImmersions_PointsIntegralSectionSnoc
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_c9.hex_24.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithIntersectionSectionRecursion
import Theorems.hex_aa.hex_85.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_length_localizedQuot_ne_top_a831a4f25617
import Theorems.hex_b5.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_length_localizedQuot_sup_span_mul_9bb1c97ab66a
import Theorems.hex_ff.hex_78.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_localizedQuot_subsingleton_of_not_le_5e934b8b52e3
import Theorems.hex_42.hex_18.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_mem_minimalPrimes_sup_span_mul_4461e376663a
import Theorems.hex_a5.hex_7a.Thm_PositivityTheory_HtPt_Gf_aeval_mon
import Theorems.hex_80.hex_f0.Thm_PositivityTheory_HtPt_Gf_hom_add
import Theorems.hex_4b.hex_1b.Thm_PositivityTheory_HtPt_Gf_hom_mon
import Theorems.hex_e5.hex_d0.Thm_PositivityTheory_HtPt_Gf_hom_mul
import Theorems.hex_c7.hex_3d.Thm_PositivityTheory_HtPt_Gf_hom_of_eq
import Theorems.hex_18.hex_8a.Thm_PositivityTheory_HtPt_Gf_hom_sub
import Theorems.hex_f8.hex_76.Thm_PositivityTheory_HtPt_Gf_mem_mCoordIdeal
import Theorems.hex_04.hex_a8.Thm_PositivityTheory_HtPt_Gf_mon_not_mem
import Theorems.hex_c8.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_tensor
import Theorems.hex_c7.hex_77.Thm_RootFieldNumerics_intersection_constant_metric_line
import Theorems.hex_73.hex_8c.Thm_RootFieldNumerics_smooth_constLine
import Theorems.hex_14.hex_c1.Thm_RootFieldNumerics_smooth_snoc
import Theorems.hex_b3.hex_ad.Thm_RootFieldNumerics_snoc_snoc_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.EffLat
open PositivityTheory.HtPt.Gf (hom_mul hom_add hom_mon hom_of_eq hom_sub aeval_mon mon_not_mem mem_mCoordIdeal mon)
open GroundTheory.Heights₂.Heights.NumbersDVR (length_localizedQuot_ne_top mem_minimalPrimes_sup_span_mul
  length_localizedQuot_sup_span_mul localizedQuot_subsingleton_of_not_le)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Top.EffLat
theorem _root_.solution (II : IntersectionSystem) (hII : IsFullIntersectionSystem II)
    (P : Ideal (MRing ι)) (e : ℕ) (L : Fin e → HermLine ι) (A B : HermLine ι)
    (hP : IsArithVar P (e + 2)) (hL : ∀ j, IsSmoothHerm (L j)) (hA : IsSmoothHerm A)
    (hB : IsSmoothHerm B) :
    ptsIntegral P (fun j z => Real.log (((Fin.snoc L (A.tensor B) : Fin (e + 1) → HermLine ι) j).h z))
        (fun _ => 1) =
      ptsIntegral P (fun j z => Real.log (((Fin.snoc L A : Fin (e + 1) → HermLine ι) j).h z))
        (fun _ => 1) +
      ptsIntegral P (fun j z => Real.log (((Fin.snoc L B : Fin (e + 1) → HermLine ι) j).h z))
        (fun _ => 1) := by
  set O : HermLine ι := HermLine.ofWeight (fun _ => (-1 : ℝ)) (fun _ _ _ => rfl) with hO
  have hOs : IsSmoothHerm O := RootFieldNumerics.smooth_constLine _
  have key : ∀ Y : HermLine ι, IsSmoothHerm Y →
      II K ι P (e + 2) (Fin.snoc (Fin.snoc L O : Fin (e + 1) → HermLine ι) Y) =
        ptsIntegral P (fun j z => Real.log (((Fin.snoc L Y : Fin (e + 1) → HermLine ι) j).h z))
          (fun _ => 1) := by
    intro Y hY
    have h1 := RootFieldNumerics.intersection_constant_metric_line II hII.1 K ι P (e + 1) (Fin.snoc L Y) (-1) hP
      (RootFieldNumerics.smooth_snoc hL hY)
    rw [neg_neg, one_mul, ← hO, RootFieldNumerics.snoc_snoc_swap,
      (hII.1 K ι).1 P (e + 2) _ _ hP (RootFieldNumerics.smooth_snoc (RootFieldNumerics.smooth_snoc hL hOs) hY)] at h1
    exact h1
  rw [← key _ (isSmoothHerm_tensor hA hB), ← key _ hA, ← key _ hB]
  exact (hII.1 K ι).2.1 P (e + 1) _ A B hP (RootFieldNumerics.smooth_snoc hL hOs) hA hB
end GlobalTheory.CompanionTheory.Ar.Top.EffLat
