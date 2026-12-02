-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_isClosedPt_of_mem_divSupp_f299682010cb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T16:39:27.302159+00:00
-- url     : https://prove2.me/submissions/35f6631b-c80e-4801-b8a3-71ba6ffd3b55

import Mathlib
import Definitions.hex_44.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSemiampleNef
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_0c.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabDivCycle
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_d5.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSemiampleNef
import Theorems.hex_93.hex_98.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_map_weightedHomogeneousComponent_c63fefd0e788
import Theorems.hex_c2.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_Bridge_GeoNum_comap_map_eq_b61ea525f670
import Theorems.hex_8b.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Bridge_GeoNum_comap_sup_span_45ba483d0587
import Theorems.hex_f1.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Bridge_GeoNum_isRelevant_comap_iff_ac54f202c1a1
import Theorems.hex_d5.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_Bridge_GeoNum_ker_red_0b1d28022722
import Theorems.hex_f1.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiHomogIdeal_iff_08bad36ad538
import Theorems.hex_1c.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiHomog_iff_c75df70a60fa
import Theorems.hex_80.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FSInv_AmbChart_full_64bc600c0fcb
import Theorems.hex_d8.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_FSInv_AmbEq_full_60ea41a2fb5f
import Theorems.hex_96.hex_de.Thm_P2M_GroundTheory_Heights__Heights_FSInv_AmbUnitary_full_b58578559381
import Theorems.hex_67.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_FSInv_ChartIndep_full_b1b0daa3d3ac
import Theorems.hex_17.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Definite_full_9c04e9e23504
import Theorems.hex_5b.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FSInv_FormIntegral_full_af60cf78564d
import Theorems.hex_05.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_FSInv_InnerSelf_full_d49fc5331a4e
import Theorems.hex_6c.hex_65.Thm_P2M_GroundTheory_Heights__Heights_FSInv_LinChange_full_40a68d4346d6
import Theorems.hex_10.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Orth_full_81da007b9cba
import Theorems.hex_50.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_FSInv_PairMk_full_b883b41ba00b
import Theorems.hex_29.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Parseval_full_a0ab0aceb3d1
import Theorems.hex_22.hex_73.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Radial_full_20d62130b9a3
import Theorems.hex_ad.hex_18.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Sesq_full_761043e8c98b
import Theorems.hex_2d.hex_67.Thm_P2M_GroundTheory_Heights__Heights_FSInv_UnitaryInv_full_3c9413446baf
import Theorems.hex_19.hex_32.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_full_8d5f762e8d7e
import Theorems.hex_d3.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_full_ac03394930d4
import Theorems.hex_c6.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_relDim_eq_natCast_iff_cb89d927b72d
import Theorems.hex_a9.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_full_b68354a103bc
import Theorems.hex_58.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_full_6e6f900afb9f
import Theorems.hex_ae.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_full_3e83791d07cb
import Theorems.hex_88.hex_59.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_full_1ae94674fa8c
import Theorems.hex_5c.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_full_b71e103d3043
import Theorems.hex_56.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_full_2dd95aaf6200
import Theorems.hex_3c.hex_72.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_full_86bdbec1ad71
import Theorems.hex_8c.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_full_0f663b3745c8
import Theorems.hex_36.hex_75.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbEventuallyPoly_full_5a5c38a32bde
import Theorems.hex_3a.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_full_0f2f0f58e172
import Theorems.hex_6f.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_full_5ed47ff014e6
import Theorems.hex_d0.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_full_4432b4029401
import Theorems.hex_17.hex_08.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_full_6df51af375e0
import Theorems.hex_b1.hex_40.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_full_445a4fc5d4ad
import Theorems.hex_17.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_full_f0ce13bb1efa
import Theorems.hex_4e.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_full_8f84846f6911
import Theorems.hex_e5.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_full_6a25c94c4fbb
import Theorems.hex_c3.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_full_d8fe33f0d33f
import Theorems.hex_1e.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_full_9a265befc0bd
import Theorems.hex_be.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_full_8a29ddac6ae8
import Theorems.hex_f2.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_full_ddb66bf62e3b
import Theorems.hex_a0.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_full_43857f204b40
import Theorems.hex_bd.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaContracted_full_172c369c81be
import Theorems.hex_15.hex_89.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_full_0a5670f550c6
import Theorems.hex_83.hex_15.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_full_6877e7527e38
import Theorems.hex_12.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_full_0c9654587864
import Theorems.hex_0b.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_full_d903e62f16ff
import Theorems.hex_6e.hex_47.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_full_96f7f7138ed3
import Theorems.hex_65.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_full_2a21a1de630e
import Theorems.hex_a9.hex_66.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HilbertSamuel_P1_isMultiHomog_iff_c6b630c457f2
import Theorems.hex_a6.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_Inter_C_charOf_mem_ae3c5b4eba75
import Theorems.hex_21.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_Inter_GeoNumCut_full_a95c6114503d
import Theorems.hex_aa.hex_85.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_length_localizedQuot_ne_top_a831a4f25617


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SemiampleNefAlt
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
open GroundTheory.Heights₂.Heights.Bridge GroundTheory.Heights₂.Heights.Bridge.GeoNum GroundTheory.Heights₂.Heights.NumbersDVR
  GroundTheory.Heights₂.Heights.FieldNumbers
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SemiampleNefAlt
theorem _root_.solution {W : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRing ι)}
    (hW : ReciprocityTheory.ChartRestriction.G.Geo.IsMultiProjPrime W) (hp : (ReciprocityTheory.ChartRestriction.G.Geo.charOf W).Prime)
    (hdim : ringKrullDim (ReciprocityTheory.ChartRestriction.G.Geo.MRing ι ⧸ W) = ((1 + Fintype.card K : ℕ) : WithBot ℕ∞))
    {t : ReciprocityTheory.ChartRestriction.G.Geo.MRing ι} {b : K → ℕ} (ht : ReciprocityTheory.ChartRestriction.G.Geo.IsMultiHomog t b)
    (htW : t ∉ W) {U : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRing ι)} (hU : U ∈ ReciprocityTheory.ChartRestriction.G.Geo.divSupp W t) :
    GroundTheory.Heights₂.Heights.Inter.IsClosedPt U := by
  classical
  set p := ReciprocityTheory.ChartRestriction.G.Geo.charOf W with hp_def
  have : Fact p.Prime := ⟨hp⟩
  have hpV : (C (p : ℤ) : ReciprocityTheory.ChartRestriction.G.Geo.MRing ι) ∈ W := Inter.C_charOf_mem W
  have hker : RingHom.ker (red (ι := ι) p) ≤ W := by
    rw [ker_red, Ideal.span_le, Set.singleton_subset_iff]
    exact hpV
  have hcm : (W.map (red p)).comap (red p) = W := comap_map_eq p hker
  have : W.IsPrime := hW.1
  have hQ : IsMultiProjPrime (W.map (red p)) := by
    refine ⟨Ideal.map_isPrime_of_surjective (red_surjective p) hker, ?_, ?_⟩
    · rw [isMultiHomogIdeal_iff]
      obtain ⟨S, hS, hVS⟩ := hW.2.1
      refine ⟨red p '' S, ?_, by rw [hVS, Ideal.map_span]⟩
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨c, hc⟩ := hS f hf
      exact ⟨c, fun m hm k => hc m (MvPolynomial.support_map_subset _ _ hm) k⟩
    · rw [← isRelevant_comap_iff p, hcm]
      exact hW.2.2
  have hd : relDim (W.map (red p)) = ((0 + 1 : ℕ) : WithBot (WithTop ℤ)) := by
    rw [CutRegular.relDim_eq_natCast_iff]
    have := ringKrullDim_eq_of_ringEquiv (quotEquiv p (W.map (red p)))
    rw [hcm, hdim] at this
    rw [← this]
  have htr : IsMultiHomog (red p t) b := by
    rw [isMultiHomog_iff]
    exact fun m hm k => ht m (MvPolynomial.support_map_subset _ _ hm) k
  have htrV : red p t ∉ W.map (red p) := by
    intro h
    apply htW
    rw [← hcm]
    exact h
  obtain ⟨hUmin, hUrel⟩ := hU
  have hJ : W ⊔ Ideal.span {t} = (W.map (red p) ⊔ Ideal.span {red p t}).comap (red p) := by
    rw [← Set.image_singleton, ← comap_sup_span p (W.map (red p)) {t}, hcm]
  rw [hJ, Ideal.comap_minimalPrimes_eq_of_surjective (red_surjective p)] at hUmin
  obtain ⟨U', hU'min, rfl⟩ := hUmin
  have : U'.IsPrime := hU'min.1.1
  have hU'rel : IsRelevant U' := (isRelevant_comap_iff p U').mp hUrel
  have h0 : divCycle (W.map (red p)) (red p t) U' ≠ 0 := by
    unfold divCycle
    rw [dif_pos ⟨hU'min, hU'rel⟩]
    have hne_top := length_localizedQuot_ne_top _ U' hU'min
    have hne_zero : NumbersDVR.multAt (W.map (red p) ⊔ Ideal.span {red p t}) U' ≠ 0 := by
      unfold NumbersDVR.multAt
      rw [Ne, Module.length_eq_zero_iff, LocalizedModule.subsingleton_iff]
      intro hall
      obtain ⟨r, hr, hr0⟩ := hall (Ideal.Quotient.mk _ 1)
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, mul_one,
        Ideal.Quotient.eq_zero_iff_mem] at hr0
      exact hr (hU'min.1.2 hr0)
    intro hz
    rw [Nat.cast_eq_zero, ENat.toNat_eq_zero] at hz
    exact hz.elim hne_zero hne_top
  obtain ⟨hmp, hrd⟩ :=
    DivCycleSupport.full (ZMod p) K ι (W.map (red p)) hQ 0 hd b (red p t) htr htrV U' h0
  refine ⟨⟨Ideal.comap_isPrime _ _, ?_, (isRelevant_comap_iff p U').mpr hmp.relevant⟩, ?_⟩
  · rw [← isMultiHomogIdeal_iff]
    intro f hf c
    rw [Ideal.mem_comap] at hf ⊢
    rw [map_weightedHomogeneousComponent]
    exact hmp.multiHomog _ hf c
  · rw [ringKrullDim_eq_of_ringEquiv (quotEquiv p U'), (CutRegular.relDim_eq_natCast_iff U' 0).mp hrd,
      zero_add]
end GroundTheory.Heights₂.Heights.HilbertSamuel.SemiampleNefAlt
