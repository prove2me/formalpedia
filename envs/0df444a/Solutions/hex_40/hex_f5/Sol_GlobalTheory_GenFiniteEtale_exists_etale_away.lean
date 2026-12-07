-- Prove2me | solution 1 for GlobalTheory.GenFiniteEtale.exists_etale_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:49:17.546537+00:00
-- url     : https://prove2.me/submissions/2f04417d-7ca8-4db2-88a9-670fd4497bb4

import Mathlib
import Definitions.hex_92.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcDensEqOfGram
import Definitions.hex_e8.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_IsQProjOverOfIsProjOver
import Definitions.hex_0d.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAffineNeighbourhoodExists
import Theorems.hex_a2.hex_d6.Thm_GlobalTheory_GenFiniteEtale_isAlgebraic_of_fractionRing
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_34.hex_af.Thm_GlobalTheory_AddLaw_Represents_of_equiv
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_6d.hex_d5.Thm_GlobalTheory_IsQuasiRegularSeq_of_isLocalization
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_97.hex_9d.Thm_GlobalTheory_PowGrp_powers
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.GenFiniteEtale
variable (A B K L : Type) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Field K] [Field L]
  [Algebra A B] [Algebra A K] [Algebra B L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [IsScalarTower A B L] [IsFractionRing A K] [IsFractionRing B L] [FiniteDimensional K L]
include K L
namespace GlobalTheory.GenFiniteEtale
theorem _root_.solution [CharZero K] [Algebra.FinitePresentation A B] :
    ∃ h : A, h ≠ 0 ∧ ∀ (B' : Type) [CommRing B'] [Algebra B B'] [Algebra A B'] [IsScalarTower A B B']
      [IsLocalization.Away (algebraMap A B h) B'], Algebra.Etale A B' := by
  classical

  have hKL : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  have hAK : Algebra.FormallyEtale A K := Algebra.FormallyEtale.of_isLocalization (Rₘ := K) (nonZeroDivisors A)
  have hAL : Algebra.FormallyEtale A L := Algebra.FormallyEtale.comp A K L

  have hfr : IsLocalization (nonZeroDivisors B) (Localization.AtPrime (⊥ : Ideal B)) := by
    rw [← Ideal.primeCompl_bot]
    infer_instance
  have hbot : Algebra.IsEtaleAt A (⊥ : Ideal B) :=
    Algebra.FormallyEtale.of_equiv
      ((IsLocalization.algEquiv (nonZeroDivisors B) L (Localization.AtPrime (⊥ : Ideal B))).restrictScalars A)

  obtain ⟨f, hf, hfet⟩ := Algebra.exists_etale_of_isEtaleAt (R := A) (⊥ : Ideal B)
  have hf0 : f ≠ 0 := fun h0 => hf (by rw [h0]; exact Ideal.zero_mem _)

  obtain ⟨p, hp0, hp⟩ := (isAlgebraic_of_fractionRing A B K L).isAlgebraic f
  have hne : (Ideal.span {f}).comap (algebraMap A B) ≠ ⊥ :=
    Ideal.comap_ne_bot_of_root_mem hf0 (Ideal.subset_span rfl) hp0 (by rwa [Polynomial.aeval_def] at hp)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_comap.mp ha)
  have hle : PrimeSpectrum.basicOpen (algebraMap A B a) ≤ PrimeSpectrum.basicOpen f := by
    rw [hc, PrimeSpectrum.basicOpen_mul]
    exact inf_le_left
  have hsub : (PrimeSpectrum.basicOpen (algebraMap A B a) : Set (PrimeSpectrum B)) ⊆
      Algebra.etaleLocus A B :=
    (SetLike.coe_subset_coe.mpr hle).trans (Algebra.basicOpen_subset_etaleLocus_iff_etale.mpr hfet)
  have het : Algebra.Etale A (Localization.Away (algebraMap A B a)) :=
    Algebra.basicOpen_subset_etaleLocus_iff_etale.mp hsub
  refine ⟨a, ha0, fun B' _ _ _ _ _ => ?_⟩
  exact Algebra.Etale.of_equiv
    ((IsLocalization.algEquiv (Submonoid.powers (algebraMap A B a))
      (Localization.Away (algebraMap A B a)) B').restrictScalars A)
end GlobalTheory.GenFiniteEtale
