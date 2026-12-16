-- Prove2me | solution 1 for GlobalTheory.KeyIntegralVal.exists_mem_different_vLa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:54:53.710453+00:00
-- url     : https://prove2.me/submissions/44f554e5-d535-4a4b-97e7-dfba71fedc0e

import Mathlib
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_06.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMassSum
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KchMul
import Definitions.hex_c3.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FibreFramesOnModels
import Definitions.hex_79.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SupremumOnGoodPlaces
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColengthDvdOfNeZero
import Definitions.hex_e6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyScalarIsUnitOnIntegralModelsStatement
import Definitions.hex_28.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniversalTripleFibreAtFramedPoint
import Definitions.hex_6a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_DegenerationDataAtModelPointOfUniformisation
import Definitions.hex_cf.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsValuationSubringComapEqNonunits
import Definitions.hex_9b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOne
import Definitions.hex_f5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevel
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_57.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeySectionValuationBoundsDifferent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ab.hex_53.Thm_GlobalTheory_ArcPull_IsBC_injective
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KeyIntegralVal
open NumberField IsDedekindDomain Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects
namespace GlobalTheory.KeyIntegralVal
theorem _root_.solution {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] (σ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)) : ∃ δ : 𝓞 E, δ ∈ differentIdeal ℤ (𝓞 E) ∧ δ ≠ 0 ∧
      vLa (R := 𝓞 F) w (σ (δ : E)) = (ord_vw w (conjDifferent σ) : ℤ) := by
  have hinj : Function.Injective (RingOfIntegers.mapRingHom σ) := fun a b h =>
    Subtype.ext (σ.injective (congrArg (fun x : 𝓞 F => (x : F)) h))
  have hJ : conjDifferent σ ≠ 0 := fun h =>
    differentIdeal_ne_bot (A := ℤ) (B := 𝓞 E) ((Ideal.map_eq_bot_iff_of_injective hinj).1 h)
  have hfin : FiniteMultiplicity w.asIdeal (conjDifferent σ) := FiniteMultiplicity.of_prime_left w.prime hJ
  have h1 : conjDifferent σ ≤ w.asIdeal ^ ord_vw w (conjDifferent σ) := Ideal.le_of_dvd (pow_multiplicity_dvd _ _)
  have h2 : ¬ conjDifferent σ ≤ w.asIdeal ^ (ord_vw w (conjDifferent σ) + 1) := fun h =>
    hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) (Ideal.dvd_iff_le.2 h)
  generalize ord_vw w (conjDifferent σ) = n at h1 h2 ⊢
  rw [conjDifferent, Ideal.map_le_iff_le_comap] at h1 h2
  obtain ⟨δ, hδ, hn⟩ := Set.not_subset.1 h2
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    exact hn (Ideal.zero_mem _)
  refine ⟨δ, hδ, hδ0, ?_⟩
  have e : σ (δ : E) = algebraMap (𝓞 F) F (RingOfIntegers.mapRingHom σ δ) := rfl
  have hne : w.intValuation (RingOfIntegers.mapRingHom σ δ) ≠ 0 :=
    w.intValuation_ne_zero _ ((map_ne_zero_iff _ hinj).2 hδ0)
  have a1 := (w.intValuation_le_pow_iff_mem _ n).2 (h1 hδ)
  have a2 := mt (w.intValuation_le_pow_iff_mem (RingOfIntegers.mapRingHom σ δ) (n + 1)).1 hn
  rw [← WithZero.log_le_iff_le_exp hne] at a1 a2
  rw [vLa, e, HeightOneSpectrum.valuation_of_algebraMap]
  push_cast at a2
  omega
end GlobalTheory.KeyIntegralVal
