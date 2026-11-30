-- Prove2me | solution 1 for GlobalTheory.LocalDensityCompare.localDensity_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:16:41.279127+00:00
-- url     : https://prove2.me/submissions/585b5167-9122-4b44-827b-1ed2c16c0195

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_8d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FibOfZero
import Definitions.hex_a7.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualUnramifiedPlaces
import Definitions.hex_82.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_DualExponentDensity
import Definitions.hex_6e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticUnramifiedIffInertOrSplitStatement
import Definitions.hex_01.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldAdicCompletionTensorOfInertStatement
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotIsFieldAdicCompletionTensorOfSplitStatement
import Definitions.hex_ad.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdditiveCharConductorExistsStatement
import Definitions.hex_a8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralClosureCompletedCMAlgebraCompactOpenStatement
import Definitions.hex_95.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExtStatement
import Definitions.hex_9e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCompactOpenUnitsSubgroupContinuousSqrtStatement
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddHaarMapSmulOfNormEqOneStatement
import Definitions.hex_70.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasureEqZeroOfFiniteInterLinesStatement
import Definitions.hex_74.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AveragedFibreMeasureComplFibreEqZeroStatement
import Definitions.hex_23.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HaarDisintegrationAveragedFibreMeasuresStatement
import Definitions.hex_82.hex_10.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegrableContinuousOnAveragedFibreIntegralStatement
import Definitions.hex_f5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyUnivOfNullConeStatement
import Definitions.hex_9a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContDensityOnEqFibreMassStatement
import Definitions.hex_3a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSelfDualLatticeIff
import Theorems.hex_b8.hex_0f.Thm_GlobalTheory_LocalDensityCompare_modTop
import Theorems.hex_5c.hex_40.Thm_GlobalTheory_LocalDensityCompare_topRing
import Theorems.hex_e2.hex_73.Thm_GlobalTheory_LocalDensityCompare_lcs
import Theorems.hex_fe.hex_a6.Thm_GlobalTheory_LocalDensityCompare_continuous_q
import Theorems.hex_85.hex_0c.Thm_GlobalTheory_LocalDensityCompare_lattice_compact_open
import Theorems.hex_ef.hex_b7.Thm_GlobalTheory_LocalDensityCompare_null_and_exists
import Theorems.hex_0d.hex_4e.Thm_GlobalTheory_LocalDensityCompare_isEtaAt_iff
import Theorems.hex_5a.hex_17.Thm_GlobalTheory_LocalDensityCompare_exists_eta
import Theorems.hex_cc.hex_f9.Thm_GlobalTheory_LocalDensityCompare_vol_eq
import Theorems.hex_e1.hex_dc.Thm_GlobalTheory_LocalDensityCompare_volInt_eq
import Theorems.hex_45.hex_86.Thm_GlobalTheory_LocalDensityCompare_dens_eq
import Theorems.hex_4a.hex_4a.Thm_GlobalTheory_LocalDensityCompare_fib_inter
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_96.hex_09.Thm_GlobalTheory_AdelicUnitaryTop_properSpace_adicCompletion
import Theorems.hex_e6.hex_5c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualUnramifiedPlaces_density_factor_pos
import Theorems.hex_5d.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualUnramifiedPlaces_one_lt_resCard
import Theorems.hex_dc.hex_96.Thm_GlobalTheory_T_additive_char_conductor_exists
import Theorems.hex_15.hex_6d.Thm_GlobalTheory_T_contDensity_eq_fibre_measure_of_compact_open
import Theorems.hex_8e.hex_50.Thm_P2M_GlobalTheory_T_isFibreFamily_univ_of_null_cone__729232f31701


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open GlobalTheory GlobalTheory.LocalDensityCompare
namespace GlobalTheory.LocalDensityCompare
theorem _root_.solution :
    GlobalTheory.IndefiniteRowSideFullHecke.SelfDualUnramifiedPlaces.LocalDensity ↔ GlobalTheory.IndefiniteRowSideFullHecke.PlaceSplittingTypes.SelfDualLatticeDensity := by
  constructor
  · intro h F E _ _ _ _ _ σ hσ M J hM hJ v η hη ψ hψ
    obtain ⟨hu, hη'⟩ := (isEtaAt_iff F E v hσ.2.2.1 η).1 hη
    refine ⟨GlobalTheory.T.additive_char_conductor_exists F v ψ hψ.1 hψ.2.1 hψ.2.2, fun c hc L hL μ hμ ν hν => ?_⟩
    obtain ⟨a1, a2, a3⟩ := h F E σ hσ M hM J hJ v hu ψ hψ c hc L hL μ hμ ν hν
    rw [vol_eq] at a1
    rw [volInt_eq] at a2
    refine ⟨a1, a2, fun β hβ => ?_⟩
    obtain ⟨hnull, fib0, hfib0⟩ := null_and_exists v σ J hσ hM hJ μ hμ.1 ν hν.1
    haveI := modTop (E := E) v
    haveI := topRing (E := E) v
    obtain ⟨h1, h2, h3⟩ := lcs (E := E) v
    haveI := GlobalTheory.AdelicUnitaryTop.properSpace_adicCompletion F v
    haveI : BorelSpace (Fv F v) := ⟨rfl⟩
    haveI : BorelSpace (Fv F v ⊗[F] E) := ⟨rfl⟩
    have hq := continuous_q v σ J
    have key : ∀ fib, IsFibreFamily μ (fun X => qR (Fv F v) σ J (X 0)) id Set.univ ν
        {c | c ≠ 0} fib → fib β (GlobalTheory.IndefiniteRowSideFullHecke.PlaceSplittingTypes.latTup v L) = ENNReal.ofReal
          (GlobalTheory.IndefiniteRowSideFullHecke.PlaceSplittingTypes.densityValue (GlobalTheory.IndefiniteRowSideFullHecke.PlaceSplittingTypes.dualIndex F v c)
            (GlobalTheory.IndefiniteRowSideFullHecke.PlaceSplittingTypes.resCard F v) η M) ∧
        ∀ t : Fv F v, Valued.v (t - β) < 1 →
          fib t (GlobalTheory.IndefiniteRowSideFullHecke.PlaceSplittingTypes.latTup v L) = fib β (GlobalTheory.IndefiniteRowSideFullHecke.PlaceSplittingTypes.latTup v L) := by
      intro fib hfib
      obtain ⟨b1, b2⟩ := a3 fib hfib β hβ
      rw [dens_eq v c M η hη', fib_inter _ _ _ (hfib.1 β)] at b1
      exact ⟨b1, b2⟩
    refine ⟨fun U B fib hU hB hfib => key fib
      (GlobalTheory.T.isFibreFamily_univ_of_null_cone' (Fv F v) _ μ ν _ hq hnull U B fib hU hB hfib), fun g hg t ht => ?_⟩
    obtain ⟨hLc, hLo⟩ := lattice_compact_open v σ hσ L hL.1 hL.2.1
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [zero_sub, Valuation.map_neg, hβ] at ht
      exact lt_irrefl _ ht
    haveI := hν.1
    have hpos : 0 ≤ GlobalTheory.IndefiniteRowSideFullHecke.PlaceSplittingTypes.densityValue (GlobalTheory.IndefiniteRowSideFullHecke.PlaceSplittingTypes.dualIndex F v c)
        (GlobalTheory.IndefiniteRowSideFullHecke.PlaceSplittingTypes.resCard F v) η M := by
      rw [← dens_eq v c M η hη']
      have := GlobalTheory.IndefiniteRowSideFullHecke.SelfDualUnramifiedPlaces.one_lt_resCard F v
      exact mul_nonneg (by positivity) (GlobalTheory.IndefiniteRowSideFullHecke.SelfDualUnramifiedPlaces.density_factor_pos F E v M hM).le
    rw [GlobalTheory.T.contDensity_eq_fibre_measure_of_compact_open (Fv F v) _ μ ν _ hq fib0 hfib0 _ hLc hLo g hg t ht0, (key fib0 hfib0).2 t ht,
      (key fib0 hfib0).1, ENNReal.toReal_ofReal hpos]
  · intro h F E _ _ _ _ _ σ hσ M hM J hJ v hu ψ hψ c hc L hL μ hμ ν hν
    obtain ⟨η, hη⟩ := exists_eta F E v
    obtain ⟨a1, a2, a3⟩ := (h F E σ hσ M J hM hJ v η ((isEtaAt_iff F E v hσ.2.2.1 η).2 ⟨hu, hη⟩)
      ψ hψ).2 c hc L hL μ hμ ν hν
    rw [vol_eq, volInt_eq]
    refine ⟨a1, a2, fun fib hfib β hβ => ?_⟩
    obtain ⟨b1, b2⟩ := (a3 β hβ).1 Set.univ _ fib (Set.subset_univ _) subset_rfl hfib
    rw [dens_eq v c M η hη, fib_inter _ _ _ (hfib.1 β)]
    exact ⟨b1, b2⟩
end GlobalTheory.LocalDensityCompare
