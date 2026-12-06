-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.Hgt.compact_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:13:31.821515+00:00
-- url     : https://prove2.me/submissions/8d962fb8-5095-4139-8704-f99b7ab96d09

import Mathlib
import Definitions.hex_d7.hex_b6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtCount
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_00.hex_01.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaHeisenbergTranslatesSeparate
import Definitions.hex_9f.hex_b6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CompactBound
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_26.hex_ad.Thm_GlobalTheory_SmoothForms_denom_global
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Hgt
open scoped NNReal ENNReal TensorProduct Pointwise
open NumberField IsDedekindDomain MeasureTheory Topology GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThK.Dbl.Hgt
theorem _root_.solution {Ω : Set (AF F)} (hΩ : IsCompact Ω) : ∃ (c : ℕ) (R : ℝ≥0), 0 < c ∧
    ∀ a ∈ Ω, (∀ w, ‖evInf F w a‖₊ ≤ R) ∧ ∀ v, ‖(c : Fv F v) * evFin F v a‖ ≤ 1 := by
  choose R hR using fun w => (hΩ.image (f := fun a => ‖evInf F w a‖₊)
    (Continuous.nnnorm ((continuous_apply w).comp continuous_fst))).bddAbove
  let O : ℕ+ → Set (AF F) := fun c => {a | ∀ v, ‖((c : ℕ) : Fv F v) * evFin F v a‖ ≤ 1}
  have hO : ∀ c, IsOpen (O c) := fun c => by
    have := (RestrictedProduct.isOpen_forall_mem (R := fun v : Pl F => Fv F v) (A := fun v => v.adicCompletionIntegers F)
      fun v => Valued.isOpen_valuationSubring _).preimage
        (show Continuous fun a : AF F => ((c : ℕ) : Af F) * a.2 from continuous_const.mul continuous_snd)
    convert this using 1
    ext a
    refine forall_congr' fun v => ?_
    rw [← map_natCast (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F v)]
    exact Valued.toNormedField.norm_le_one_iff
  have mono : ∀ c d : ℕ+, O c ⊆ O (c * d) := fun c d a ha v => by
    rw [PNat.mul_coe, Nat.cast_mul, mul_right_comm, norm_mul]
    exact mul_le_one₀ (ha v) (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
  have cov : Ω ⊆ ⋃ c, O c := fun a _ => by
    obtain ⟨d, d0, -, hd⟩ := GlobalTheory.SmoothForms.denom_global (fun v => max 1 ‖evFin F v a‖₊) (fun _ => le_max_left _ _)
      ((Filter.eventually_cofinite.1 a.2.2).subset fun v hv h =>
        hv (max_eq_left (by exact_mod_cast Valued.toNormedField.norm_le_one_iff.2 h)))
    exact Set.mem_iUnion.2 ⟨⟨d, d0⟩, fun v => hd v _ (le_max_right _ _)⟩
  obtain ⟨c, hc⟩ := hΩ.elim_directed_cover O hO cov fun c d => ⟨c * d, mono c d, mul_comm d c ▸ mono d c⟩
  exact ⟨c, Finset.univ.sup R, c.2, fun a ha => ⟨fun w => (hR w ⟨a, ha, rfl⟩).trans (Finset.le_sup (Finset.mem_univ w)), hc ha⟩⟩
end GlobalTheory.ThK.Dbl.Hgt
