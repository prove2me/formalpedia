-- Prove2me | solution 1 for GlobalTheory.Reg.NormalCharts.exists_ramification
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T07:05:47.726302+00:00
-- url     : https://prove2.me/submissions/fc558eb3-5de3-45c8-9b1a-0f469d8a531a

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_c6.hex_07.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_SCharts
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_01.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NaturalRuleValueBaseChangeOfIsReduced
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_9e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsMulEqOfSubfieldClosureEqTop
import Definitions.hex_29.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsExtendOfPowDenom
import Definitions.hex_36.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_InjectiveAlgebraMapOfDvrOfIsIntegral
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsUnramifiedExtension
import Definitions.hex_e8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsValuationSubringLeDominatingOfFractionFiel
import Definitions.hex_62.hex_49.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsNormalChartsOfCoveringCharts
import Theorems.hex_3f.hex_57.Thm_GlobalTheory_BaseChangeComponents_incl_tmul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_4a.hex_61.Thm_GlobalTheory_PlaceCompletion_valV_algebraMap_of_irreducible
import Theorems.hex_58.hex_86.Thm_GlobalTheory_PlaceCompletion_valV_algebraMap_of_isUnit
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BaseChangeComponents.incl_tmul



set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.PlaceCompletion
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.NormalCharts
variable {V K' : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K']
  [Algebra V K'] [IsFractionRing V K']
namespace GlobalTheory.Reg.NormalCharts
theorem _root_.solution {O F : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field F] [Algebra O F] [IsFractionRing O F] (g : O →+* V) (hg : Function.Injective g)
    (hl : IsLocalHom g) :
    ∃ (χ : F →+* K') (r : ℕ), 0 < r ∧ (∀ a, χ (algebraMap O F a) = algebraMap V K' (g a)) ∧
      ∀ x, vV V (χ x) = (r : ℤ) * vV O x := by
  have hinj : Function.Injective ((algebraMap V K').comp g) :=
    (IsFractionRing.injective V K').comp hg
  let χ : F →+* K' := IsFractionRing.lift (K := F) hinj
  have hχ : ∀ a, χ (algebraMap O F a) = algebraMap V K' (g a) := fun a =>
    IsFractionRing.lift_algebraMap hinj a
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨ρ, hρ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have h0 : g π ≠ 0 := fun h => hπ.ne_zero (hg (h.trans (map_zero g).symm))
  obtain ⟨r, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hρ
  have hr : 0 < r := by
    refine Nat.pos_of_ne_zero fun h => hπ.not_isUnit (hl.map_nonunit π ?_)
    rw [hu, h, pow_zero, mul_one]; exact u.isUnit
  have key : ∀ a : O, valV V (χ (algebraMap O F a)) = valV O (algebraMap O F a) ^ r := by
    intro a
    by_cases ha : a = 0
    · simp [ha, hr.ne']
    obtain ⟨n, w, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
    rw [hχ]
    simp only [map_mul, map_pow, hu]
    rw [valV_algebraMap_of_isUnit (w.isUnit.map g), valV_algebraMap_of_isUnit u.isUnit,
      valV_algebraMap_of_isUnit w.isUnit, valV_algebraMap_of_irreducible hρ,
      valV_algebraMap_of_irreducible hπ, one_mul, one_mul, one_mul, ← pow_mul, ← pow_mul, mul_comm]
  refine ⟨χ, r, hr, hχ, fun x => ?_⟩
  have : valV V (χ x) = valV O x ^ r := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := O) x
    rw [map_div₀, map_div₀, map_div₀, key, key, div_pow]
  rw [vV, vV, this, WithZero.log_pow]
  simp
end GlobalTheory.Reg.NormalCharts
