-- Prove2me | solution 2 for GlobalTheory.ZH.RealDimOne.exists_level_numberField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:37:58.094615+00:00
-- url     : https://prove2.me/submissions/80e7d993-efa1-4321-b3c0-aa5ca7abe8bf

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_25.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsPrimitiveRootPadicInt
import Definitions.hex_56.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HypSEisensteinCurve
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_cd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFractionRingOfForallDiv
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_39.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelHasConstantThetaPt
import Definitions.hex_54.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelStructureOfWeilPairing
import Definitions.hex_f0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTorsionGeneratorsRational
import Definitions.hex_bc.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemGenusOne
import Theorems.hex_a3.hex_e9.Thm_GlobalTheory_ZH_RealDimOne_isPrimitiveRoot_unitOn
import Theorems.hex_24.hex_7a.Thm_GlobalTheory_ZH_RealDimOne_unitOn_zpow
import Theorems.hex_eb.hex_de.Thm_GlobalTheory_ZH_RealDimOne_exists_level_of_points
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_85.hex_4c.Thm_GlobalTheory_CommutatorPairing_exists_weilIs
import Theorems.hex_ab.hex_8c.Thm_GlobalTheory_CommutatorPairing_weilIs_unique
import Theorems.hex_71.hex_49.Thm_GlobalTheory_ConstThetaLevel_exists_symplectic_points
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_01.hex_ac.Thm_GlobalTheory_ToricData_unitOn_zpow
import Theorems.hex_e9.hex_82.Thm_GlobalTheory_TorsionGenerators_exists_fibre
import Theorems.hex_66.hex_e1.Thm_GlobalTheory_TorsionGenerators_exists_finite_coordinates
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_TorsionGenerators_exists_weilIs
import Theorems.hex_90.hex_d1.Thm_GlobalTheory_TorsionGenerators_extPt_eq_one_iff
import Theorems.hex_eb.hex_b3.Thm_GlobalTheory_TorsionGenerators_unitOn_injective
import Theorems.hex_69.hex_fa.Thm_GlobalTheory_TorsionGenerators_unitsMap_injective
import Theorems.hex_41.hex_c8.Thm_GlobalTheory_TorsionGenerators_weilIs_extPt
import Theorems.hex_c6.hex_a9.Thm_GlobalTheory_TorsionSeparable_epi_specMap
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_79.hex_43.Thm_GlobalTheory_UnifPoint_exists_fibre
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_3f.hex_70.Thm_GlobalTheory_spMap_comp_spMap
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.RealDimOne
open GlobalTheory.TorsionGenerators GlobalTheory.ZH.DimZero NumberField
namespace GlobalTheory.ZH.RealDimOne
theorem _root_.solution (hL : Laws) {K₀ : Type} [Field K₀] [NumberField K₀] (P₀ : PolAV (Sp K₀)) {M : ℕ}
    (hM : M ≠ 0) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K₀ →+* K) (P : PolAV (Sp K))
      (φ : P.A.left ⟶ P₀.A.left) (ζ : Kˣ), IsPrimitiveRoot ζ M ∧ IsPolFibre j P₀ P φ ∧
      Nonempty (Out.Level P M (unitOn ζ)) := by
  have := P₀.isAb.comm
  have := P₀.isAb.smooth
  let Q := AlgebraicClosure K₀
  let t : K₀ →+* Q := algebraMap K₀ Q
  have : NeZero M := ⟨hM⟩
  obtain ⟨z₀, hz₀⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Q M
  have hz := hz₀.isUnit_unit hM
  generalize (hz₀.isUnit hM).unit = z at hz
  obtain ⟨P', φ', β, h, -, H⟩ := exists_fibre hL P₀ t
  obtain ⟨x, hx, hw⟩ := ConstThetaLevel.exists_symplectic_points hL Q P' h.1.symm M (Nat.cast_ne_zero.2 hM) _
    (isPrimitiveRoot_unitOn hz)
  choose s hs hb using fun i => exists_finite_coordinates P₀.A.hom t (β (x i)).left (Over.w _)
  let s' : Set Q := insert (z : Q) (⋃ i, s i)
  have : Finite s' := ((Set.finite_iUnion hs).insert _).to_subtype
  let K := IntermediateField.adjoin K₀ s'
  have : FiniteDimensional K₀ K := IntermediateField.finiteDimensional_adjoin fun y _ =>
    (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have : NumberField K := NumberField.of_module_finite K₀ K
  let io : K →+* Q := algebraMap K Q
  let j : K₀ →+* K := algebraMap K₀ K
  have hj : io.comp j = t := rfl
  choose b hb' using fun i => hb i K io io.injective (fun c => ⟨j c, rfl⟩) (fun y hy =>
    ⟨⟨y, IntermediateField.subset_adjoin K₀ s' (Set.mem_insert_of_mem _ (Set.mem_iUnion.2 ⟨i, hy⟩))⟩, rfl⟩)
  have hbw : ∀ i, b i ≫ P₀.A.hom = spMap j := fun i => by
    have := TorsionSeparable.epi_specMap io
    rw [← cancel_epi (spMap io), ← Category.assoc, hb', spMap_comp_spMap]
    exact Over.w (β (x i))
  let y : Fin (2 * P₀.g) → (Over.mk (spMap j) ⟶ P₀.A) := fun i => Over.homMk (b i) (hbw i)
  have hy : ∀ i, extPt hj ≫ y i = β (x i) := fun i => Over.OverMorphism.ext (hb' i)
  have hyM : ∀ i, y i ^ M = 1 := fun i => by
    rw [← extPt_eq_one_iff hj, comp_pow, hy, ← map_pow]
    exact (congrArg β (hx i)).trans (map_one β)
  let ζ : Kˣ := Units.mk0 ⟨z, IntermediateField.subset_adjoin K₀ s' (Set.mem_insert _ _)⟩
    fun e => z.ne_zero (congrArg Subtype.val e)
  have hζ : Units.map io.toMonoidHom ζ = z := Units.ext rfl
  have hp : IsPrimitiveRoot ζ M := IsPrimitiveRoot.of_map_of_injective (hζ ▸ hz) (unitsMap_injective io)
  obtain ⟨P, φ, h₁, h₂⟩ := exists_level_of_points hL P₀ j (Nat.cast_ne_zero.2 hM) hp y hyM fun i l => by
    obtain ⟨u, hu⟩ := exists_weilIs hL P₀ j (hyM i) (hyM l)
    have H₁ := weilIs_extPt hL P₀ hj hu
    rw [hy, hy] at H₁
    have e := CommutatorPairing.weilIs_unique hL.globalFns P₀.isAb P₀.isLB H₁ (H _ _ _ _ (hw i l))
    rw [← unitOn_zpow, ← hζ, ← map_zpow] at e
    rwa [← unitsMap_injective io (unitOn_injective e)]
  exact ⟨K, _, this, j, P, φ, ζ, hp, h₁, h₂⟩
end GlobalTheory.ZH.RealDimOne
