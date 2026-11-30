-- Prove2me | solution 1 for GlobalTheory.KS.EpsSym.trivial_of_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:54:59.694184+00:00
-- url     : https://prove2.me/submissions/f7e1cba2-f0c3-4079-acc2-f4b5f78b31c8

import Mathlib
import Definitions.hex_89.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSymm
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_27.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EntireAntilinearLatticePeriodsConst
import Definitions.hex_5f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HolomorphicPeriodicCocycleCoboundary
import Definitions.hex_59.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstThickeningComplexFunctionsStructureStatement
import Definitions.hex_95.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AlgebraicCoboundaryOfHolomorphicCoboundary
import Definitions.hex_69.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueSectionOfLocallyRegular
import Definitions.hex_85.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TrivialIffCoboundary
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_dd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CubeTrivialisationOnUniformisingSpace
import Definitions.hex_1d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemicharacterSqEqOneOfSymmetric
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_9e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymmetricBundleTrivialConstantFamilyDualNumber
import Theorems.hex_57.hex_81.Thm_GlobalTheory_KS_EpsSym_period_eq_zero
import Theorems.hex_ba.hex_96.Thm_GlobalTheory_KS_EpsSym_cocycle_val
import Theorems.hex_9d.hex_22.Thm_GlobalTheory_KS_EpsSym_odd_part_coboundary
import Theorems.hex_a8.hex_42.Thm_GlobalTheory_KS_EpsSym_gen_of_sym
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_CubeValues_ex_add_period
import Theorems.hex_54.hex_19.Thm_GlobalTheory_KS_EpsBundle_trivial_iff_coboundary
import Theorems.hex_0e.hex_55.Thm_GlobalTheory_KS_algebraic_coboundary_of_holomorphic_coboundary
import Theorems.hex_a0.hex_34.Thm_GlobalTheory_PolBaseChange_inv_comm
import Theorems.hex_95.hex_8b.Thm_GlobalTheory_SymmetricSemicharacter_ex_neg_left
import Theorems.hex_91.hex_3b.Thm_GlobalTheory_existsUnique_section_of_locally_regular
import Theorems.hex_5f.hex_08.Thm_GlobalTheory_holomorphic_periodic_cocycle_coboundary
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_05.hex_64.Thm_GlobalTheory_top_le_preimage_comp
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_06.hex_41.Thm_P2M_GlobalTheory_valAt__neg_6a42563cad15
import Theorems.hex_36.hex_3f.Thm_P2M_GlobalTheory_valAt__res_db2aea6d876c
import Theorems.hex_e9.hex_b4.Thm_P2M_GlobalTheory_valAt__sub_69c6e35626ad
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
noncomputable section
open GlobalTheory GlobalTheory.KS GlobalTheory.KS.EpsSym
open GlobalTheory.KS.EpsBundle
variable {Y Y' : Scheme.{0}} {π : Y' ⟶ Sp (DualNumber ℂ)} {ρ : Y' ⟶ Y}
variable {q : Y ⟶ Sp ℂ} {j : Y ⟶ Y'}
namespace GlobalTheory.KS.EpsSym
theorem _root_.solution : Out.Laws → ∀ (P₀ : Out.PolAV (Sp ℂ)) (u : HolUnif P₀.A P₀.L P₀.g) (Hm : Matrix (Fin P₀.g) (Fin P₀.g) ℂ) (χ : u.Λ → ℂ), GoodU u Hm χ → ∀ (A' : Over (Sp (DualNumber ℂ))) [GrpObj A'] (ρ : A'.left ⟶ P₀.A.left) (j : P₀.A.left ⟶ A'.left), IsConst A' P₀.A ρ j → ∀ (Q : LB A'.left) (k : ∀ i i', Γ(P₀.A.left, j ⁻¹ᵁ (Q.U i ⊓ Q.U i'))), Q.IsLB → (∀ i i' (h : Q.U i ⊓ Q.U i' ≤ ρ ⁻¹ᵁ (j ⁻¹ᵁ (Q.U i ⊓ Q.U i'))), (Q.g i i').val = 1 + constFn A'.hom _ DualNumber.eps * (ρ.appLE _ _ h).hom (k i i')) → Out.Sym A' Q → ∃ t : Q.Gen, t.IsGen := by
  intro laws P₀ u Hm χ hu A' _ ρ j hc Q k hQ hg hs
  obtain ⟨g₁, g₂, hj⟩ := hc
  have hq := g₂.1.w
  let U : Q.ι → Set (Fin P₀.g → ℂ) := fun i => {z | ⊤ ≤ (u.ex z).left ⁻¹ᵁ (j ⁻¹ᵁ Q.U i)}
  have hper : ∀ z (l : u.Λ), u.ex (z + l) = u.ex z := fun z l => CubeValues.ex_add_period u z l l.2
  have hcov : ⨆ i, j ⁻¹ᵁ Q.U i = ⊤ := by rw [← Scheme.Hom.preimage_iSup, hQ.cover]; rfl
  have ho : ∀ i, IsOpen (U i) := fun i => (u.hol _ 0).1
  have hl : ∀ i (l : u.Λ) z, z ∈ U i → z + l ∈ U i := fun i l z hz => by
    simp only [U, Set.mem_setOf_eq, hper]; exact hz
  have hcv : ∀ z, ∃ i, z ∈ U i := fun z => by
    have h : (u.ex z).left (default : PrimeSpectrum ℂ) ∈ ⨆ i, j ⁻¹ᵁ Q.U i := by rw [hcov]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 h
    exact ⟨i, (top_le_preimage_iff_mem _ _).2 hi⟩
  have hin : ∀ {i i' z}, z ∈ U i → z ∈ U i' → ⊤ ≤ (u.ex z).left ⁻¹ᵁ (j ⁻¹ᵁ (Q.U i ⊓ Q.U i')) :=
    fun h h' p hp => ⟨h hp, h' hp⟩
  obtain ⟨t, h, hh, hk⟩ := GlobalTheory.holomorphic_periodic_cocycle_coboundary P₀.g u.Λ u.discrete u.full Q.ι U
    (fun i i' z => valAt' (u.ex z).left _ (k i i')) ho hl hcv
    (fun i i' => (u.hol _ (k i i')).2.mono fun z hz => hin hz.1 hz.2)
    (fun i i' l z _ => by simp only [hper])
    (fun i i' i'' z hz => cocycle_val g₁.1 hj hq Q k hQ hg i i' i'' _
      fun p hp => ⟨⟨hz.1.1 hp, hz.1.2 hp⟩, hz.2 hp⟩)
  obtain ⟨W, a, hW, ha⟩ := odd_part_coboundary g₁.1 hj hq Q k hQ hg (Over.w (GrpObj.inv : A' ⟶ A'))
    (PolBaseChange.inv_comm g₁) (PolBaseChange.inv_comm g₂).symm (gen_of_sym A' Q hs)
  have hW' : ∀ {i i' z}, -z ∈ U i → z ∈ U i' → ⊤ ≤ (u.ex z).left ⁻¹ᵁ W i i' := fun {i i' z} h h' => by
    rw [hW, top_le_preimage_inf, ← top_le_preimage_comp, SymmetricSemicharacter.ex_neg_left]
    exact ⟨h, h'⟩
  have ht : t = 0 := period_eq_zero u.Λ u.discrete u.full U h t
    (fun i i' z => valAt' (u.ex z).left _ (a i i')) ho hl hcv hh
    (fun i i' => (u.hol _ (a i i')).2.mono fun z hz => hW' hz.1 hz.2)
    (fun i i' l z => by simp only [hper])
    (fun i i' m m' z h₁ h₂ h₃ h₄ => by
      have E := ha i i' m m' _ (hW' h₁ h₂) (hW' h₃ h₄)
      rw [SymmetricSemicharacter.ex_neg_left] at E
      rw [← hk i m (-z) ⟨h₁, h₃⟩, ← hk i' m' z ⟨h₂, h₄⟩]
      exact E)
  subst ht
  choose b hb using algebraic_coboundary_of_holomorphic_coboundary laws P₀ u Hm χ hu Q.ι
    (fun i => j ⁻¹ᵁ Q.U i) (fun i i' => k i i') h hcov
    (fun i => ⟨(hh i).1, fun l z hz => by rw [(hh i).2 l z hz, zero_dotProduct, add_zero]⟩)
    (fun i i' z hz => hk i i' z ⟨fun p hp => (hz hp).1, fun p hp => (hz hp).2⟩)
  refine (trivial_iff_coboundary _ _ _ _ ρ j g₁.1 hj hq Q k hQ hg).2 ⟨fun i => - b i, fun i i' => ?_⟩
  refine (GlobalTheory.existsUnique_section_of_locally_regular P₀ u Hm χ hu (j ⁻¹ᵁ (Q.U i ⊓ Q.U i'))
    (fun z => valAt' (u.ex z).left _ (k i i'))
    (fun z hz => ⟨_, k i i', le_rfl, hz, fun _ _ => rfl⟩)).unique (fun _ _ => rfl) fun z hz => ?_
  have z₁ : z ∈ U i := fun p hp => (hz hp).1
  have z₂ : z ∈ U i' := fun p hp => (hz hp).2
  rw [valAt'_sub, valAt'_res _ _ _ hz, valAt'_res _ _ _ hz, valAt'_neg, valAt'_neg, hb i z z₁, hb i' z z₂]
  exact ((hk i i' z ⟨z₁, z₂⟩).trans (by ring)).symm
end GlobalTheory.KS.EpsSym
