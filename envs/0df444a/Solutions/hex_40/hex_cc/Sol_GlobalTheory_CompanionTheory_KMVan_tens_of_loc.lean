-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KMVan.tens_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:17:52.529285+00:00
-- url     : https://prove2.me/submissions/b8f8cd5e-3c32-4f7d-94a5-820fc503a893

import Mathlib
import Definitions.hex_74.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BaseCompat
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_c1.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToH0BijectiveOfInitial
import Definitions.hex_c3.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHBijOfRes
import Definitions.hex_61.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeCohomology
import Definitions.hex_51.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijective
import Definitions.hex_79.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatOfEtalePoly
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_03.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmoothCoordinateCover
import Definitions.hex_9f.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpen
import Definitions.hex_9b.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCohomologyOfFrame
import Definitions.hex_9d.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeUniversal
import Definitions.hex_db.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeExpansion
import Definitions.hex_30.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedEnvelopeFiltrationQuotient
import Definitions.hex_c8.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedEnvelopeTorsionFree
import Definitions.hex_e3.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StdSomeZero
import Definitions.hex_e8.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitOfBasicOpenTop
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.B CrystallineSemistableComparison.Pb DividedPowers CompanionTheory.KM.G4 GlobalTheory.CompanionTheory.KMGys ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.KMGys.Trace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KMVan
open TensorProduct
namespace GlobalTheory.CompanionTheory.KMVan
theorem _root_.solution {Λ : Type} [CommRing Λ] (Y : Λ) {M M' : Type*} [AddCommGroup M] [Module Λ M] [AddCommGroup M']
    [Module (Localization.Away Y) M'] (f : Localization.Away Y → M → M')
    (f0 : M →+ M') (hf0 : ∀ n x, f n x = n • f0 x) (hs : ∀ (a : Λ) x, f0 (a • x) = algebraMap Λ (Localization.Away Y) a • f0 x)
    (h0 : ∀ x, f0 x = 0 → ∃ n : ℕ, Y ^ n • x = 0)
    (h1 : ∀ y, ∃ (n : ℕ) (x : M), f0 x = algebraMap Λ (Localization.Away Y) (Y ^ n) • y) :
    Tens Λ (N := fun _ : Unit => Localization.Away Y) (M := fun _ => M) (M' := M') fun _ n x => f n x := by
  letI : Module Λ M' := Module.compHom M' (algebraMap Λ (Localization.Away Y))
  haveI : IsScalarTower Λ (Localization.Away Y) M' := ⟨fun a b x => by
    change (a • b) • x = algebraMap Λ (Localization.Away Y) a • b • x
    rw [Algebra.smul_def, mul_smul]⟩
  let g : M →ₗ[Λ] M' := { f0 with map_smul' := fun a x => hs a x }
  have hunit : ∀ x : Submonoid.powers Y, IsUnit (algebraMap Λ (Module.End Λ M') x) := by
    rintro ⟨_, n, rfl⟩
    have hu : IsUnit (algebraMap Λ (Localization.Away Y) (Y ^ n)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit Y).pow n
    obtain ⟨u, hu⟩ := hu
    refine (Module.End.isUnit_iff _).2 ⟨fun a b h => ?_, fun b => ⟨(↑u⁻¹ : Localization.Away Y) • b, ?_⟩⟩
    · have h' : algebraMap Λ (Localization.Away Y) (Y ^ n) • a = algebraMap Λ (Localization.Away Y) (Y ^ n) • b := h
      rw [← hu] at h'
      have h2 := congrArg (fun z => (↑u⁻¹ : Localization.Away Y) • z) h'
      simp only [smul_smul, Units.inv_mul, one_smul] at h2
      exact h2
    · change algebraMap Λ (Localization.Away Y) (Y ^ n) • (↑u⁻¹ : Localization.Away Y) • b = b
      rw [← hu, smul_smul, Units.mul_inv, one_smul]
  haveI : IsLocalizedModule (Submonoid.powers Y) g :=
    { map_units := hunit
      surj := fun y => by
        obtain ⟨n, x, hx⟩ := h1 y
        exact ⟨⟨x, ⟨Y ^ n, n, rfl⟩⟩, hx.symm⟩
      exists_of_eq := fun {x y} h => by
        have : f0 (x - y) = 0 := by rw [map_sub]; exact sub_eq_zero.2 h
        obtain ⟨n, hn⟩ := h0 _ this
        refine ⟨⟨Y ^ n, n, rfl⟩, ?_⟩
        change Y ^ n • x = Y ^ n • y
        rw [smul_sub] at hn
        exact sub_eq_zero.1 hn }
  have hb := IsLocalizedModule.isBaseChange (Submonoid.powers Y) (Localization.Away Y) g
  refine ⟨(LinearEquiv.funUnique Unit Λ (Localization.Away Y ⊗[Λ] M)).toAddEquiv.trans hb.equiv.toAddEquiv, fun i n x => ?_⟩
  have e : (LinearEquiv.funUnique Unit Λ (Localization.Away Y ⊗[Λ] M)) (Pi.single i (n ⊗ₜ x)) = n ⊗ₜ x := by
    simp [LinearEquiv.funUnique, Pi.single]
  change hb.equiv ((LinearEquiv.funUnique Unit Λ (Localization.Away Y ⊗[Λ] M)) (Pi.single i (n ⊗ₜ x))) = f n x
  rw [e, IsBaseChange.equiv_tmul, hf0]
  rfl
end GlobalTheory.CompanionTheory.KMVan
