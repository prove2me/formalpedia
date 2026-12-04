-- Prove2me | solution 1 for GlobalTheory.AmpleNear.exists_nhds_quasiFinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:01:09.330137+00:00
-- url     : https://prove2.me/submissions/c2ea2e5e-6bca-4d0a-9ed4-3e4ac78712ea

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_9a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FirstCohomologyVanishesOfIsoOfIsGen
import Definitions.hex_6c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SerreVanishingH1Twist
import Definitions.hex_de.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSectionLiftFibreNoFirstCohomologyStatement
import Definitions.hex_a2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionPull
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfIsProjBy
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfVeryAmpleBy
import Definitions.hex_1f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPw
import Definitions.hex_32.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPwOfAffineLoci
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_db.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RelAmpleNearFibreFlatProjective
import Theorems.hex_a7.hex_49.Thm_GlobalTheory_AmpleNear_isFinite_lift
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw TopologicalSpace
open GlobalTheory GlobalTheory.AmpleNear
variable {Y Y' W P S T : Scheme.{0}}
namespace GlobalTheory.AmpleNear
theorem _root_.solution (f : Y ⟶ S) [IsProper f] (j : W ⟶ Y) [IsOpenImmersion j]
    (q : P ⟶ S) [IsSeparated q] (φ : W ⟶ P) [LocallyOfFiniteType φ] (hφ : φ ≫ q = j ≫ f)
    (t : T ⟶ S) [IsAffineHom t] (ρ : Y' ⟶ W) (f' : Y' ⟶ T) (h : IsPullback (ρ ≫ j) f' f t)
    {ι : Type} (D : ι → P.Opens) (hD : ⨆ i, D i = ⊤) (hD' : ∀ i, IsAffineOpen (D i))
    (hψ : ∀ i, IsAffineOpen ((ρ ≫ φ) ⁻¹ᵁ D i)) (s : T) :
    ∃ U : S.Opens, t s ∈ U ∧ f ⁻¹ᵁ U ≤ j ''ᵁ φ.quasiFiniteLocus := by
  have : IsProper f' := MorphismProperty.of_isPullback (P := @IsProper) h ‹_›
  have hw : (ρ ≫ φ) ≫ q = f' ≫ t := by rw [Category.assoc, hφ, ← Category.assoc, h.w]
  have hfin := isFinite_lift (ρ ≫ φ) f' q t hw D hD hD' hψ
  have h₁ : IsPullback ρ f' (j ≫ f) t := by
    refine ⟨⟨by rw [← Category.assoc, h.w]⟩, ⟨PullbackCone.IsLimit.mk _
      (fun c => h.lift (c.fst ≫ j) c.snd (by rw [Category.assoc, c.condition])) (fun c => ?_)
      (fun c => h.lift_snd _ _ _) fun c m h1 h2 => ?_⟩⟩
    · rw [← cancel_mono j, Category.assoc, h.lift_fst]
    · refine h.hom_ext ?_ ?_
      · rw [h.lift_fst, ← Category.assoc, h1]
      · rw [h.lift_snd, h2]
  have h₂ : IsPullback ρ (pullback.lift (ρ ≫ φ) f' hw) φ (pullback.fst q t) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback q t)
    rwa [pullback.lift_snd, hφ]
  refine ⟨⟨_, (f.isClosedMap _ (j ''ᵁ φ.quasiFiniteLocus).isOpen.isClosed_compl).isOpen_compl⟩,
    ?_, fun y hy => by_contra fun H => hy ⟨y, H, rfl⟩⟩
  rintro ⟨y, hy, hys⟩
  obtain ⟨z, rfl, -⟩ := Scheme.exists_preimage_of_isPullback h y s hys
  refine hy ⟨ρ z, ?_, (Scheme.Hom.comp_apply _ _ _).symm⟩
  have hf : (φ ⁻¹' {φ (ρ z)}).Finite := by
    refine (((pullback.lift (ρ ≫ φ) f' hw).finite_preimage_singleton
      (pullback.lift (ρ ≫ φ) f' hw z)).image ρ).subset fun w hw' => ?_
    obtain ⟨z', h1, h2⟩ := Scheme.exists_preimage_of_isPullback h₂ w
      (pullback.lift (ρ ≫ φ) f' hw z) (by
        rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply]; exact hw')
    exact ⟨z', h2, h1⟩
  have : Finite (φ.fiber (φ (ρ z))) := (φ.fiberHomeo _).finite_iff.mpr hf
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)
end GlobalTheory.AmpleNear
