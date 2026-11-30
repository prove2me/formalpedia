-- Prove2me | solution 1 for GlobalTheory.DerivZero.exists_lift_isMonHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:36:28.634741+00:00
-- url     : https://prove2.me/submissions/1cf15746-8ab3-4459-9d01-5ba4c14bf3b3

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_89.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqOfLieBasisComplex
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk



set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.DerivZero
namespace GlobalTheory.DerivZero
theorem _root_.solution {S S' : Scheme.{0}} {j : S' ⟶ S} {G H : Over S} {G' H' : Over S'} [GrpObj G] [GrpObj H]
    [GrpObj G'] [GrpObj H'] {φ : G'.left ⟶ G.left} {ψ : H'.left ⟶ H.left} (hG : IsGrpPullback G' G j φ)
    (hH : IsGrpPullback H' H j ψ) (f : G ⟶ H) [IsMonHom f] :
    ∃ f' : G' ⟶ H', IsMonHom f' ∧ f'.left ≫ ψ = φ ≫ f.left := by
  have w : (φ ≫ f.left) ≫ H.hom = G'.hom ≫ j := by
    rw [Category.assoc, Over.w f]
    exact hG.1.w
  obtain ⟨f', hf'⟩ : ∃ f' : G' ⟶ H', f'.left ≫ ψ = φ ≫ f.left :=
    ⟨Over.homMk (hH.1.lift (φ ≫ f.left) G'.hom w) (hH.1.lift_snd _ _ w), hH.1.lift_fst _ _ w⟩
  have hpt : ∀ {T : Over S'} (x : T ⟶ G'), ∃ x₀ : Over.mk (T.hom ≫ j) ⟶ G, x₀.left = x.left ≫ φ := by
    intro T x
    refine ⟨Over.homMk (x.left ≫ φ) ?_, rfl⟩
    dsimp
    rw [Category.assoc, hG.1.w, ← Category.assoc, Over.w x]
  have hmul : ∀ {T : Over S'} (x y : T ⟶ G'), (x * y) ≫ f' = (x ≫ f') * (y ≫ f') := by
    intro T x y
    obtain ⟨x₀, hx₀⟩ := hpt x
    obtain ⟨y₀, hy₀⟩ := hpt y
    apply Over.OverMorphism.ext
    apply hH.1.hom_ext
    · have e1 := hG.2 T x y x₀ y₀ hx₀ hy₀
      have e2 := hH.2 T (x ≫ f') (y ≫ f') (x₀ ≫ f) (y₀ ≫ f)
        (by simp only [Over.comp_left, hx₀, Category.assoc, hf'])
        (by simp only [Over.comp_left, hy₀, Category.assoc, hf'])
      have e3 : (x₀ * y₀) ≫ f = (x₀ ≫ f) * (y₀ ≫ f) := by
        simp [Hom.mul_def]
      rw [← e2, ← e3]
      simp only [Over.comp_left, Category.assoc, hf', e1]
    · simp only [Over.w]
  refine ⟨f', ⟨?_, ?_⟩, hf'⟩
  · have h1 := hmul (1 : 𝟙_ (Over S') ⟶ G') 1
    rw [_root_.mul_one] at h1
    have h2 : (1 : 𝟙_ (Over S') ⟶ G') ≫ f' = 1 := by simpa using h1.symm
    simpa [Hom.one_def] using h2
  · have h3 := hmul (fst G' G') (snd G' G')
    simpa [Hom.mul_def] using h3
end GlobalTheory.DerivZero
