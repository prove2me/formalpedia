-- Prove2me | solution 1 for GlobalTheory.GaloisQuotient.isQProjOver_of_isGaloisCover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:10:30.472137+00:00
-- url     : https://prove2.me/submissions/11b65add-dd50-40d1-8c4e-5f337b9e3079

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_b8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GaloisCoverDescentAndCartesianSquares
import Definitions.hex_20.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAffineCoverOfQuotient
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverTargetOfIsGaloisCover
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_GaloisQuotient_exists_isAmpleLB_of_isAffineQuotient
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_2a.hex_8a.Thm_GlobalTheory_FiniteSubsetsInAffineOpens_of_isQProjOver
import Theorems.hex_2f.hex_f4.Thm_GlobalTheory_IsAmpleLB_isQProjOver
import Theorems.hex_15.hex_04.Thm_GlobalTheory_IsAmpleLB_pull_of_isFinite
import Theorems.hex_00.hex_bb.Thm_GlobalTheory_OrbitsInAffineOpens_of_isQProjOver
import Theorems.hex_7c.hex_fa.Thm_GlobalTheory_ZM_IsGaloisCover_existsUnique_desc
import Theorems.hex_0a.hex_fe.Thm_GlobalTheory_exists_isAffineQuotient_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.GaloisQuotient
open TopologicalSpace
namespace GlobalTheory.GaloisQuotient
theorem _root_.solution : ∀ (K : Type) [Field K] (X Y : Scheme.{0}) (π : X ⟶ Y) (sY : Y ⟶ Sp K) (Ga : Type) [Group Ga] (ρ : Ga → (X ⟶ X)), IsGaloisCover Ga ρ π → IsSeparated sY → LocallyOfFiniteType sY → IsQProjOver (π ≫ sY) → IsQProjOver sY := by
  intro K _ X Y π sY Ga _ ρ hG hs hl hq
  have : Finite Ga := hG.finite
  let ρ' : Ga →* Aut X :=
    { toFun := fun a => ⟨ρ a⁻¹, ρ a, by rw [← hG.mul, inv_mul_cancel, hG.one], by rw [← hG.mul, mul_inv_cancel, hG.one]⟩
      map_one' := by
        ext1
        show ρ 1⁻¹ = _
        rw [inv_one, hG.one]
        rfl
      map_mul' := fun a c => by
        ext1
        show ρ (a * c)⁻¹ = ρ c⁻¹ ≫ ρ a⁻¹
        rw [mul_inv_rev, hG.mul] }
  have hρ' : ∀ a, (ρ' a).hom = ρ a⁻¹ := fun a => rfl
  have : OrbitsInAffineOpens ρ' := OrbitsInAffineOpens.of_isQProjOver hq ρ'
  obtain ⟨Y', q, hQ⟩ := (exists_isAffineQuotient_iff ρ').mpr inferInstance
  obtain ⟨L', hL'⟩ := exists_isAmpleLB_of_isAffineQuotient hQ hq
  have hqi : ∀ a, ρ a ≫ q = q := fun a => by
    have := hQ.comp_eq a⁻¹
    rwa [hρ', inv_inv] at this
  obtain ⟨f, hf, -⟩ := GlobalTheory.ZM.IsGaloisCover.existsUnique_desc hG q hqi
  have hπi : ∀ a, (ρ' a).hom ≫ π = π := fun a => by rw [hρ']; exact hG.inv _
  have hfg : f ≫ hQ.desc π hπi = 𝟙 Y := by
    obtain ⟨u, -, hu⟩ := GlobalTheory.ZM.IsGaloisCover.existsUnique_desc hG π hG.inv
    have h1 := hu (f ≫ hQ.desc π hπi) (by
      show π ≫ f ≫ hQ.desc π hπi = π
      rw [← Category.assoc, hf, hQ.comp_desc])
    have h2 := hu (𝟙 Y) (by
      show π ≫ 𝟙 Y = π
      exact Category.comp_id π)
    rw [h1, h2]
  have hgf : hQ.desc π hπi ≫ f = 𝟙 Y' :=
    hQ.hom_ext (by rw [← Category.assoc, hQ.comp_desc, hf, Category.comp_id])
  have : IsIso f := ⟨⟨hQ.desc π hπi, hfg, hgf⟩⟩
  have hA : IsAmpleLB (L'.pull f) := GlobalTheory.IsAmpleLB.pull_of_isFinite hL' f
  have := hl
  exact GlobalTheory.IsAmpleLB.isQProjOver hA sY
end GlobalTheory.GaloisQuotient
