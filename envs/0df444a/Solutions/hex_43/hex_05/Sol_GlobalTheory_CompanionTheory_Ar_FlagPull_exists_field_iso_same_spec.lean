-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagPull.exists_field_iso_same_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:27:22.210446+00:00
-- url     : https://prove2.me/submissions/f950656e-f522-40b8-b00c-b3875b11b70e

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPull
variable {X : Scheme.{0}} {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂]
namespace GlobalTheory.CompanionTheory.Ar.FlagPull
theorem _root_.solution {R : CommRingCat.{0}} (g₁ : R →+* Ω₁) (g₂ : R →+* Ω₂) (b₁ : Function.Bijective g₁)
    (b₂ : Function.Bijective g₂) (F : Spec R ⟶ X) {ξ₁ : Spec (CommRingCat.of Ω₁) ⟶ X}
    {ξ₂ : Spec (CommRingCat.of Ω₂) ⟶ X} (a₁ : Spec.map (CommRingCat.ofHom g₁ : R ⟶ CommRingCat.of Ω₁) ≫ F = ξ₁)
    (a₂ : Spec.map (CommRingCat.ofHom g₂ : R ⟶ CommRingCat.of Ω₂) ≫ F = ξ₂) :
    ∃ ψ : Ω₁ ≃+* Ω₂, spMap ψ.toRingHom ≫ ξ₁ = ξ₂ := by
  subst a₁ a₂
  let e₁ := RingEquiv.ofBijective g₁ b₁
  let e₂ := RingEquiv.ofBijective g₂ b₂
  refine ⟨e₁.symm.trans e₂, ?_⟩
  have hc : (e₁.symm.trans e₂).toRingHom.comp g₁ = g₂ := by
    ext x
    show e₂ (e₁.symm (e₁ x)) = e₂ x
    rw [e₁.symm_apply_apply]
  rw [← Category.assoc]
  congr 1
  rw [← hc]
  exact (spMap_comp (A := R) g₁ _).symm
end GlobalTheory.CompanionTheory.Ar.FlagPull
