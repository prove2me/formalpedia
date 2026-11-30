-- Prove2me | solution 1 for GlobalTheory.SpecialTorsion.exists_affine_fac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:25:16.556297+00:00
-- url     : https://prove2.me/submissions/4738fc74-6d49-4155-9b08-1313ff7c0ca3

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsClassicalLiftOfSmooth
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_dd.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_SiegelPullbackTransfer_AdelicGL2ExtOfLocalComponents
import Definitions.hex_c0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpecialFibreTorsionEqReductions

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.SpecialTorsion
variable {S S' : Scheme.{0}}
namespace GlobalTheory.SpecialTorsion
theorem _root_.solution {O : Type} [CommRing O] [IsLocalRing O] {X : Scheme.{0}} (c : Sp O ⟶ X) :
    ∃ (R : CommRingCat.{0}) (i : Spec R ⟶ X) (_ : IsOpenImmersion i) (g : R ⟶ CommRingCat.of O),
      Spec.map g ≫ i = c := by
  obtain ⟨R, i, hi, hx⟩ : ∃ (R : CommRingCat.{0}) (i : Spec R ⟶ X) (_ : IsOpenImmersion i),
      c (IsLocalRing.closedPoint O) ∈ Set.range i :=
    ⟨_, X.affineOpenCover.f (X.affineOpenCover.idx (c (IsLocalRing.closedPoint O))), inferInstance,
      X.affineOpenCover.covers _⟩
  have h := Scheme.preimage_eq_top_of_closedPoint_mem c (U := i.opensRange) hx
  have hr : Set.range c ⊆ Set.range i := by
    rintro _ ⟨y, rfl⟩
    exact (show y ∈ c ⁻¹ᵁ i.opensRange from h ▸ trivial)
  exact ⟨R, i, hi, Spec.preimage (IsOpenImmersion.lift i c hr), by
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]⟩
end GlobalTheory.SpecialTorsion
