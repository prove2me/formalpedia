-- Prove2me | solution 1 for GlobalTheory.ModelCompare.extends_iff_of_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:16:41.511179+00:00
-- url     : https://prove2.me/submissions/bbb002b5-6876-4b00-b33c-81f88157932e

import Mathlib
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_16.hex_7a.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_OpenModelSections
import Definitions.hex_c6.hex_38.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsCoeffFieldOfCoeff
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_66.hex_a6.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_RangeJSubsetAbLocus
import Definitions.hex_42.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushInvertibleIffOfIsReduced
import Theorems.hex_9e.hex_6b.Thm_GlobalTheory_ModelCompare_secMap_secEquiv
import Theorems.hex_e0.hex_02.Thm_GlobalTheory_ModelScope_extends_iff_of_subset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ModelCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ModuliCompare GlobalTheory.ObjPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
variable {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable (Y : Model Xo c β)
namespace GlobalTheory.ModelCompare
theorem _root_.solution (U : Y.X.Opens) (hU : Set.range Y.j ⊆ (U : Set Y.X))
    (σ : 𝟙_ (Over (Xo.XF c)) ⟶ Y.oF.t.G) : Y.Extends U σ ↔ (toSecond Y).Extends (secEquiv Y σ) U := by
  rw [ModelScope.extends_iff_of_subset Y U hU]
  unfold IndefiniteRowSideFullHecke.OpenModelSections.Model.Extends
  rw [secMap_secEquiv]
  show _ ↔ ∃ τ : Over.mk U.ι ⟶ Y.t.G, (Y.j ∣_ U) ≫ τ.left = (Y.j ⁻¹ᵁ U).ι ≫ σ.left ≫ Y.m.φ
  constructor
  · rintro ⟨j', σ', h₀, h₁, h₂⟩
    refine ⟨Over.homMk σ' h₁, ?_⟩
    have e : Y.j ∣_ U = (Y.j ⁻¹ᵁ U).ι ≫ j' := by
      rw [← cancel_mono U.ι, morphismRestrict_ι, Category.assoc, h₀]
    rw [e, Category.assoc, ← h₂]
    rfl
  · rintro ⟨τ, hτ⟩
    have hr : Set.range (𝟙 (Xo.XF c) : _ ⟶ _) ⊆ Set.range (Y.j ⁻¹ᵁ U).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      exact hU ⟨x, rfl⟩
    have hi := IsOpenImmersion.lift_fac (Y.j ⁻¹ᵁ U).ι (𝟙 _) hr
    refine ⟨IsOpenImmersion.lift (Y.j ⁻¹ᵁ U).ι (𝟙 _) hr ≫ Y.j ∣_ U, τ.left, ?_, Over.w τ, ?_⟩
    · rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hi, Category.id_comp]
    · rw [Category.assoc, hτ, ← Category.assoc, hi, Category.id_comp]
end GlobalTheory.ModelCompare
