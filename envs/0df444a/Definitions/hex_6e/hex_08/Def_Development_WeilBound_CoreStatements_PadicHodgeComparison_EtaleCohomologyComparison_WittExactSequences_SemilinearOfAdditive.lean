-- Prove2me | Definitions.hex_6e.hex_08.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SemilinearOfAdditive
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SemilinearOfAdditive
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:03:39.962546+00:00
-- url     : https://prove2.me/theorems/6e0853fe-7d98-5aef-9d28-083596564d2e
-- title:
--   Semilinear Of Additive
-- statement:
--   Definitions and structural lemmas for Semilinear Of Additive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/SemilinearOfAdditive.lean

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
universe w v u v' u' v'' u''
namespace CrystallineSemistableComparison.D
universe w₁
def semilinearOfAdditive {R R' : Type} [CommRing R] [CommRing R'] (σ : R →+* R') {M : Type w} {M' : Type w₁}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] (τ : M →+ M')
    (h : ∀ (a : R) x, τ (a • x) = σ a • τ x) : M →ₛₗ[σ] M' where
  toFun := τ
  map_add' := map_add τ
  map_smul' := h
def semiMor {R R' : Type} [CommRing R] [CommRing R'] (σ : R →+* R') {C : Type u} [Category.{v} C]
    (E : C ⥤ Type v') (F : C ⥤ ModuleCat.{w} R) (F' : C ⥤ ModuleCat.{w} R') (τ : ∀ A : C, F.obj A →+ F'.obj A)
    (hσ : ∀ A (a : R) x, τ A (a • x) = σ a • τ A x)
    (hn : ∀ {A B : C} (f : A ⟶ B) x, τ B ((F.map f).hom x) = (F'.map f).hom (τ A x)) :
    CH.Mor (CH.elF E F) (CH.elF E F') σ where
  G := 𝟭 _
  τ X := semilinearOfAdditive σ (τ X.1) (hσ X.1)
  nat φ x := hn φ.1 x
def natRes {R R₁ R₂ : Type} [CommRing R] [CommRing R₁] [CommRing R₂] (σ₁ : R →+* R₁) (σ₂ : R →+* R₂)
    {C : Type u} [Category.{v} C] (F₁ : C ⥤ ModuleCat.{w} R₁) (F₂ : C ⥤ ModuleCat.{w} R₂)
    (α : ∀ A : C, F₁.obj A →+ F₂.obj A) (hα : ∀ A (a : R) x, α A (σ₁ a • x) = σ₂ a • α A x)
    (nα : ∀ {A B : C} (f : A ⟶ B) x, α B ((F₁.map f).hom x) = (F₂.map f).hom (α A x)) :
    F₁ ⋙ ModuleCat.restrictScalars σ₁ ⟶ F₂ ⋙ ModuleCat.restrictScalars σ₂ where
  app A :=
    letI : Module R (F₁.obj A) := Module.compHom _ σ₁
    letI : Module R (F₂.obj A) := Module.compHom _ σ₂
    ModuleCat.ofHom {
      toFun := α A
      map_add' := map_add (α A)
      map_smul' := hα A }
  naturality A B f := by
    ext x
    exact nα f x
end CrystallineSemistableComparison.D


