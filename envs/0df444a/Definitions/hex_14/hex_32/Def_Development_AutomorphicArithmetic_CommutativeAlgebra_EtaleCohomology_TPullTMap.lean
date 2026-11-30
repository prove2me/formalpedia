-- Prove2me | Definitions.hex_14.hex_32.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TPullTMap
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TPullTMap
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:26:34.073713+00:00
-- url     : https://prove2.me/theorems/1432a2dc-670f-5cd6-b3ca-3f1fc6cd4405
-- title:
--   TPull TMap
-- statement:
--   Definitions and structural lemmas for TPull TMap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/TPullTMap.lean

import Definitions.hex_13.hex_48.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_ZeroPull
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Theorems.hex_23.hex_0b.Thm_CrystallineSemistableComparison_P_les
import Theorems.hex_63.hex_65.Thm_CrystallineSemistableComparison_P_ses_cochains

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH
namespace UpperTheory.Ru.crystallineComparison.Th
variable {C : Type 1} [Category.{0} C]
def zm (F : Coef C) : C ⥤ ModuleCat.{1} ℤ where
  obj A := ModuleCat.of ℤ (F.obj A)
  map φ := ModuleCat.ofHom (F.map φ).hom.toIntLinearMap
  map_id A := by ext x; simp
  map_comp φ ψ := by ext x; simp
def zmMap {F G : Coef C} (α : F ⟶ G) : zm F ⟶ zm G where
  app A := ModuleCat.ofHom (α.app A).hom.toIntLinearMap
  naturality A B φ := by
    ext x
    exact congrArg (fun f => f.hom x) (α.naturality φ)
abbrev TH (P : C ⥤ Type) (F : Coef C) (j : ℕ) : Type 1 := CH.H (elF P (zm F)) j
def tPull {Q P : C ⥤ Type} (u : Q ⟶ P) (F : Coef C) (j : ℕ) : TH P F j →+ TH Q F j :=
  ((elMor u (zm F)).pull j).toAddMonoidHom
def tMap (P : C ⥤ Type) {F G : Coef C} (α : F ⟶ G) (j : ℕ) : TH P F j →+ TH P G j :=
  ((elCoef P (zmMap α)).pull j).toAddMonoidHom
theorem ses_app (S : ShortComplex (Coef C)) (h : S.ShortExact) :
    (∀ A, Function.Injective (S.f.app A).hom) ∧ (∀ A, Function.Exact (S.f.app A).hom (S.g.app A).hom) ∧
      ∀ A, Function.Surjective (S.g.app A).hom := by
  have := h.mono_f
  have := h.epi_g
  refine ⟨fun A => ?_, fun A => ?_, fun A => ?_⟩
  · exact (AddCommGrpCat.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance A)
  · have := (h.map_of_exact ((evaluation C AddCommGrpCat.{1}).obj A)).exact
    exact (ShortComplex.ab_exact_iff_function_exact _).1 this
  · exact (AddCommGrpCat.epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app _).1 inferInstance A)
theorem les_ex (P : C ⥤ Type) (S : ShortComplex (Coef C)) (h : S.ShortExact) :
    ∃ δ : ∀ n, TH P S.X₃ n →ₗ[ℤ] TH P S.X₁ (n + 1),
      (∀ n (y : (cx (elF P (zm S.X₂))).X n) (x : (cx (elF P (zm S.X₁))).X (n + 1)) hz hx,
        (elCoef P (zmMap S.f)).hom.f (n + 1) x = (cx (elF P (zm S.X₂))).d n y →
          δ n ((cx (elF P (zm S.X₃))).cls ((elCoef P (zmMap S.g)).hom.f n y) hz) = (cx (elF P (zm S.X₁))).cls x hx) ∧
      Function.Injective ((elCoef P (zmMap S.f)).hom.mapH 0) ∧
      (∀ n, Function.Exact ((elCoef P (zmMap S.f)).hom.mapH n) ((elCoef P (zmMap S.g)).hom.mapH n)) ∧
      (∀ n, Function.Exact ((elCoef P (zmMap S.g)).hom.mapH n) (δ n)) ∧
      ∀ n, Function.Exact (δ n) ((elCoef P (zmMap S.f)).hom.mapH (n + 1)) := by
  obtain ⟨hi, he, hs⟩ := ses_app S h
  obtain ⟨h1, h2, h3⟩ := CrystallineSemistableComparison.P.ses_cochains (Functor.whiskerLeft (CategoryOfElements.π P) (zmMap S.f))
    (Functor.whiskerLeft (CategoryOfElements.π P) (zmMap S.g))
    (fun T => hi T.1) (fun T => he T.1) (fun T => hs T.1)
  exact CrystallineSemistableComparison.P.les _ _ h1 h2 h3
def tδ (P : C ⥤ Type) (S : ShortComplex (Coef C)) (h : S.ShortExact) (j : ℕ) : TH P S.X₃ j →+ TH P S.X₁ (j + 1) :=
  (Classical.choose (les_ex P S h) j).toAddMonoidHom
end UpperTheory.Ru.crystallineComparison.Th


