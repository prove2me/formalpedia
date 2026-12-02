-- Prove2me | Definitions.hex_a3.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeOnCechNerveExactAt
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeOnCechNerveExactAt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T10:09:15.992566+00:00
-- url     : https://prove2.me/theorems/a370d9de-8234-5863-8d62-e1c7664e1081
-- title:
--   Free On Cech Nerve Exact At
-- statement:
--   Definitions and structural lemmas for Free On Cech Nerve Exact At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FreeOnCechNerveExactAt.lean

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_77.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CechAcyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian Simplicial GlobalTheory.Et
universe v u
noncomputable section
namespace GlobalTheory.Et.FreeCech
variable {U V : Scheme.{0}} (π : V ⟶ U) (W : Scheme.{0})
def Img : Type 1 := {t : ULift.{1} (W ⟶ U) // ∃ s : W ⟶ V, s ≫ π = t.down}
def toImg : ULift.{1} (W ⟶ V) ⟶ Img π W :=
  TypeCat.ofHom fun s => ⟨⟨s.down ≫ π⟩, s.down, rfl⟩
def split : SplitEpi (toImg π W) where
  section_ := TypeCat.ofHom fun t => ⟨t.2.choose⟩
  id := by
    ext t
    exact Subtype.ext (ULift.ext _ _ t.2.choose_spec)
abbrev Pow (k : ℕ) : Scheme.{0} := widePullback.{0} U (fun _ : Fin (k + 1) => V) (fun _ => π)
def ptCone (k : ℕ) : Cone (WidePullbackShape.wideCospan (Img π W)
    (fun _ : Fin (k + 1) => ULift.{1} (W ⟶ V)) (fun _ => toImg π W)) :=
  WidePullbackShape.mkCone (X := ULift.{1} (W ⟶ Pow π k))
    (TypeCat.ofHom fun x => (⟨⟨x.down ≫ WidePullback.base _⟩, x.down ≫ WidePullback.π _ 0, by simp⟩ : Img π W))
    (fun j => TypeCat.ofHom fun x => (⟨x.down ≫ WidePullback.π _ j⟩ : ULift.{1} (W ⟶ V)))
    (fun j => by
      ext x
      exact Subtype.ext (ULift.ext _ _
        (show (x.down ≫ WidePullback.π _ j) ≫ π = x.down ≫ WidePullback.base _ by simp)))
def ptConeIsLimit (k : ℕ) : IsLimit (ptCone π W k) where
  lift c := TypeCat.ofHom fun x => (⟨WidePullback.lift (c.π.app none x).1.down
    (fun j => (c.π.app (some j) x).down)
    (fun j => congrArg (fun t : Img π W => t.1.down)
      (types_congr_hom (c.w (WidePullbackShape.Hom.term j)) x))⟩ : ULift.{1} (W ⟶ Pow π k))
  fac c j := by
    ext x
    cases j with
    | none => exact Subtype.ext (ULift.ext _ _ (WidePullback.lift_base ..))
    | some j => exact ULift.ext _ _ (WidePullback.lift_π ..)
  uniq c m hm := by
    ext x
    apply ULift.ext
    apply WidePullback.hom_ext
    · intro j
      exact (congrArg ULift.down (types_congr_hom (hm (some j)) x)).trans
        (WidePullback.lift_π (fun _ => π) _ (fun j => (c.π.app (some j) x).down) _ j).symm
    · exact (congrArg (fun t : Img π W => t.1.down) (types_congr_hom (hm none) x)).trans
        (WidePullback.lift_base ..).symm
end GlobalTheory.Et.FreeCech
namespace GlobalTheory.Et.FreeCech
variable {U V : Scheme.{0}} (π : V ⟶ U) (W : Scheme.{0})
abbrev pts : Scheme.{0} ⥤ Type 1 := uliftYoneda.{1} ⋙ (evaluation Scheme.{0}ᵒᵖ (Type 1)).obj (op W)
def cechIso : (Arrow.mk π).cechNerve ⋙ pts W ≅ (Arrow.mk (toImg π W)).cechNerve :=
  NatIso.ofComponents (fun n => (ptConeIsLimit π W n.unop.len).conePointUniqueUpToIso (limit.isLimit _))
    (fun {n m} f => by
      apply WidePullback.hom_ext
      · intro j
        have h1 := (ptConeIsLimit π W m.unop.len).conePointUniqueUpToIso_hom_comp (limit.isLimit _) (some j)
        have h2 := (ptConeIsLimit π W n.unop.len).conePointUniqueUpToIso_hom_comp (limit.isLimit _)
          (some (f.unop.toOrderHom j))
        simp only [Category.assoc, Arrow.cechNerve_map, WidePullback.lift_π]
        erw [h1, h2]
        ext x
        apply ULift.ext
        show x.down ≫ ((Arrow.mk π).cechNerve.map f) ≫ WidePullback.π _ j = x.down ≫ WidePullback.π _ _
        exact congrArg (fun g => x.down ≫ g) (WidePullback.lift_π (fun _ => π) _ _ _ j)
      · have h1 := (ptConeIsLimit π W m.unop.len).conePointUniqueUpToIso_hom_comp (limit.isLimit _) none
        have h2 := (ptConeIsLimit π W n.unop.len).conePointUniqueUpToIso_hom_comp (limit.isLimit _) none
        simp only [Category.assoc, Arrow.cechNerve_map, WidePullback.lift_base]
        erw [h1, h2]
        ext x
        apply Subtype.ext
        apply ULift.ext
        show x.down ≫ ((Arrow.mk π).cechNerve.map f) ≫ WidePullback.base _ = x.down ≫ WidePullback.base _
        exact congrArg (fun g => x.down ≫ g) (WidePullback.lift_base (fun _ => π) _ _ _))
end GlobalTheory.Et.FreeCech
namespace GlobalTheory.Et.FreeCech
variable {U V : Scheme.{0}} (π : V ⟶ U) (W : Scheme.{0})
end GlobalTheory.Et.FreeCech
namespace GlobalTheory.Et
end GlobalTheory.Et


