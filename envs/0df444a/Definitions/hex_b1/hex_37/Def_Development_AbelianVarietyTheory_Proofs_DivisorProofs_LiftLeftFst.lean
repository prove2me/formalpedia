-- Prove2me | Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:22:12.477072+00:00
-- url     : https://prove2.me/theorems/b137f20f-81a8-576c-a5e5-5d35abd37ba1
-- title:
--   Lift Left Fst
-- statement:
--   Definitions and structural lemmas for Lift Left Fst, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftLeftFst.lean

import Mathlib
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AbDual
variable {S S' : Scheme.{0}} {b : S' ⟶ S}
section Pt
variable {G : Over S} [GrpObj G] {G' : Over S'} [GrpObj G'] {φ : G'.left ⟶ G.left}
def liftPt (hφ : IsGrpPullback G' G b φ) {X : Scheme.{0}} (s : X ⟶ S') (x : X ⟶ G.left)
    (w : x ≫ G.hom = s ≫ b) : Over.mk s ⟶ G' :=
  Over.homMk (hφ.1.lift x s w) (hφ.1.lift_snd _ _ _)
end Pt
section Pt
variable {G : Over S} [GrpObj G] {G' : Over S'} [GrpObj G'] {φ : G'.left ⟶ G.left}
def pushP (hφ : IsGrpPullback G' G b φ) {X : Scheme.{0}} {s : X ⟶ S'} {s₀ : X ⟶ S} (hs : s ≫ b = s₀)
    (x : Over.mk s ⟶ G') : Over.mk s₀ ⟶ G :=
  Over.homMk (x.left ≫ φ) (by
    show _ ≫ G.hom = s₀
    rw [Category.assoc, hφ.1.w, ← Category.assoc, Over.w x]
    exact hs)
theorem trR_w (T : Over S') :
    (fst G (Over.mk (T.hom ≫ b))).left ≫ G.hom = ((snd G (Over.mk (T.hom ≫ b))).left ≫ T.hom) ≫ b := by
  rw [Over.w (fst G _), ← Over.w (snd G (Over.mk (T.hom ≫ b))), Category.assoc]
  rfl
def trR (hφ : IsGrpPullback G' G b φ) (T : Over S') :
    Over.mk ((snd G (Over.mk (T.hom ≫ b))).left ≫ T.hom) ⟶ G' ⊗ T :=
  lift (liftPt hφ _ (fst G (Over.mk (T.hom ≫ b))).left (trR_w T))
    (Over.homMk (snd G (Over.mk (T.hom ≫ b))).left rfl)
theorem trL_w (T : Over S') :
    (snd (Over.mk (T.hom ≫ b)) G).left ≫ G.hom = ((fst (Over.mk (T.hom ≫ b)) G).left ≫ T.hom) ≫ b := by
  rw [Over.w (snd _ G), ← Over.w (fst (Over.mk (T.hom ≫ b)) G), Category.assoc]
  rfl
def trL (hφ : IsGrpPullback G' G b φ) (T : Over S') :
    Over.mk ((fst (Over.mk (T.hom ≫ b)) G).left ≫ T.hom) ⟶ T ⊗ G' :=
  lift (Over.homMk (fst (Over.mk (T.hom ≫ b)) G).left rfl)
    (liftPt hφ _ (snd (Over.mk (T.hom ≫ b)) G).left (trL_w T))
end Pt
section Main
variable {A B : Over S} [GrpObj A] [GrpObj B] {A' B' : Over S'} [GrpObj A'] [GrpObj B']
  {f : A'.left ⟶ A.left} {g : B'.left ⟶ B.left} {h : (A' ⊗ B').left ⟶ (A ⊗ B).left}
end Main
end GlobalTheory.AbDual


