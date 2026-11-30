-- Prove2me | Definitions.hex_c3.hex_78.Def_Development_EtaleCohomology_EtaleTrace_LTwoHPf
-- name    : Development_EtaleCohomology_EtaleTrace_LTwoHPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:30:28.29373+00:00
-- url     : https://prove2.me/theorems/c3783cfe-b7d3-59a1-bf69-5b32829bf0e5
-- title:
--   LTwo HPf
-- statement:
--   Definitions and structural lemmas for LTwo HPf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LTwoHPf.lean

import Definitions.hex_08.hex_4c.Def_Development_EtaleCohomology_EtaleTrace_LCoprodInjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
namespace LateralTheory.EtaleTrace
def LTwoCover : Prop := ∀ (R : Type) [CommRing R] {A B E : Scheme.{0}} (i : A ⟶ E) (j : B ⟶ E),
  IsColimit (BinaryCofan.mk i j) → Cover2 R (sch.map i) (sch.map j)
def LTwoOverlap : Prop := ∀ (R : Type) [CommRing R] {A B E : Scheme.{0}} (i : A ⟶ E) (j : B ⟶ E),
  IsColimit (BinaryCofan.mk i j) → ∀ (F : Shv R) (n : ℤ), Subsingleton (H R (pullback (sch.map i) (sch.map j)) F n)
def LTwoMV : Prop := Base → ∀ (R : Type) [CommRing R] {U V E : Spc} (f : U ⟶ E) (g : V ⟶ E), Cover2 R f g →
  ∀ (F : Shv R), (∀ m : ℤ, Subsingleton (H R (pullback f g) F m)) →
  ∀ (n : ℤ) (x : H R E F n), pull R f F n x = 0 → pull R g F n x = 0 → x = 0
def LTwoEpi : Prop := ∀ (R : Type) [CommRing R] {A B E : Scheme.{0}} (i : A ⟶ E) (j : B ⟶ E),
  IsColimit (BinaryCofan.mk i j) → ∀ n, Epi (biprod.desc ((free R).map ((sch.map i).app n)) ((free R).map ((sch.map j).app n)))
instance : PreservesLimitsOfSize.{0, 0} (disc : PSh ⥤ Spc) := by
  unfold disc SimplicialObject.const
  infer_instance
instance : PreservesLimitsOfSize.{0, 0} (sch : Scheme.{0} ⥤ Spc) := by
  unfold sch
  infer_instance
end LateralTheory.EtaleTrace


