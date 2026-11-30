-- Prove2me | Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TraitSectionBasisDescendsFiniteDvrExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TraitSectionBasisDescendsFiniteDvrExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:08:08.415991+00:00
-- url     : https://prove2.me/theorems/3d242d47-40bb-5bce-bb24-6ac0da1fe3e1
-- title:
--   Trait Section Basis Descends Finite Dvr Extension
-- statement:
--   Definitions and structural lemmas for Trait Section Basis Descends Finite Dvr Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TraitSectionBasisDescendsFiniteDvrExtension.lean

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_0b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMoveMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.OneBasis.TraitDescent
open GlobalTheory.FieldBaseChange GlobalTheory.ThetaSpecialise TopologicalSpace
section Algebra
variable {W K W' K' M₀ M₁ M₀' M₁' : Type} [CommRing W] [CommRing K] [CommRing W'] [CommRing K']
  [AddCommGroup M₀] [Module W M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₀'] [Module W' M₀']
  [AddCommGroup M₁'] [Module K' M₁'] {io : W →+* W'} {a : W →+* K} {a' : W' →+* K'} {io' : K →+* K'}
end Algebra
section Flat
variable {S F : Type} [CommRing S] [CommRing F] {fS : S →+* F} {X Y Y' : Scheme.{0}}
  {π : Y ⟶ Spec (CommRingCat.of S)} {π' : Y' ⟶ Spec (CommRingCat.of F)} {p : Y' ⟶ Y}
  (H : IsPullback p π' π (Spec.map (CommRingCat.ofHom fS))) {n : ℕ} (c : Fin n → F)
variable [Flat π] (hi : ∀ a : Fin n → S, ∑ i, fS (a i) * c i = 0 → ∀ i, a i = 0)
include H hi
variable (hc : ∀ y, ∃ a : Fin n → S, y = ∑ i, fS (a i) * c i)
include hc
end Flat
section Main
variable {Z : Scheme.{0}} (G : Over Z) (L : LB G.left) (N : ℕ) {R R' : Type} [CommRing R] [CommRing R']
abbrev str (χ : Sp R ⟶ Z) : (Over.mk χ ⊗ G).left ⟶ Spec (CommRingCat.of R) := (fst (Over.mk χ) G).left
abbrev Sc (χ : Sp R ⟶ Z) : Type :=
  SecOver (str G χ) (LB.LinComb L (K := Fin 1) (fun _ => (snd (Over.mk χ) G).left) (fun _ => (N : ℤ)))
theorem whisker_pb {χ : Sp R ⟶ Z} {χ' : Sp R' ⟶ Z} (g : R →+* R') (e : spMap g ≫ χ = χ') :
    IsPullback ((Over.homMk (spMap g) e : Over.mk χ' ⟶ Over.mk χ) ▷ G).left (str G χ') (str G χ)
      (Spec.map (CommRingCat.ofHom g)) := by
  refine IsPullback.of_right (h₁₂ := (snd (Over.mk χ) G).left) (v₁₃ := G.hom) (h₂₂ := χ) ?_ ?_
    (IsPullback.of_hasPullback χ G.hom).flip
  · rw [← Over.comp_left, whiskerRight_snd, e]
    exact (IsPullback.of_hasPullback χ' G.hom).flip
  · rw [← Over.comp_left, whiskerRight_fst]; rfl
theorem whisker_snd' {T T' : Over Z} (h : T' ⟶ T) (_k : Fin 1) :
    (snd T' G).left = (h ▷ G).left ≫ (snd T G).left := by rw [← Over.comp_left, whiskerRight_snd]
abbrev pb {χ : Sp R ⟶ Z} {χ' : Sp R' ⟶ Z} (g : R →+* R') (e : spMap g ≫ χ = χ') : Sc G L N χ →ₛₗ[g] Sc G L N χ' :=
  pullOver L (fun _ => (N : ℤ)) (whisker_pb G g e).w (whisker_snd' G _)
instance flat_str [Flat G.hom] (χ : Sp R ⟶ Z) : Flat (str G χ) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback χ G.hom).flip ‹_›
variable {G L N} (hL : L.IsLB)
include hL
end Main
end GlobalTheory.OneBasis.TraitDescent


