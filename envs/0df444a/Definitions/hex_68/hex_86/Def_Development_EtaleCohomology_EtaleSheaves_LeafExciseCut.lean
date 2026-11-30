-- Prove2me | Definitions.hex_68.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_LeafExciseCut
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafExciseCut
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:30:28.77955+00:00
-- url     : https://prove2.me/theorems/688679ab-9246-5810-8fa6-4470540a1067
-- title:
--   Leaf Excise Cut
-- statement:
--   Definitions and structural lemmas for Leaf Excise Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafExciseCut.lean

import Definitions.hex_ad.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_CupUnitChernKummerLaws
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.E.E8.ExciseCut
def relMap (q : ℕ) {Z' X' Z X : Scheme.{0}} (ι' : Z' ⟶ X') (ι : Z ⟶ X) (g : Z' ⟶ Z) (f : X' ⟶ X)
    (w : ι' ≫ f = g ≫ ι) (i n : ℤ) :
    HK (ZMod q) (mappingCone ((chains _).map (sch.map ι))) (tw q i) n →+
      HK (ZMod q) (mappingCone ((chains _).map (sch.map ι'))) (tw q i) n :=
  HK.pull (ZMod q) (mappingCone.map ((chains _).map (sch.map ι')) ((chains _).map (sch.map ι))
    ((chains _).map (sch.map g)) ((chains _).map (sch.map f)) (by simp only [← Functor.map_comp, w])) (tw q i) n
def relMapBC (q : ℕ) {Z' X' Z X : Scheme.{0}} (ι' : Z' ⟶ X') (ι : Z ⟶ X) (g : Z' ⟶ Z) (f : X' ⟶ X)
    (w : ι' ≫ f = g ≫ ι) {T : Scheme.{0}} (s : T ⟶ X) (i n : ℤ) :=
  relMap q (pullback.map (ι' ≫ f) s f s ι' (𝟙 T) (𝟙 X) (by simp) (by simp)) (pullback.snd ι s)
    (pullback.map (ι' ≫ f) s ι s g (𝟙 T) (𝟙 X) (by simp [w]) (by simp)) (pullback.snd f s) (by rw [pullback.lift_snd, pullback.lift_snd]) i n
def LeafConeZero : Prop := ∀ (R : Type) [CommRing R] {K L : Cx R} (φ : K ⟶ L) (F : Shv R),
  (∀ n, Function.Bijective (HK.pull R φ F n)) → ∀ n, Subsingleton (HK R (mappingCone φ) F n)
def LeafConeFive : Prop := ∀ (R : Type) [CommRing R] {K₁ L₁ K₂ L₂ : Cx R} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
  (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) (F : Shv R),
  (∀ n, Function.Bijective (HK.pull R a F n)) → (∀ n, Function.Bijective (HK.pull R b F n)) →
  ∀ n, Function.Bijective (HK.pull R (mappingCone.map φ₁ φ₂ a b comm) F n)
def ExcisionRelationSquare : Prop := Base → ∀ (q : ℕ) [NeZero q] {Z' X' Z X : Scheme.{0}} (ι' : Z' ⟶ X') (ι : Z ⟶ X) (g : Z' ⟶ Z)
  (f : X' ⟶ X) (w : ι' ≫ f = g ≫ ι) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact ι] [QuasiSeparated ι]
  [QuasiCompact ι'] [QuasiSeparated ι'], IsUnit (q : Γ(X, ⊤)) → ∀ i : ℤ,
  (∀ (A : Type) [CommRing A] (s : Spec (CommRingCat.of A) ⟶ X), SH A → ∀ n,
    Function.Bijective (relMapBC q ι' ι g f w s i n)) →
  ∀ n, Function.Bijective (relMap q ι' ι g f w i n)
def LeafExciseLocal : Prop := Base → ∀ (q : ℕ) [NeZero q] {X' X Z : Scheme.{0}} (f : X' ⟶ X) [IsProper f]
  (ι : Z ⟶ X) [IsClosedImmersion ι], IsUnit (q : Γ(X, ⊤)) → ∀ U : X.Opens, (U : Set X) = (Set.range ι)ᶜ →
  IsIso (f ∣_ U) → ∀ (A : Type) [CommRing A] (s : Spec (CommRingCat.of A) ⟶ X), SH A → ∀ i n : ℤ,
  Function.Bijective (relMapBC q (pullback.fst f ι) ι (pullback.snd f ι) f pullback.condition s i n)
end LateralTheory.E.E8.ExciseCut


