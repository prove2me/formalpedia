-- Prove2me | Definitions.hex_17.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafKill1Of
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafKill1Of
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:46:46.108108+00:00
-- url     : https://prove2.me/theorems/17ae78b7-180c-5ae4-b5cc-83c8f83888f8
-- title:
--   Leaf Kill1 Of
-- statement:
--   Definitions and structural lemmas for Leaf Kill1 Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafKill1Of.lean

import Definitions.hex_6b.hex_42.Def_Development_EtaleCohomology_EtaleSheaves_LeafDegCut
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.E.LeafKill1Pf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut
abbrev YA {Y B : Scheme.{0}} (p : Y ⟶ B) (U : B.Etale) {A : Type} [CommRing A] (t : Sp A ⟶ U.left) : Scheme.{0} :=
  pullback (toBY p U) t
abbrev prA {Y B W : Scheme.{0}} (p : Y ⟶ B) (ι : W ⟶ B) (U : B.Etale) {A : Type} [CommRing A] (t : Sp A ⟶ U.left) :
    pullback (pullback.snd (toBY p U) t ≫ t ≫ U.hom) ι ⟶ YA p U t :=
  pullback.fst _ _
abbrev aW {Y B W : Scheme.{0}} (p : Y ⟶ B) (ι : W ⟶ B) (U : B.Etale) {A : Type} [CommRing A] (t : Sp A ⟶ U.left) :
    pullback (pullback.snd (toBY p U) t ≫ t ≫ U.hom) ι ⟶ pullback (pullback.snd p U.hom ≫ U.hom) ι :=
  pullback.map _ _ _ _ (pullback.fst (toBY p U) t) (𝟙 W) (𝟙 B)
    (by erw [Category.comp_id]; exact (pullback.condition_assoc _).symm) (by simp)
abbrev ptA (q : ℕ) (i : ℤ) {Y B W : Scheme.{0}} (p : Y ⟶ B) (ι : W ⟶ B) (U : B.Etale) {A : Type} [CommRing A]
    (t : Sp A ⟶ U.left) (m : ℤ) :=
  rpl q i (prU p ι U) (prA p ι U t) (aW p ι U t) (pullback.fst (toBY p U) t) (pullback.lift_fst _ _ _).symm m
def LeafStalk : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (i : ℤ) {B W Y : Scheme.{0}} (ι : W ⟶ B) [IsClosedImmersion ι]
  (p : Y ⟶ B), IsProper p → ∀ (U : B.Etale) (m : ℤ) (y : Hrel (ZMod q) (sch.map (prU p ι U)) (tw q i) m),
  (∀ (A : Type) [CommRing A] (t : Sp A ⟶ U.left), SH A → ptA q i p ι U t m y = 0) →
  Cov U (fun _ a => rY q i p ι a m y = 0)
def LeafPtW : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (k : Type) [Field k], IsUnit (q : k) → ∀ (i : ℤ)
  {B W Y : Scheme.{0}} (_ : B ⟶ Sp k) (ι : W ⟶ B) [IsClosedImmersion ι] (V : B.Opens), (V : Set B) = (Set.range ι)ᶜ →
  ∀ (p : Y ⟶ B), IsProper p → ∀ (U : B.Etale) (A : Type) [CommRing A] (t : Sp A ⟶ U.left), SH A →
  ¬ Set.range (t ≫ U.hom : Sp A ⟶ B) ⊆ (V : Set B) → ∀ m : ℤ, Subsingleton (Hrel (ZMod q) (sch.map (prA p ι U t)) (tw q i) m)
def LeafPtV : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (k : Type) [Field k], IsUnit (q : k) → ∀ (i : ℤ)
  {B W Y0 Y1 Y2 : Scheme.{0}} (_ : B ⟶ Sp k) (ι : W ⟶ B) [IsClosedImmersion ι] (V : B.Opens), (V : Set B) = (Set.range ι)ᶜ →
  ∀ (p : Y0 ⟶ B) (g1 : Y1 ⟶ Y0) (g2 : Y2 ⟶ Y1), IsProper p → IsProper (g1 ≫ p) → IsProper (g2 ≫ g1 ≫ p) →
  SHV q i V p g1 g2 → ∀ (U : B.Etale) (y : Hrel (ZMod q) (sch.map (prU (g1 ≫ p) ι U)) (tw q i) 1)
  (A : Type) [CommRing A] (t : Sp A ⟶ U.left), SH A → Set.range (t ≫ U.hom : Sp A ⟶ B) ⊆ (V : Set B) →
  ptA q i (g2 ≫ g1 ≫ p) ι U t 1 (gY q i (g1 ≫ p) g2 ι U 1 y) = 0
end LateralTheory.E.LeafKill1Pf


