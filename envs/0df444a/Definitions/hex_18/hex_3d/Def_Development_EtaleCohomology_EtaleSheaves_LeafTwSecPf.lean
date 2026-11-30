-- Prove2me | Definitions.hex_18.hex_3d.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafTwSecPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:33:29.615541+00:00
-- url     : https://prove2.me/theorems/183d7b0d-6205-4b0d-a66d-b63de36855f5
-- title:
--   Leaf Tw Sec Pf
-- statement:
--   Definitions and structural lemmas for Leaf Tw Sec Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwSecPf.lean

import Definitions.hex_d4.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwistPf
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
namespace LateralTheory.E.LeafTwSecPf
def ρ {B : Type} [CommRing B] (U : Over (Spec (CommRingCat.of B))) : B →+* Γ(U.left, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ U.hom.appTop).hom
abbrev Pr (q : ℕ) (k : ℤ) (X : Scheme.{0}) : (Over X)ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} (ZMod q)) :=
  (Over.forget X).op ⋙ (Scheme.Γ ⋙ twF q k)
abbrev Cst (q : ℕ) (X : Scheme.{0}) : (Over X)ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} (ZMod q)) :=
  (Functor.const _).obj (ModuleCat.of _ (ULift.{1} (ZMod q)))
def gen {q : ℕ} {B : Type} [CommRing B] (ζ : Prim q B) (k : ℤ) (U : Over (Spec (CommRingCat.of B))) :
    (Pr q k _).obj (op U) :=
  Submodule.Quotient.mk (Finsupp.single (Prim.map (ρ U) ζ) 1)
theorem gen_map {q : ℕ} {B : Type} [CommRing B] (ζ : Prim q B) (k : ℤ) {U V : Over (Spec (CommRingCat.of B))}
    (f : V ⟶ U) : ((Pr q k _).map f.op).hom (gen ζ k U) = gen ζ k V := by
  change Submodule.Quotient.mk (Finsupp.mapDomain _ (Finsupp.single _ _)) = _
  rw [Finsupp.mapDomain_single]
  have h : Prim.map (Scheme.Γ.map f.left.op).hom (Prim.map (ρ U) ζ) = Prim.map (ρ V) ζ := by
    apply Subtype.ext
    change (Scheme.Γ.map f.left.op).hom (ρ U ζ.1) = ρ V ζ.1
    simp only [ρ]
    rw [← Over.w f]
    first | rfl | simp [Scheme.Hom.comp_appTop] | simp
  exact congrArg (fun z => Submodule.Quotient.mk (p := twRel q k _) (Finsupp.single z (1 : ULift.{1} (ZMod q)))) h
def cmap {q : ℕ} {B : Type} [CommRing B] (ζ : Prim q B) (k : ℤ) : Cst q _ ⟶ Pr q k (Spec (CommRingCat.of B)) where
  app U := ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ (gen ζ k U.unop))
  naturality := by
    intro U V f
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change (LinearMap.toSpanSingleton (ULift.{1} (ZMod q)) _ (gen ζ k V.unop)) (1 : ULift.{1} (ZMod q)) =
      ((Pr q k _).map f).hom ((LinearMap.toSpanSingleton (ULift.{1} (ZMod q)) _ (gen ζ k U.unop)) (1 : ULift.{1} (ZMod q)))
    simp only [LinearMap.toSpanSingleton_apply, one_smul]
    exact (gen_map ζ k f.unop).symm
def LeafTwLB : Prop := ∀ (q : ℕ) [NeZero q] (B : Type) [CommRing B] (ζ : Prim q B) (k : ℤ),
  IsIso ((presheafToSheaf (Scheme.etaleTopology.over (Spec (CommRingCat.of B))) (ModuleCat.{1} (ULift.{1} (ZMod q)))).map
    (cmap ζ k))
def LeafTwSurj : Prop := ∀ (q : ℕ) [NeZero q] (B : Type) [CommRing B] (ζ : Prim q B) (k : ℤ),
  Presheaf.IsLocallySurjective (Scheme.etaleTopology.over (Spec (CommRingCat.of B))) (cmap ζ k)
def LeafTwInj : Prop := ∀ (q : ℕ) [NeZero q] (B : Type) [CommRing B] (ζ : Prim q B) (k : ℤ),
  Presheaf.IsLocallyInjective (Scheme.etaleTopology.over (Spec (CommRingCat.of B))) (cmap ζ k)
end LateralTheory.E.LeafTwSecPf


