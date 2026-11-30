-- Prove2me | Definitions.hex_6b.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_KummerFields_GmSecSurj
-- name    : Development_EtaleCohomology_EtaleSheaves_KummerFields_GmSecSurj
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:35:49.70317+00:00
-- url     : https://prove2.me/theorems/6b585c15-5a3a-58fc-ab51-ebabd7f778bf
-- title:
--   Gm Sec Surj
-- statement:
--   Definitions and structural lemmas for Gm Sec Surj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerFields/GmSecSurj.lean

import Definitions.hex_19.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection
import Mathlib.AlgebraicGeometry.Sites.Proetale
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf LateralTheory.E.H2CurveOrder.KummerH0Surjection
namespace LateralTheory.E.LeafKumFieldPf.GmSecSurj
def unitsEquivHom (A : Type) [CommRing A] : (Multiplicative ℤ →* A) ≃ Aˣ where
  toFun f := (zpowersHom Aˣ).symm f.toHomUnits
  invFun u := (Units.coeHom A).comp (zpowersHom Aˣ u)
  left_inv f := by ext; simp
  right_inv u := by ext; simp
abbrev LR : CommRingCat.{0} := CommRingCat.of (AddMonoidAlgebra ℤ ℤ)
def homUnits (A : CommRingCat.{0}) : (LR ⟶ A) ≃ Aˣ :=
  ({ toFun := fun f => f.hom, invFun := CommRingCat.ofHom, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl } : (LR ⟶ A) ≃ (AddMonoidAlgebra ℤ ℤ →+* A)).trans <|
    (RingHom.equivIntAlgHom _ _).trans <| (AddMonoidAlgebra.lift ℤ A ℤ).symm.trans (unitsEquivHom A)
theorem homUnits_val (A : CommRingCat.{0}) (ψ : LR ⟶ A) :
    ((homUnits A ψ : Aˣ) : A) = ψ.hom (AddMonoidAlgebra.of ℤ ℤ (Multiplicative.ofAdd 1)) := by
  simp [homUnits, unitsEquivHom]
  rfl
theorem homUnits_nat {A B : CommRingCat.{0}} (ψ : LR ⟶ A) (h : A ⟶ B) :
    homUnits B (ψ ≫ h) = Units.map h.hom.toMonoidHom (homUnits A ψ) := by
  ext
  simp [homUnits_val]
abbrev P : Scheme.{0}ᵒᵖ ⥤ Type 1 := Scheme.Γ ⋙ unitsF ⋙ forget _
def repr : P.RepresentableBy (Spec LR) where
  homEquiv {X} := (ΓSpec.adjunction.homEquiv X (op LR)).symm.trans <|
    ({ toFun := fun φ => φ.unop, invFun := fun φ => φ.op, left_inv := fun _ => rfl, right_inv := fun _ => rfl } :
      (Scheme.Γ.rightOp.obj X ⟶ op LR) ≃ (LR ⟶ Γ(X, ⊤))).trans <| (homUnits _).trans <|
      Additive.ofMul.trans Equiv.ulift.symm
  homEquiv_comp {X X'} f g := by
    simp only [Equiv.trans_apply]
    rw [Adjunction.homEquiv_naturality_left_symm]
    exact congrArg (fun u => ULift.up (Additive.ofMul u)) (homUnits_nat _ (Scheme.Γ.map f.op))
end LateralTheory.E.LeafKumFieldPf.GmSecSurj


