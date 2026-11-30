-- Prove2me | Definitions.hex_f7.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_PullMonoPf
-- name    : Development_EtaleCohomology_EtaleSheaves_PullMonoPf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:46:09.266445+00:00
-- url     : https://prove2.me/theorems/f7cdab1b-2aac-5b64-8a58-3602011e7c6d
-- title:
--   Pull Mono Pf
-- statement:
--   Definitions and structural lemmas for Pull Mono Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PullMonoPf.lean

import Definitions.hex_d6.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LocalSlices_LocSliceOf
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
open CategoryTheory Limits AlgebraicGeometry Opposite
namespace LateralTheory.E.PullMonoPf
universe u
variable {X : Scheme.{0}} (V : Scheme.{0})
abbrev KK := CostructuredArrow (Over.forget X).op (op V)
def pt (c : KK (X := X) V) : ULift.{1} (V ⟶ X) := ⟨c.hom.unop ≫ c.left.unop.hom⟩
lemma pt_eq {c c' : KK (X := X) V} (g : c ⟶ c') : pt V c = pt V c' := by
  have h2 : (c.hom.unop : V ⟶ c.left.unop.left) = (c'.hom.unop : V ⟶ c'.left.unop.left) ≫ g.left.unop.left :=
    (congrArg Quiver.Hom.unop (CostructuredArrow.w g)).symm
  have h3 := congrArg (fun k => (c'.hom.unop : V ⟶ c'.left.unop.left) ≫ k) (Over.w g.left.unop)
  simp only at h3
  unfold pt; congr 1
  exact (congrArg (· ≫ c.left.unop.hom) h2).trans ((Category.assoc _ _ _).trans h3)
def P : KK (X := X) V ⥤ Discrete (ULift.{1} (V ⟶ X)) where
  obj c := ⟨pt V c⟩
  map g := Discrete.eqToHom (pt_eq V g)
def Iota : Discrete (ULift.{1} (V ⟶ X)) ⥤ KK (X := X) V :=
  Discrete.functor fun x => CostructuredArrow.mk (Y := op (Over.mk x.down)) (𝟙 (op V))
lemma sub (c : KK (X := X) V) (x) : Subsingleton (c ⟶ (Iota V).obj x) := by
  constructor
  intro a b
  apply CostructuredArrow.hom_ext
  apply Quiver.Hom.unop_inj
  apply Over.OverMorphism.ext
  have ha := congrArg Quiver.Hom.unop (CostructuredArrow.w a)
  have hb := congrArg Quiver.Hom.unop (CostructuredArrow.w b)
  exact ((Category.id_comp _).symm.trans ha).trans ((Category.id_comp _).symm.trans hb).symm
lemma pt_iota (x : Discrete (ULift.{1} (V ⟶ X))) : pt V ((Iota V).obj x) = x.as := by
  obtain ⟨⟨x⟩⟩ := x
  apply ULift.ext
  exact Category.id_comp x
def uH (c : KK (X := X) V) : c ⟶ (Iota V).obj ⟨pt V c⟩ :=
  CostructuredArrow.homMk
    (Over.homMk (U := Over.mk (pt V c).down) (V := c.left.unop) (c.hom.unop : V ⟶ c.left.unop.left) rfl).op
    (by apply Quiver.Hom.unop_inj; exact Category.id_comp _)
def adj : P V ⊣ Iota (X := X) V := Adjunction.mkOfHomEquiv
  { homEquiv := fun c x =>
      { toFun := fun e => uH V c ≫ (Iota V).map e
        invFun := fun g => Discrete.eqToHom ((pt_eq V g).trans (pt_iota V x))
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => (sub V c x).elim _ _ }
    homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
    homEquiv_naturality_right := fun {c} {_} {x'} _ _ => (sub V c x').elim _ _ }
instance : (Iota (X := X) V).Final := Functor.final_of_adjunction (adj V)
end LateralTheory.E.PullMonoPf


