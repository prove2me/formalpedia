-- Prove2me | solution 1 for LateralTheory.E.SheafPushoutSquare.pushout_elem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:51:49.792513+00:00
-- url     : https://prove2.me/submissions/be42906d-8ce4-4095-a9c2-53e11506439a

import Definitions.hex_60.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LeafSqPf
import Definitions.hex_5d.hex_b5.Def_Development_EtaleCohomology_EtaleSheaves_SheafPushoutSquare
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcPf LateralTheory.E.LeafSqPf
open LateralTheory LateralTheory.E LateralTheory.E.SheafPushoutSquare
namespace LateralTheory.E.SheafPushoutSquare
theorem _root_.solution {R : Type} [CommRing R] {MA MB MC : PMod R} (a : MA ⟶ MB) (b : MA ⟶ MC) (T : Scheme.{0}ᵒᵖ)
    (z : (pushout a b).obj T) : ∃ (x : MB.obj T) (y : MC.obj T),
      ((pushout.inl a b).app T).hom x + ((pushout.inr a b).app T).hom y = z := by
  have hpo : IsPushout (a.app T) (b.app T) ((pushout.inl a b).app T) ((pushout.inr a b).app T) :=
    (IsPushout.of_hasPushout a b).map ((evaluation _ _).obj T)
  let P : Submodule (ULift.{1} R) ((pushout a b).obj T) :=
    LinearMap.range (((pushout.inl a b).app T).hom.coprod ((pushout.inr a b).app T).hom)
  let π : (pushout a b).obj T ⟶ ModuleCat.of _ (((pushout a b).obj T) ⧸ P) := ModuleCat.ofHom P.mkQ
  have h0 : π = 0 := by
    apply hpo.hom_ext
    · ext x
      exact (Submodule.Quotient.mk_eq_zero P).2 ⟨(x, 0), by simp <;> rfl⟩
    · ext y
      exact (Submodule.Quotient.mk_eq_zero P).2 ⟨(0, y), by simp <;> rfl⟩
  have hz : P.mkQ z = 0 := congrArg (fun f => f.hom z) h0
  obtain ⟨⟨x, y⟩, hxy⟩ := (Submodule.Quotient.mk_eq_zero P).1 hz
  exact ⟨x, y, by simpa using hxy⟩
end LateralTheory.E.SheafPushoutSquare
