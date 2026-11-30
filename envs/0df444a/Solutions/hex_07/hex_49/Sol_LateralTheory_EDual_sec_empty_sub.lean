-- Prove2me | solution 1 for LateralTheory.EDual.sec_empty_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:50:51.942997+00:00
-- url     : https://prove2.me/submissions/31b4acfc-f943-4a4b-a54c-a3568688fca6

import Definitions.hex_c7.hex_48.Def_Development_EtaleCohomology_EtaleDuality_PointClasses
import Definitions.hex_ee.hex_50.Def_Development_EtaleCohomology_EtaleDuality_TASCohSplitPfEmpty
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Opposite CochainComplex.HomComplex
open LateralTheory LateralTheory.EDual
namespace LateralTheory.EDual
theorem _root_.solution {R : Type} [CommRing R] (G : Shv R) (U : Scheme.{0}) [IsEmpty U] :
    Subsingleton (G.obj.obj (op U)) := by
  have hS := (G.property (ModuleCat.of (ULift.{1} R) (ULift.{1} R))) (⊥ : Sieve U)
    (Scheme.bot_mem_grothendieckTopology U)
  refine ⟨fun x y => ?_⟩
  have e := hS.isSeparatedFor (fun _ _ h => h.elim) (ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ x))
    (ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ y)) (fun _ _ h => h.elim) (fun _ _ h => h.elim)
  have := congrArg (fun φ => φ.hom (1 : ULift.{1} R)) e
  simpa using this
end LateralTheory.EDual
