-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.stairPf.sec_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:32:20.815339+00:00
-- url     : https://prove2.me/submissions/d463d0df-a24d-415c-ad60-a4e30850f841

import Definitions.hex_20.hex_55.Def_Development_EtaleCohomology_TateTwists_acycPf
import Definitions.hex_fd.hex_a2.Def_Development_EtaleCohomology_TateTwists_TensorVanishing_TensZero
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.stairPf
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations.stairPf
theorem _root_.solution {C : Cx R} (a : ℤ) [C.IsStrictlyGE a] {s : ℤ} (hs : s < a) {U : Scheme.{0}}
    (x : Sec (C.X s) U) : x = 0 := by
  have hz := C.isZero_of_isStrictlyGE a s hs
  have := congrArg (fun f : C.X s ⟶ C.X s => (f.hom.app (op U)).hom x) (hz.eq_of_src (𝟙 _) 0)
  simpa using this
end LateralTheory.EtaleFoundations.stairPf
