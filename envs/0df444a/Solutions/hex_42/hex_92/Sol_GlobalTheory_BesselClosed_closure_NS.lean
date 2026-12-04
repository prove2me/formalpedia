-- Prove2me | solution 1 for GlobalTheory.BesselClosed.closure_NS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:16:00.437485+00:00
-- url     : https://prove2.me/submissions/3593c84c-0113-493b-bc2c-1a329f92ceb6

import Mathlib
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Definitions.hex_6c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NEqAndIsClosed
import Theorems.hex_95.hex_fd.Thm_GlobalTheory_BesselClosed_mem_NS_iff
import Theorems.hex_2f.hex_bd.Thm_GlobalTheory_BesselClosed_closure_flag
import Theorems.hex_04.hex_5c.Thm_GlobalTheory_BesselCompare_closure_prop
import Theorems.hex_cd.hex_9a.Thm_GlobalTheory_BesselCompare_hA_coeff
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BesselClosed
open GlobalTheory.BesselCompare (mt_mul mt_one hA_coeff closure_prop spanA)
variable {D : D7}
variable {B : HSp D} {ρ : ℕ} {e : Fin ρ → B.V}
namespace GlobalTheory.BesselClosed
theorem _root_.solution : (Subgroup.closure (GlobalTheory.BesselCompare.NS B e) : Set (GA D B)) = GlobalTheory.BesselCompare.NS B e := by
  refine subset_antisymm (fun n hn => mem_NS_iff.2 ⟨closure_flag n hn, fun x hx => ?_⟩) Subgroup.subset_closure
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((closure_prop B e n hn).2 x hx)
  exact ⟨a, fun l hl => absurd l.2 (by omega), ha.symm⟩
end GlobalTheory.BesselClosed
