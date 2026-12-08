-- Prove2me | solution 3 for DiscreteGroups.sglob.LConv.val_tv_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:53:08.646483+00:00
-- url     : https://prove2.me/submissions/78a05a3d-6f67-43c3-9e83-cb40dca5ce6f

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_44.hex_95.Def_GroundTheory_LocalFields_Uniqueness
import Definitions.hex_e1.hex_ac.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvBigA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Filter Topology
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] {m : ℕ}
theorem solution {n : ℕ} (i j : Fin n) (h : i ≠ j) (c : k) :
    (((tv i j h c)⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) = Matrix.transvection i j (-c) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Matrix.transvection; first | rfl | simp_all | ring | omega | grind | aesop)
