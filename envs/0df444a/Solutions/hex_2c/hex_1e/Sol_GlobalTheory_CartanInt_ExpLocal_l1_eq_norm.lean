-- Prove2me | solution 1 for GlobalTheory.CartanInt.ExpLocal.l1_eq_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:00:28.714003+00:00
-- url     : https://prove2.me/submissions/ca781573-958b-476a-818b-14af4f4bde2c

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_ac.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpLogNearOne
import Theorems.hex_13.hex_d2.Thm_GlobalTheory_CompactDualExists_sum_norm_def


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory
open Filter Topology
open GlobalTheory GlobalTheory.CartanInt GlobalTheory.CartanInt.ExpLocal
attribute [local instance] GlobalTheory.CompactDualExists.sumNormedAddCommGroup
  GlobalTheory.CompactDualExists.sumNormedSpace
namespace GlobalTheory.CartanInt.ExpLocal
theorem _root_.solution {n : Type} [Fintype n] (A : Matrix n n ℂ) : l1 A = ‖A‖ :=
  (GlobalTheory.CompactDualExists.sum_norm_def A).symm
end GlobalTheory.CartanInt.ExpLocal
