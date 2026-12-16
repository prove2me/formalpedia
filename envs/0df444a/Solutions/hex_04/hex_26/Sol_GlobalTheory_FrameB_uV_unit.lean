-- Prove2me | solution 1 for GlobalTheory.FrameB.uV_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:23:43.849481+00:00
-- url     : https://prove2.me/submissions/50897b24-5b6f-439a-865b-d1547b3c9ed7

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Theorems.hex_77.hex_72.Thm_GlobalTheory_FrameB_mk_det_ne
import Theorems.hex_23.hex_04.Thm_GlobalTheory_FrameB_mAt_inv
import Theorems.hex_7e.hex_dc.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_fd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Finset
noncomputable section
open GlobalTheory GlobalTheory.FrameB
open Formalism.L2.KerInert.SecondKernelHermitian
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {D : Formalism.BasicNotions.D7} (Kc : Type) [Field Kc] [Algebra (Formalism.MainNotions.FormalGroupSystem.K0 p) Kc] [Algebra X.G.Kf Kc]
  (fd : Formalism.L2.PairingIndexBounds.F.FData X D) (c : Kc) (j : ℕ) (La' : X.Lt (j + 1))
variable {Kc fd c j La'} (hF : ∀ v, IsUnit (fd.frM (j + 1) La' v).det) (hc : c ≠ 0)
include hF
include hc
namespace GlobalTheory.FrameB
theorem _root_.solution (v : X.Pl) (s : Fin (X.G.P.n' v)) : IsUnit (uV Kc fd c j La' v s).det := by
  refine isUnit_iff_ne_zero.2 ?_
  unfold uV
  split_ifs
  · rw [Matrix.det_smul, Matrix.det_transpose, mAt_inv hF, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (pow_ne_zero _ hc) (inv_ne_zero (mk_det_ne hF v s))
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc) (mk_det_ne hF v s)
end GlobalTheory.FrameB
