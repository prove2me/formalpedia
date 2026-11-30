-- Prove2me | solution 1 for Formalism.L2.G.Pend.colB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:21:42.965637+00:00
-- url     : https://prove2.me/submissions/9aa99cb3-2b78-4dfa-b8df-f4f97caa7d3a

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_6b.hex_0d.Thm_Formalism_L2_G_Pend_mul_catM
import Theorems.hex_3d.hex_55.Thm_Formalism_L2_G_Pend_det_catM_smul_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable {R : Type*} [CommRing R]
namespace Formalism.L2.G.Pend
theorem _root_.solution {n : ℕ} (l : ℕ) (hl : l ≤ n) (Y : Matrix (Fin n) (Fin n) R) (z : Fin n → ℕ → R) :
    Y.det ^ (n - 1) * (catM l Y z).det = Y.det ^ (n - l) * lastMinor l hl (mulC Y.adjugate z) := by
  have h := Matrix.det_adjugate Y
  rw [Fintype.card_fin] at h
  rw [← h, ← Matrix.det_mul, mul_catM, Matrix.adjugate_mul, det_catM_smul_one l hl]
end Formalism.L2.G.Pend
