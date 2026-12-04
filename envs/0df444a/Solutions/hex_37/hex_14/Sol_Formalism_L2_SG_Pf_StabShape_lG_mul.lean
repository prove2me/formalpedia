-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabShape.lG_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:36:24.12322+00:00
-- url     : https://prove2.me/submissions/7c0df3ed-ca36-4f23-802c-bd48ce1969d1

import Mathlib
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabLoc
import Definitions.hex_9a.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabMul
import Theorems.hex_bf.hex_46.Thm_Formalism_L2_SG_Pf_StabShape_cx_lG
import Theorems.hex_ac.hex_96.Thm_Formalism_L2_SG_Pf_StabShape_cy_lG
import Theorems.hex_cc.hex_f5.Thm_Formalism_L2_SG_Pf_StabShape_diag_inv_mul
import Theorems.hex_9b.hex_88.Thm_Formalism_L2_SG_Pf_StabShape_sandwich
import Theorems.hex_1e.hex_12.Thm_Formalism_L2_SG_Pf_StabShape_sgn_mul
import Theorems.hex_4c.hex_19.Thm_Formalism_L2_SG_Pf_StabShape_cx_mul
import Theorems.hex_6d.hex_cb.Thm_Formalism_L2_SG_Pf_StabShape_cy_mul
import Theorems.hex_a1.hex_38.Thm_Formalism_L2_SG_Pf_StabShape_eq_of_cxy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabShape
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
open Matrix
variable {E F K : Type*} [Field E] [Field F] [CommRing K] [Algebra F K] {r : ℕ}
namespace Formalism.L2.SG.Pf.StabShape
theorem _root_.solution (e : K ≃ₐ[F] F × F) (ι : E →+* K) (Dd : Fin (r + 1) → K) (hx : ∀ i, (e (Dd i)).1 ≠ 0)
    (hy : ∀ i, (e (Dd i)).2 ≠ 0) (a b a' b' : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    lG e ι Dd (a * a') (b' * b) = lG e ι Dd a b * lG e ι Dd a' b' := by
  apply eq_of_cxy e
  · rw [cx_mul, cx_lG, cx_lG, cx_lG, Matrix.map_mul, sandwich _ _ _ _ (diag_inv_mul _ hy)]
  · rw [cy_mul, cy_lG, cy_lG, cy_lG, sgn_mul, Matrix.map_mul, Matrix.transpose_mul,
      sandwich _ _ _ _ (diag_inv_mul _ hy)]
end Formalism.L2.SG.Pf.StabShape
