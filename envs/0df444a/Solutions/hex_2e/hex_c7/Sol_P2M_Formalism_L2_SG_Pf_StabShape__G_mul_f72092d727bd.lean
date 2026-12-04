-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_StabShape__G_mul_f72092d727bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:59:35.763553+00:00
-- url     : https://prove2.me/submissions/79d792b9-4870-4b92-9b1c-0f2d2bb429e6

import Mathlib
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabLoc
import Definitions.hex_9a.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabMul
import Theorems.hex_3f.hex_a6.Thm_P2M_Formalism_L2_SG_Pf_StabShape_cx__G_8b2927fe6b37
import Theorems.hex_b7.hex_31.Thm_P2M_Formalism_L2_SG_Pf_StabShape_cy__G_5b6690de8339
import Theorems.hex_76.hex_e2.Thm_Formalism_L2_SG_Pf_StabShape_diag_mul_inv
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
    ρG e ι Dd (a * a') (b' * b) = ρG e ι Dd a' b' * ρG e ι Dd a b := by
  apply eq_of_cxy e
  · rw [cx_mul, cx_ρG, cx_ρG, cx_ρG, sgn_mul, Matrix.map_mul, sandwich _ _ _ _ (diag_mul_inv _ hx)]
  · rw [cy_mul, cy_ρG, cy_ρG, cy_ρG, Matrix.map_mul, Matrix.transpose_mul,
      sandwich _ _ _ _ (diag_mul_inv _ hx)]
end Formalism.L2.SG.Pf.StabShape
