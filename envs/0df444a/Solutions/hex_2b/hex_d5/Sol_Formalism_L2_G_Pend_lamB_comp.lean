-- Prove2me | solution 1 for Formalism.L2.G.Pend.lamB_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:22:48.743577+00:00
-- url     : https://prove2.me/submissions/69b8f78e-30fb-4a8f-938b-3158a9979a85

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Theorems.hex_56.hex_1b.Thm_Formalism_L2_G_Pend_lamB_dMat
import Theorems.hex_a0.hex_67.Thm_Formalism_L2_G_Pend_cf_mul_cf_inv
import Theorems.hex_28.hex_dc.Thm_Formalism_L2_G_Pend_map_cD_lamB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
  (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))
namespace Formalism.L2.G.Pend
theorem _root_.solution (P : DA X Kc j) : lamB X Kc j B (lamB X Kc j (fun v => (B v)⁻¹) P) = P := by
  have h : (lamB X Kc j B).comp (lamB X Kc j fun v => (B v)⁻¹) = AlgHom.id _ _ := by
    refine MvPolynomial.algHom_ext fun y => ?_
    obtain ⟨v, s, a, b⟩ := y
    have h1 : ((dMat X Kc j v s).map (lamB X Kc j fun v => (B v)⁻¹)).map (lamB X Kc j B) = dMat X Kc j v s := by
      rw [lamB_dMat, Matrix.map_mul, map_cD_lamB, lamB_dMat, ← Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.transpose_mul,
        cf_mul_cf_inv, Matrix.transpose_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
    exact congrFun (congrFun h1 a) b
  exact congrArg (fun φ => φ P) h
end Formalism.L2.G.Pend
