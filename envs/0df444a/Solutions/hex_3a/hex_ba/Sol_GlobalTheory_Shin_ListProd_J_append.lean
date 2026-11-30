-- Prove2me | solution 1 for GlobalTheory.Shin.ListProd.J_append
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:02:29.660535+00:00
-- url     : https://prove2.me/submissions/3ff914fc-3a7c-41e9-ac3a-8df0a83c4433

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_5a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssocStatement
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_fc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLCommStatement
import Definitions.hex_4f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLOneLeftRightUnitStatement
import Definitions.hex_8c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraProductCuspidalGLListProperties
import Theorems.hex_ca.hex_7d.Thm_P2M_GlobalTheory_Shin_ListProd_deg_cons__f35e280277c5
import Theorems.hex_14.hex_fa.Thm_P2M_GlobalTheory_Shin_ListProd_deg_append__e4a2ec18e16e
import Theorems.hex_2c.hex_7d.Thm_GlobalTheory_Shin_ListProd_hc_congr_right
import Theorems.hex_68.hex_dd.Thm_GlobalTheory_Shin_ListProd_hc_congr_left
import Theorems.hex_f0.hex_27.Thm_GlobalTheory_Shin_ListProd_isCl_cusp
import Theorems.hex_01.hex_7e.Thm_GlobalTheory_Shin_ListProd_isCl_J
import Theorems.hex_eb.hex_c0.Thm_GlobalTheory_Shin_J_cons
import Theorems.hex_9b.hex_1c.Thm_GlobalTheory_Shin_J_nil
import Theorems.hex_84.hex_8c.Thm_GlobalTheory_T_harishChandraInductionGL_assoc
import Theorems.hex_9a.hex_c1.Thm_GlobalTheory_T_harishChandraInductionGL_one_left_right_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.ListProd
variable {F : Type} [Field F]
variable [Finite F]
namespace GlobalTheory.Shin.ListProd
theorem _root_.solution (θ : AlgebraicClosure F →* ℂ) (L L' : List (ℕ × ℕ)) (n : ℕ) (hn : n = deg L + deg L') :
    J θ (L ++ L') n = hc (deg L) (deg L') (J θ L (deg L)) (J θ L' (deg L')) n := by
  induction L generalizing n with
  | nil =>

    have h0 : deg ([] : List (ℕ × ℕ)) = 0 := rfl
    have hn' : n = deg L' := by rw [hn, h0, Nat.zero_add]
    subst hn'
    change J θ L' (deg L') = hc 0 (deg L') (J θ [] 0) (J θ L' (deg L')) (deg L')
    rw [J_nil]
    exact ((GlobalTheory.T.harishChandraInductionGL_one_left_right_unit F (deg L') (J θ L' (deg L')) (isCl_J θ L' _)).1).symm
  | cons p L ih =>

    rw [List.cons_append, J_cons, ih (deg (L ++ L')) (deg_append' L L'), J_cons]
    refine (hc_congr_right p.1 _ _ (deg_append' L L') (cusp θ p.1 p.2)
      (fun m => hc (deg L) (deg L') (J θ L (deg L)) (J θ L' (deg L')) m) n).trans ?_
    refine Eq.trans ?_ (hc_congr_left _ _ (deg L') (deg_cons' p L).symm
      (fun m => hc p.1 (deg L) (cusp θ p.1 p.2) (J θ L (deg L)) m) (J θ L' (deg L')) n)
    have hn' : n = p.1 + deg L + deg L' := by rw [hn, deg_cons']
    exact (GlobalTheory.T.harishChandraInductionGL_assoc F p.1 (deg L) (deg L') n (cusp θ p.1 p.2) (J θ L (deg L)) (J θ L' (deg L'))
      (isCl_cusp θ _ _) (isCl_J θ L _) (isCl_J θ L' _) hn').symm
end GlobalTheory.Shin.ListProd
