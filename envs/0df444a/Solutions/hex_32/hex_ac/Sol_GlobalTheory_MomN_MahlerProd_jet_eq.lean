-- Prove2me | solution 1 for GlobalTheory.MomN.MahlerProd.jet_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:03:40.714455+00:00
-- url     : https://prove2.me/submissions/fc01f083-202a-4924-bb68-08782d1ff646

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.MahlerProd
open GlobalTheory.MomN
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.MomN.MahlerProd
theorem _root_.solution {κ : Type} (v : κ → V) {f : V → ℂ} (hf : ContDiff ℂ ∞ f) :
    ∀ (L : List κ) (x : V), iteratedFDeriv ℂ L.length f x (fun i => v (L.get i)) = ddl v L f x
  | [], x => by simp [ddl]
  | a :: L, x => by
    have hd : DifferentiableAt ℂ (iteratedFDeriv ℂ L.length f) x :=
      hf.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top _) x
    have h : (fun y => iteratedFDeriv ℂ L.length f y (fun i => v (L.get i))) = ddl v L f :=
      funext fun y => solution v hf L y
    show iteratedFDeriv ℂ (L.length + 1) f x _ = _
    rw [iteratedFDeriv_succ_apply_left]
    rw [← fderiv_continuousMultilinear_apply_const_apply hd]
    show fderiv ℂ (fun y => iteratedFDeriv ℂ L.length f y (fun i => v (L.get i))) x (v a) = _
    rw [h]
    rfl
end GlobalTheory.MomN.MahlerProd
