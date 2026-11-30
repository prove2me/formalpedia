-- Prove2me | Definitions.hex_08.hex_4c.Def_V7_Proofs_Stage6StrictDeterministic_AffineTrace
-- name    : V7_Proofs_Stage6StrictDeterministic_AffineTrace
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:13:02.40138+00:00
-- url     : https://prove2.me/theorems/084cc6a3-46ef-533c-9b22-17907ceb513b
-- title:
--   Affine Trace
-- statement:
--   Definitions and structural lemmas for Affine Trace, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/AffineTrace.lean

import Definitions.hex_a8.hex_62.Def_V7_StrictStatements
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


set_option autoImplicit true
namespace V7.Stage6StrictDeterministic
def causalQuery (method : StrictLocalMethod) (t : ℕ)
    (trace : StrictTranscript) : StrictPoint :=
  if t = 0 then method.x0 else method.nextQuery trace
noncomputable def affineTrace (method : StrictLocalMethod) (eps : ℝ) :
    ℕ → StrictTranscript
  | 0 => []
  | n + 1 =>
      let trace := affineTrace method eps n
      trace ++ [(strictAffineOracle eps method.x0).observe
        (causalQuery method n trace)]
@[simp] theorem affineTrace_zero (method : StrictLocalMethod) (eps : ℝ) :
    affineTrace method eps 0 = [] := rfl
theorem affineTrace_succ (method : StrictLocalMethod) (eps : ℝ) (n : ℕ) :
    affineTrace method eps (n + 1) =
      affineTrace method eps n ++
        [(strictAffineOracle eps method.x0).observe
          (causalQuery method n (affineTrace method eps n))] := rfl
@[simp] theorem affineTrace_length (method : StrictLocalMethod) (eps : ℝ) (n : ℕ) :
    (affineTrace method eps n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [affineTrace_succ, ih]
end V7.Stage6StrictDeterministic


