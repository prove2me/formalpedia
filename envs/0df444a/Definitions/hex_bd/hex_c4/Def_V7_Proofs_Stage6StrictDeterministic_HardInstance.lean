-- Prove2me | Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
-- name    : V7_Proofs_Stage6StrictDeterministic_HardInstance
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:17:31.971206+00:00
-- url     : https://prove2.me/theorems/bdc4ff6e-648f-4cbe-bddf-d98a9cfbe585
-- title:
--   Hard Instance
-- statement:
--   Definitions and structural lemmas for Hard Instance, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/HardInstance.lean

import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
set_option autoImplicit true
namespace V7.Stage6StrictDeterministic
noncomputable def hardOracle (eps : ℝ) (x0 : StrictPoint) (H : ℝ) : PairOracle 1 :=
  { value := strictHardFamily eps x0 H
    gradient := strictHardDerivative eps x0 H }
def hardMinimizer (x0 : StrictPoint) (H : ℝ) : StrictPoint :=
  fun _ ↦ x0 0 + 2 * H
noncomputable def scalarPairingCLM (a : ℝ) : StrictPoint →L[ℝ] ℝ :=
  (ContinuousLinearMap.toSpanSingleton ℝ a).comp
    (ContinuousLinearMap.proj 0 : StrictPoint →L[ℝ] ℝ)
end V7.Stage6StrictDeterministic


