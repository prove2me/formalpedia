-- Prove2me | Definitions.hex_c8.hex_d8.Def_V7_Proofs_Stage5AboveTwoLowerS5F_ObjectiveData
-- name    : V7_Proofs_Stage5AboveTwoLowerS5F_ObjectiveData
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T18:32:01.215896+00:00
-- url     : https://prove2.me/theorems/c8d87b83-448e-47ce-963d-afe259794396
-- title:
--   Objective Data
-- statement:
--   Definitions and structural lemmas for Objective Data, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/ObjectiveData.lean

import Definitions.hex_e6.hex_fd.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletionData
set_option autoImplicit true
namespace V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLowerS5A2Envelope
noncomputable def unitDelta (p : ℝ) (T : ℕ) : ℝ := (T : ℝ) ^ (-1 / p)
noncomputable def unitDeltaStep (p : ℝ) (T : ℕ) : ℝ := unitDelta p T / (2 * T)
noncomputable def unitChi (p : ℝ) (T : ℕ) : ℝ := unitDeltaStep p T / 2
noncomputable def unitParameters (p : ℝ) (d T : ℕ)
    (algorithm : DeterministicExactPairAlgorithm d) (hT : 1 ≤ T) (hTd : T ≤ d) :
    PrefixParameters p d T :=
  { algorithm := algorithm
    kernel := repairKernel p d
    delta := unitDeltaStep p T
    chi := unitChi p T
    beta := unitChi p T / repairMpd p d
    T_pos := hT
    T_le_d := hTd }
noncomputable def unitCompletionData (p : ℝ) (d T : ℕ)
    (algorithm : DeterministicExactPairAlgorithm d) (hT : 1 ≤ T) (hTd : T ≤ d) :
    LowerCompletionData p d T :=
  completionData (unitParameters p d T algorithm hT hTd) (unitDelta p T)
noncomputable def unitObjectiveData (p : ℝ) (d T : ℕ)
    (algorithm : DeterministicExactPairAlgorithm d) (hT : 1 ≤ T) (hTd : T ≤ d) :
    LowerObjectiveData p d T :=
  { toLowerCompletionData := unitCompletionData p d T algorithm hT hTd }
end V7.Stage5AboveTwoLowerS5F


