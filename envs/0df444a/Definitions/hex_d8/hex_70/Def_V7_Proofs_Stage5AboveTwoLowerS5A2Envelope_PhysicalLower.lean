-- Prove2me | Definitions.hex_d8.hex_70.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_PhysicalLower
-- name    : V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_PhysicalLower
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T16:08:54.475454+00:00
-- url     : https://prove2.me/theorems/d870a09a-e9b3-41b1-bf9b-0f6f594ad55f
-- title:
--   Physical Lower
-- statement:
--   Definitions and structural lemmas for Physical Lower, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/PhysicalLower.lean

import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
set_option autoImplicit true
namespace V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
def horizonCoordinates (d T : ℕ) (hTd : T ≤ d) : Finset (Fin d) :=
  (Finset.univ : Finset (Fin T)).image (Fin.castLEEmb hTd)
noncomputable def resistingSign (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1
end V7.Stage5AboveTwoLowerS5A2Envelope


