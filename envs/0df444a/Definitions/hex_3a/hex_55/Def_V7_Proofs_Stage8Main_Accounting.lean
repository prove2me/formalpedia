-- Prove2me | Definitions.hex_3a.hex_55.Def_V7_Proofs_Stage8Main_Accounting
-- name    : V7_Proofs_Stage8Main_Accounting
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:38:27.768362+00:00
-- url     : https://prove2.me/theorems/3a559386-ba96-43c0-bd9f-5fc3e937d1b4
-- title:
--   Accounting
-- statement:
--   Definitions and structural lemmas for Accounting, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Accounting.lean

import Definitions.hex_2d.hex_7b.Def_V7_Proofs_Stage8Main_History
import Theorems.hex_66.hex_64.Thm_V7_Stage2Resume_geometricTrialAmortization
import Theorems.hex_46.hex_d8.Thm_V7_geometricTrialAmortization

set_option autoImplicit true
namespace V7.Stage8Main
open scoped BigOperators
noncomputable def amortUniversal : ℝ := Classical.choose V7.geometricTrialAmortization
noncomputable def amortFor (p : ℝ) (hp : 1 < p) : ℝ :=
  Classical.choose ((Classical.choose_spec V7.geometricTrialAmortization).2 p hp)
noncomputable def selectedAmort (p : ℝ) (hp : 1 < p) : ℝ :=
  if p = 2 then amortUniversal else amortFor p hp
end V7.Stage8Main


