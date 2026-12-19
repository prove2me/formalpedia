-- Prove2me | Definitions.hex_84.hex_ff.Def_YuQ9_Ell_EllR0637HessSpec
-- name    : YuQ9_Ell_EllR0637HessSpec
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T18:15:06.843842+00:00
-- url     : https://prove2.me/theorems/84ff3948-96c3-5b4f-9b7b-ceb18538d5b4
-- title:
--   Upstream lift: YuQ9.Ell.EllR0637HessSpec
-- statement:
--   Verbatim lift of the upstream file YuQ9.Ell.EllR0637HessSpec from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: the declarations of this module -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Mathlib
import Definitions.hex_44.hex_78.Def_YuQ9_Ell_EllHessEval


/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-! Pure-`Init` anchor spec & header certificate for `EllR0637Hess`. -/

namespace YuQ9.Ell

def EllR0637Hess_spec : EllSpecQ where
  r := (637, 1000)
  r_ell0 := (659, 1000)
  r_ell1 := (1569, 2000)
  r_sb := (882685, 1048576)
  c_ell := (17, 20)
  a_u := (9, 4)
  a_v := (2, 5)
  d_ell := (1, 10)
  eps := (1, 20000)

def EllR0637Hess_R0 : QPair := (12, 1)
def EllR0637Hess_U0 : QPair := (8, 1)
def EllR0637Hess_V0 : QPair := (19, 1)

theorem EllR0637Hess_header_ok :
    checkEllHessHeader EllR0637Hess_spec EllR0637Hess_R0 EllR0637Hess_U0 EllR0637Hess_V0 = true := by
  decide +kernel

end YuQ9.Ell


