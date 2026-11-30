-- Prove2me | Definitions.hex_c1.hex_f5.Def_V7_Proofs_Stage7StrictRandomizedExpected_Expected
-- name    : V7_Proofs_Stage7StrictRandomizedExpected_Expected
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:27:26.130503+00:00
-- url     : https://prove2.me/theorems/c1f5b8f8-2dda-4533-b8d8-d0f3827c06cf
-- title:
--   Expected
-- statement:
--   Definitions and structural lemmas for Expected, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Expected.lean

import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
set_option autoImplicit true
open MeasureTheory
namespace V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
attribute [local instance] Classical.propDecidable
noncomputable def allHorizonDisplacementBound
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint) (eps : ℝ) :
    ℕ → Ω → ℝ
  | 0 => fun ω => max 0
      ((method ω).output 0 (causalTrace method x0 (strictAffineOracle eps x0) 0 ω) 0 - x0 0)
  | n + 1 => fun ω => max (allHorizonDisplacementBound method x0 eps n ω)
      (max
        (causalQuery method x0 ω n
          (causalTrace method x0 (strictAffineOracle eps x0) n ω) 0 - x0 0)
        ((method ω).output (n + 1)
          (causalTrace method x0 (strictAffineOracle eps x0) (n + 1) ω) 0 - x0 0))
end V7.Stage7StrictRandomizedExpected
namespace V7
open Stage6StrictDeterministic Stage7StrictRandomizedExpected
end V7


