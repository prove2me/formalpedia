-- Prove2me | Definitions.hex_ae.hex_9d.Def_V7_Proofs_Stage7StrictRandomizedExpected_Displacement
-- name    : V7_Proofs_Stage7StrictRandomizedExpected_Displacement
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:24:24.025899+00:00
-- url     : https://prove2.me/theorems/ae9d3c86-c608-4cf3-834a-dd60577bff9b
-- title:
--   Displacement
-- statement:
--   Definitions and structural lemmas for Displacement, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Displacement.lean

import Definitions.hex_73.hex_9c.Def_V7_Proofs_Stage7StrictRandomizedExpected_MeasurableTrace
set_option autoImplicit true
open MeasureTheory Filter
namespace V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
noncomputable def finiteDisplacementBound
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (oracle : PairOracle 1) (N : ℕ) (ω : Ω) : ℝ :=
  max (traceDisplacementBound x0 (causalTrace method x0 oracle N ω))
    ((method ω).output N (causalTrace method x0 oracle N ω) 0 - x0 0)
end V7.Stage7StrictRandomizedExpected


