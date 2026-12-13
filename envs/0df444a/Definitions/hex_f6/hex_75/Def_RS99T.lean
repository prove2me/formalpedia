-- Prove2me | Definitions.hex_f6.hex_75.Def_RS99T
-- name    : RS99T
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T13:36:39.3456+00:00
-- url     : https://prove2.me/theorems/f67543b8-dd69-52a5-b4cf-fc2543a3aa71
-- title:
--   RSBounds mobius003 port RS99T
-- statement:
--   Mechanical port of 0 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming. RS chain base: RS99T
-- source:
--   Garald1/RSBounds @  ::

import Mathlib
import Definitions.hex_69.hex_90.Def_M003A1
import Definitions.hex_85.hex_b8.Def_M003A2
import Definitions.hex_fd.hex_bb.Def_M003A3
import Definitions.hex_8b.hex_08.Def_M003A4
import Definitions.hex_f3.hex_14.Def_WSGH
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/

/-!
# `Target` with the input (L) discharged

(L) is `LambdaInputs.weightSumBound` and `LambdaInputs.ghBounds`, the kernel-checked von Mangoldt
computations of `RSBounds/LambdaInputsProof.lean`. What remains are (S), (P), (M), (m) and finite RH.
-/

namespace TernaryGoldbach.RSBounds.Moebius003

open Goals

/-- The note's theorem from (S), (P), (M), (m) and `FiniteRH 1894438.5122`. -/
theorem target_L : Schoenfeld1976.PsiThetaLog → Schoenfeld1976.PsiCert →
    MoebiusInputs.MertensSqrt → MoebiusInputs.SmallMoebiusSum →
    FiniteRH 1894438.5122 → RamareMoebius :=
  fun hS hP hM hm hRH =>
    target hS hP hM hm LambdaInputs.weightSumBound LambdaInputs.ghBounds hRH

end TernaryGoldbach.RSBounds.Moebius003

-- end RSBounds.Moebius003.TargetL


