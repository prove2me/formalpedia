-- Prove2me | Definitions.hex_36.hex_d5.Def_SourceProof_798d59aac4a0874192da8eb2
-- name    : SourceProof_798d59aac4a0874192da8eb2
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T00:30:27.688803+00:00
-- url     : https://prove2.me/theorems/36d539b4-df92-4109-80f2-7e3c5ff896a4
-- title:
--   StochLean source theorem: StochLean.locallyBoundedVariationOn_sub
-- statement:
--   The difference of two normed-group-valued functions of locally bounded variation on a set has locally bounded variation on that set.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/ForMathlib/VariationAlgebra.lean#L56-L59

import Definitions.hex_27.hex_e5.Def_SourceProof_1d493e8fd45664a706227178

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # Arithmetic for the canonical bounded-variation predicate -/

@[expose] public section

open Set
open scoped ENNReal

namespace StochLean

variable {α E : Type*} [LinearOrder α] [NormedAddCommGroup E]

theorem _root_.Prove2MeSourceProof.h_798d59aac4a0874192da8eb2 {f g : α → E} {s : Set α}
    (hf : LocallyBoundedVariationOn f s) (hg : LocallyBoundedVariationOn g s) :
    LocallyBoundedVariationOn (fun t ↦ f t - g t) s :=
  fun a b ha hb ↦ _root_.Prove2MeSourceProof.h_1d493e8fd45664a706227178 (hf a b ha hb) (hg a b ha hb)
end StochLean


