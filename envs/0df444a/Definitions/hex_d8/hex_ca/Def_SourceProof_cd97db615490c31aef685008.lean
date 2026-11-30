-- Prove2me | Definitions.hex_d8.hex_ca.Def_SourceProof_cd97db615490c31aef685008
-- name    : SourceProof_cd97db615490c31aef685008
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T14:34:23.663533+00:00
-- url     : https://prove2.me/theorems/d8ca867f-98e4-569b-91c6-e1edd356e7e9
-- title:
--   StochLean source theorem: measurable_rightGrid
-- statement:
--   Each right-grid approximation map is measurable.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/Process/Measurability/Progressive.lean#L37-L39

import Definitions.hex_c8.hex_66.Def_StochLean_Probability_Process_Measurability_Progressive_F000

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-!
# Progressive measurability from right-continuous paths

For nonnegative real time, a strongly adapted process with right-continuous trajectories is
strongly progressive. The proof uses measurable countable-range right-grid approximations; it
does not strengthen right continuity to continuity.
-/

@[expose] public section

open NNReal TopologicalSpace
open scoped Topology

theorem _root_.Prove2MeSourceProof.h_cd97db615490c31aef685008 (n : ℕ) : Measurable (rightGrid n) := by
  unfold rightGrid
  fun_prop
namespace MeasureTheory

namespace StronglyAdapted

end StronglyAdapted

end MeasureTheory


