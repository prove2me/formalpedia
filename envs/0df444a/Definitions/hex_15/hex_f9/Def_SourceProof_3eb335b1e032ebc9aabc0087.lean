-- Prove2me | Definitions.hex_15.hex_f9.Def_SourceProof_3eb335b1e032ebc9aabc0087
-- name    : SourceProof_3eb335b1e032ebc9aabc0087
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-24T22:07:23.880386+00:00
-- url     : https://prove2.me/theorems/15f99bdb-dbf8-4598-bf6a-cab6fc2be59a
-- title:
--   StochLean source theorem: ProbabilityTheory.IsCadlagPath.sub
-- statement:
--   The difference of two càdlàg paths is càdlàg.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/Process/Path/Subtraction.lean#L36-L42

import Definitions.hex_e8.hex_db.Def_StochLean_Probability_Process_Path_Cadlag_F001
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Monoid

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # Subtraction of cadlag and caglad paths -/

@[expose] public section

open MeasureTheory Filter

namespace ProbabilityTheory

variable {T Ω E : Type*} [LinearOrder T] [TopologicalSpace T]
  [TopologicalSpace E] [Sub E] [ContinuousSub E] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {X Y : T → Ω → E}

namespace IsCadlagPath
theorem _root_.Prove2MeSourceProof.h_3eb335b1e032ebc9aabc0087 [OrderBot T] {x y : T → E}
    (hx : IsCadlagPath x) (hy : IsCadlagPath y) : IsCadlagPath (x - y) := by
  refine ⟨fun t ↦ (hx.1 t).sub (hy.1 t), ?_⟩
  intro t ht
  obtain ⟨a, ha⟩ := hx.2 t ht
  obtain ⟨b, hb⟩ := hy.2 t ht
  exact ⟨a - b, ha.sub hb⟩
end IsCadlagPath

end ProbabilityTheory


