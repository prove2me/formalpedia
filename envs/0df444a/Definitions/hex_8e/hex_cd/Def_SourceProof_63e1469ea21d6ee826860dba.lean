-- Prove2me | Definitions.hex_8e.hex_cd.Def_SourceProof_63e1469ea21d6ee826860dba
-- name    : SourceProof_63e1469ea21d6ee826860dba
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T18:36:14.129798+00:00
-- url     : https://prove2.me/theorems/8ecd41cb-37e0-5abc-a68e-412d49e8fa7d
-- title:
--   StochLean source theorem: ProbabilityTheory.IsSemimartingale.sub
-- statement:
--   The difference of two real semimartingales is a semimartingale.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/Process/Semimartingale/Subtraction.lean#L44-L46

import Definitions.hex_ff.hex_62.Def_SourceProof_31d0de13ef1656df97c05a7d
import Definitions.hex_19.hex_a1.Def_SourceProof_98b90b63a7c20b2905dd0848
import Definitions.hex_86.hex_cd.Def_SourceProof_fafcf0b157c21d22977aee5c

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # Negation and subtraction of source semimartingales -/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ}

namespace IsSemimartingale
theorem _root_.Prove2MeSourceProof.h_63e1469ea21d6ee826860dba (hX : IsSemimartingale X F P) (hY : IsSemimartingale Y F P) :
    IsSemimartingale (X - Y) F P := by
  simpa only [sub_eq_add_neg] using (_root_.Prove2MeSourceProof.h_31d0de13ef1656df97c05a7d hX) (_root_.Prove2MeSourceProof.h_98b90b63a7c20b2905dd0848 hY)
end IsSemimartingale

end ProbabilityTheory


