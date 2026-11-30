-- Prove2me | Definitions.hex_9d.hex_7d.Def_SourceProof_7fe0c496f8e83f4eaf5b3755
-- name    : SourceProof_7fe0c496f8e83f4eaf5b3755
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T18:16:03.07134+00:00
-- url     : https://prove2.me/theorems/9d7dfc78-a748-5c36-90ed-d1c67015be30
-- title:
--   StochLean source theorem: StochLean.stieltjesContinuousPart_measure
-- statement:
--   The Stieltjes measure of the continuous part of a Stieltjes function is the point-diffuse part of its original measure.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Analysis/PathVariation/StieltjesContinuousPart.lean#L52-L54

import Definitions.hex_d9.hex_81.Def_StochLean_Analysis_PathVariation_StieltjesContinuousPart_F000
import Definitions.hex_77.hex_4a.Def_SourceProof_e6e3f4d2909fac9d9c334301

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # Continuous and jump parts of an increasing right-continuous path

Both parts start at zero and use the original Stieltjes measure. Continuity of
the diffuse part follows from the singleton/left-jump formula, including the
bottom endpoint. The original initial value remains a separate term.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped NNReal ENNReal

namespace StochLean

theorem _root_.Prove2MeSourceProof.h_7fe0c496f8e83f4eaf5b3755 (f : StieltjesFunction ℝ≥0) :
    (stieltjesContinuousPart f).measure = pointDiffusePart f.measure :=
  _root_.Prove2MeSourceProof.h_e6e3f4d2909fac9d9c334301 _ _
end StochLean


