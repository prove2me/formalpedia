-- Prove2me | solution 2 for MarkovProcess.DenseTimeHistory.historyEquiv_snd_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:56.56992+00:00
-- url     : https://prove2.me/submissions/fc73165d-8888-4b62-b79d-35fff4ba5f45

import Definitions.hex_d3.hex_cf.Def_MarkovProcess_V3H_Time_DenseTimeHistory_28830881
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Finite dense-time histories

This file provides measurable coordinate equivalences for histories indexed by an initial
segment of the natural numbers. It makes no probability-law, kernel, or stochastic-process claim.
-/

namespace MarkovProcess



namespace DenseTimeHistory

variable {α : Type*} [MeasurableSpace α]



























end DenseTimeHistory

end MarkovProcess


open MarkovProcess
open MarkovProcess.DenseTimeHistory
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Finite dense-time histories

This file provides measurable coordinate equivalences for histories indexed by an initial
segment of the natural numbers. It makes no probability-law, kernel, or stochastic-process claim.
-/





variable {α : Type*} [MeasurableSpace α]











open MarkovProcess.DenseTimeHistory in
@[simp]
theorem solution (n : ℕ) (history : DenseTimeHistory α n) (i : Fin n) :
    (historyEquiv n history).2 i = history ⟨i.succ, i.isLt⟩ := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
