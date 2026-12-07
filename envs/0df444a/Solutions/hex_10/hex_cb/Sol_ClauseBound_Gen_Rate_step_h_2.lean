-- Prove2me | solution 2 for ClauseBound.Gen.Rate.step_h
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:38.778683+00:00
-- url     : https://prove2.me/submissions/366ba743-b429-493d-8a9c-a3d2e99e8f4a

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_7d.hex_97.Def_ClauseBound_Gen_RateAux
import Definitions.hex_84.hex_7c.Def_ClauseBound_Gen_PartA
import Definitions.hex_58.hex_0c.Def_ClauseBound_Gen_Rate
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Gen ClauseBound.Gen.Rate
open Groundwork PaddedDescent.F ClauseBound.Alg Levels.Gen
variable {P : PiecesF} {ρ : ℝ} {c x₀ : ℕ}
theorem solution (P : PiecesF) (x₀ l : ℕ) : (step P x₀ l).h = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
