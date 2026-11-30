-- Prove2me | solution 1 for VariableBound.StepParity.allEven_eq_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T16:25:22.986688+00:00
-- url     : https://prove2.me/submissions/7dda1a3d-9825-4964-a3ef-6324b59fdc3c

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_8e.hex_43.Def_AppVariablesStatement
import Definitions.hex_a3.hex_0f.Def_ClauseBound_ParityChecks_StepOne
import Definitions.hex_a3.hex_0f.Def_ClauseBound_ParityChecks_StepOne
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.List.GetD
import Definitions.hex_dd.hex_d7.Def_VariableBound_StepParity
import Theorems.hex_c8.hex_00.Thm_VariableBound_StepParity_allEven_eq_fin

set_option autoImplicit false
section
section
open VariableBound VariableBound.StepParity
open Finset ParityChecks AppVariables
variable {X E : Type} [DecidableEq E]
namespace VariableBound.StepParity
theorem _root_.solution (V : X → Finset E) (L : List (Finset E)) (ξ : X) : allEven V L ξ = ∏ j ∈ range L.length, ev #(L.getD j ∅ ∩ V ξ) := by
  rw [allEven_eq_fin, prod_range fun j => ev #(L.getD j ∅ ∩ V ξ)]
end VariableBound.StepParity
