-- Prove2me | Definitions.hex_95.hex_ea.Def_SkolemPositivity_Arithmetic_Roth_Positivity_simpleListDominant
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_simpleListDominant
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:04.637749+00:00
-- url     : https://prove2.me/theorems/95ead32c-48c0-5294-bb05-cad6e805cb3e
-- title:
--   Simple recurrences have simple dominant roots
-- statement:
--   A statement that every simple list recurrence is a valid recurrence whose classes all have dominant degree zero.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:185

import Mathlib
import Definitions.hex_cd.hex_f1.Def_Common_Arithmetic_Roth_Subspace_IsSimpleList
import Definitions.hex_4f.hex_93.Def_Common_Arithmetic_Roth_Subspace_listRecurrence
import Definitions.hex_24.hex_5b.Def_SkolemPositivity_Arithmetic_Roth_Positivity_ClassesSatisfy
import Definitions.hex_1b.hex_b1.Def_SkolemPositivity_Arithmetic_Roth_Positivity_IsRecList
import Definitions.hex_97.hex_ae.Def_SkolemPositivity_Arithmetic_Roth_Positivity_dominantDegree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Positivity
open Arithmetic.Roth.Subspace Polynomial

def simpleListDominant : Prop :=
    ∀ a init : List ℤ, Common.Arithmetic.Roth.Subspace.IsSimpleList a init → IsRecList a init ∧
      ClassesSatisfy (fun _ β Q => dominantDegree β Q = 0) a.length (Common.Arithmetic.Roth.Subspace.listRecurrence a init)


