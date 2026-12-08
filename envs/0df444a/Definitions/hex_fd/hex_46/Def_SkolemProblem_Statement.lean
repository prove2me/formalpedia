-- Prove2me | Definitions.hex_fd.hex_46.Def_SkolemProblem_Statement
-- name    : SkolemProblem_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:30.947965+00:00
-- url     : https://prove2.me/theorems/fd468b3c-ca22-5100-b10e-f1426c27833f
-- title:
--   Skolem problem effective statement
-- statement:
--   The conjunction of decidability, computable zero-set description, explicit bound and its computability, decidable positivity, and explicit periodicity of zeros for linear recurrences.
-- source:
--   alpo.ge/statements_only, SkolemProblem.lean:172

import Mathlib
import Definitions.hex_6c.hex_60.Def_SkolemProblem_Arithmetic_Roth_Subspace_SkolemDecidable_v2
import Definitions.hex_ab.hex_e3.Def_SkolemProblem_Arithmetic_Roth_Subspace_SkolemZeroSet_v2
import Definitions.hex_67.hex_13.Def_SkolemProblem_Arithmetic_Roth_Subspace_computable_skolemExplicit_v2
import Definitions.hex_a1.hex_a7.Def_SkolemProblem_Arithmetic_Roth_Subspace_positivityDecision_v2
import Definitions.hex_98.hex_ce.Def_SkolemProblem_Arithmetic_Roth_Subspace_positivity_explicit
import Definitions.hex_49.hex_eb.Def_SkolemProblem_Arithmetic_Roth_Subspace_skolemBound_explicit
import Definitions.hex_e6.hex_97.Def_SkolemProblem_Arithmetic_Roth_Subspace_skolemZerosPeriodic_explicit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemProblem

def Statement : Prop :=
  Arithmetic.Roth.Subspace.SkolemDecidable ∧
  Arithmetic.Roth.Subspace.SkolemZeroSet ∧
  Arithmetic.Roth.Subspace.skolemBound_explicit ∧
  Arithmetic.Roth.Subspace.computable_skolemExplicit ∧
  Arithmetic.Roth.Subspace.positivityDecision ∧
  Arithmetic.Roth.Subspace.skolemZerosPeriodic_explicit ∧
  Arithmetic.Roth.Subspace.positivity_explicit


