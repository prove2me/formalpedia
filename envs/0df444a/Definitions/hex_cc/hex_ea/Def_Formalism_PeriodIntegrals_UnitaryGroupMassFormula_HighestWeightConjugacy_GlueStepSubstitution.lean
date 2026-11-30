-- Prove2me | Definitions.hex_cc.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStepSubstitution
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStepSubstitution
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T19:58:53.997795+00:00
-- url     : https://prove2.me/theorems/ccea19b7-cb02-55f8-8a8a-61778af6c12c
-- title:
--   Glue Step Substitution
-- statement:
--   Definitions and structural lemmas for Glue Step Substitution, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/GlueStepSubstitution.lean

import Definitions.hex_79.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_ChangeOfDens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP Matrix
namespace PI.UnitaryGroupMassFormula.HwConjInf
section
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
open Classical in

def subT (τ : L →+* ℂ) : Vars L n → MvPolynomial (Bool × Fin n × Fin n) ℂ := fun p =>
  if p.1 = τ then MvPolynomial.X (true, p.2.1, p.2.2)
  else if p.1 = ComplexEmbedding.conjugate τ then MvPolynomial.X (false, p.2.1, p.2.2)
  else MvPolynomial.C (if p.2.1 = p.2.2 then 1 else 0)
end
end PI.UnitaryGroupMassFormula.HwConjInf


