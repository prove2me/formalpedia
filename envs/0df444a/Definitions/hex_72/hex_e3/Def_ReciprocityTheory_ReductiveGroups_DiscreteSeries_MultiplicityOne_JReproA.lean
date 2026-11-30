-- Prove2me | Definitions.hex_72.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproA
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproA
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:47:09.294675+00:00
-- url     : https://prove2.me/theorems/72e3c067-c404-46c0-bdd0-778d7d0b202a
-- title:
--   JRepro A
-- statement:
--   Definitions and structural lemmas for JRepro A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproA.lean

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
section frob
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
end frob
section hpk
variable (k r : ℕ)
end hpk
def KH (k r : ℕ) : ℝ := gN (Hpk k r) ^ 2
open ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
section rep
variable {m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end rep
variable {k r : ℕ}
end ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula


