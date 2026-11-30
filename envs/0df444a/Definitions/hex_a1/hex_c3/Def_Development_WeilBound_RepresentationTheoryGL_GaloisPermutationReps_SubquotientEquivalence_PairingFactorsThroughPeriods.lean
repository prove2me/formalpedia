-- Prove2me | Definitions.hex_a1.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_PairingFactorsThroughPeriods
-- name    : Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_PairingFactorsThroughPeriods
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T06:42:10.082851+00:00
-- url     : https://prove2.me/theorems/a1c3d67d-5705-4f27-b15d-9a5d1bc60e73
-- title:
--   Pairing Factors Through Periods
-- statement:
--   Definitions and structural lemmas for Pairing Factors Through Periods, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/SubquotientEquivalence/PairingFactorsThroughPeriods.lean

import Mathlib
import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
namespace PositivityTheory.Rg.DzCount
namespace PairingFactorsThroughPeriods
end PairingFactorsThroughPeriods
end PositivityTheory.Rg.DzCount
end


