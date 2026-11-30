-- Prove2me | Definitions.hex_83.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReductionTrivialOnWildInertiaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReductionTrivialOnWildInertiaStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:19:45.830432+00:00
-- url     : https://prove2.me/theorems/83e00154-5df9-5af2-930e-fab5b74563f5
-- title:
--   Reduction Trivial On Wild Inertia Statement
-- statement:
--   Definitions and structural lemmas for Reduction Trivial On Wild Inertia Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ReductionTrivialOnWildInertiaStatement.lean

import Mathlib
import Definitions.hex_54.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReductionTrivialOnWildInertia
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain


