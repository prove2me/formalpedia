-- Prove2me | Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGreenPotentialWeightStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGreenPotentialWeightStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:29:35.275561+00:00
-- url     : https://prove2.me/theorems/5a9a6997-5017-5815-8b87-1ab357d8424b
-- title:
--   Smooth Green Potential Weight Statement
-- statement:
--   Definitions and structural lemmas for Smooth Green Potential Weight Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothGreenPotentialWeightStatement.lean

import Mathlib
import Definitions.hex_14.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGreenPotentialWeight
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical


