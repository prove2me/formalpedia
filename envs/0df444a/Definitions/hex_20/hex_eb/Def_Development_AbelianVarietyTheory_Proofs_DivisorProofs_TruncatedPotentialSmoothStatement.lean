-- Prove2me | Definitions.hex_20.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialSmoothStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialSmoothStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:28:49.477746+00:00
-- url     : https://prove2.me/theorems/20eb90f2-190f-580f-b1e4-a927a04b5f96
-- title:
--   Truncated Potential Smooth Statement
-- statement:
--   Definitions and structural lemmas for Truncated Potential Smooth Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TruncatedPotentialSmoothStatement.lean

import Mathlib
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialSmooth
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


