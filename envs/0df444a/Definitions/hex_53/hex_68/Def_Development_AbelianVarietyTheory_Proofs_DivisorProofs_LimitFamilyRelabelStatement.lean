-- Prove2me | Definitions.hex_53.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyRelabelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyRelabelStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T07:14:03.56561+00:00
-- url     : https://prove2.me/theorems/5368605a-382a-51a6-b708-c33c449e536e
-- title:
--   Limit Family Relabel Statement
-- statement:
--   Definitions and structural lemmas for Limit Family Relabel Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LimitFamilyRelabelStatement.lean

import Mathlib
import Definitions.hex_4c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyRelabel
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


