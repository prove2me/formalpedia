-- Prove2me | Definitions.hex_4d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalBoundOnObjectsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalBoundOnObjectsStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T07:19:14.077496+00:00
-- url     : https://prove2.me/theorems/4d9e224b-20fa-5eda-9cf5-b54af5624d91
-- title:
--   Vertical Bound On Objects Statement
-- statement:
--   Definitions and structural lemmas for Vertical Bound On Objects Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalBoundOnObjectsStatement.lean

import Mathlib
import Definitions.hex_a3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalBoundOnObjects
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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


