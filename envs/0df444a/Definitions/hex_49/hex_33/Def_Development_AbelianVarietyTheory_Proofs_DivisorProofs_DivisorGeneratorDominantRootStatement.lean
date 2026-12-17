-- Prove2me | Definitions.hex_49.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorGeneratorDominantRootStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorGeneratorDominantRootStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:34:10.87879+00:00
-- url     : https://prove2.me/theorems/4933ac75-27c5-5368-b5d3-09f749383e49
-- title:
--   Divisor Generator Dominant Root Statement
-- statement:
--   Definitions and structural lemmas for Divisor Generator Dominant Root Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorGeneratorDominantRootStatement.lean

import Mathlib
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorGeneratorDominantRoot
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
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
open CategoryTheory AlgebraicGeometry ReciprocityTheory.AnForm.M GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam


