-- Prove2me | Definitions.hex_a9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RunDepthDataLawsAndFiniteLocalDepthStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_RunDepthDataLawsAndFiniteLocalDepthStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:44:29.258907+00:00
-- url     : https://prove2.me/theorems/a93acbc4-bf5a-5648-a528-55b9066afab6
-- title:
--   Run Depth Data Laws And Finite Local Depth Statement
-- statement:
--   Definitions and structural lemmas for Run Depth Data Laws And Finite Local Depth Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RunDepthDataLawsAndFiniteLocalDepthStatement.lean

import Mathlib
import Definitions.hex_f9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RunDepthDataLawsAndFiniteLocalDepth
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF (AvFSt HTFSt UpFSt)
open GlobalTheory.RunDepth GlobalTheory.CharDepth


