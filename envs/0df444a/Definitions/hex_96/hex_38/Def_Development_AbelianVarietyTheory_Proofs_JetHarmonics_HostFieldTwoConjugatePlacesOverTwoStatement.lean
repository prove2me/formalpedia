-- Prove2me | Definitions.hex_96.hex_38.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HostFieldTwoConjugatePlacesOverTwoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_HostFieldTwoConjugatePlacesOverTwoStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T21:14:24.067734+00:00
-- url     : https://prove2.me/theorems/9638701b-dd70-5ce6-b6e6-3065d355628d
-- title:
--   Host Field Two Conjugate Places Over Two Statement
-- statement:
--   Definitions and structural lemmas for Host Field Two Conjugate Places Over Two Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HostFieldTwoConjugatePlacesOverTwoStatement.lean

import Mathlib
import Definitions.hex_dc.hex_ba.Def_Development_AutomorphicArithmetic_CMTraceForms_Places
import Definitions.hex_d4.hex_85.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SlopeTestRemainingChoices
import Definitions.hex_f0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HostFieldTwoConjugatePlacesOverTwo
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


