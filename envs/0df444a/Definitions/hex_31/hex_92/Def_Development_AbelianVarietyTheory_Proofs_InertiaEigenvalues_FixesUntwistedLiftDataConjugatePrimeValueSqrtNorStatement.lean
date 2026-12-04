-- Prove2me | Definitions.hex_31.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixesUntwistedLiftDataConjugatePrimeValueSqrtNorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixesUntwistedLiftDataConjugatePrimeValueSqrtNorStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T14:43:07.696127+00:00
-- url     : https://prove2.me/theorems/31924b47-54e1-543f-a5a4-21c8d95c46af
-- title:
--   Fixes Untwisted Lift Data Conjugate Prime Value Sqrt Nor Statement
-- statement:
--   Definitions and structural lemmas for Fixes Untwisted Lift Data Conjugate Prime Value Sqrt Nor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FixesUntwistedLiftDataConjugatePrimeValueSqrtNorStatement.lean

import Mathlib
import Definitions.hex_b7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixesUntwistedLiftDataConjugatePrimeValueSqrtNor
import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussGLZero
import Definitions.hex_1c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdVal
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Definitions.hex_46.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompletedLatticeIntegralityFacts
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ConjTwist GlobalTheory.GalTw ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical


