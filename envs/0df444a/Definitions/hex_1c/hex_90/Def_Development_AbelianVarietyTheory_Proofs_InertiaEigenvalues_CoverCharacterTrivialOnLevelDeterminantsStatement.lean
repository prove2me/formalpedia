-- Prove2me | Definitions.hex_1c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverCharacterTrivialOnLevelDeterminantsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverCharacterTrivialOnLevelDeterminantsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:58:53.76338+00:00
-- url     : https://prove2.me/theorems/1c906912-ad5f-5397-aa1b-b6e5d62c0b68
-- title:
--   Cover Character Trivial On Level Determinants Statement
-- statement:
--   Definitions and structural lemmas for Cover Character Trivial On Level Determinants Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoverCharacterTrivialOnLevelDeterminantsStatement.lean

import Mathlib
import Definitions.hex_09.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverCharacterTrivialOnLevelDeterminants
import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_19.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecEqZeroOfComplex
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD


