-- Prove2me | Definitions.hex_68.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisConjCoverFunctionEqConstMulConjTupleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisConjCoverFunctionEqConstMulConjTupleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:10:54.562314+00:00
-- url     : https://prove2.me/theorems/686aacd9-4fda-5928-b710-e1fe3e5b38c9
-- title:
--   Galois Conj Cover Function Eq Const Mul Conj Tuple Statement
-- statement:
--   Definitions and structural lemmas for Galois Conj Cover Function Eq Const Mul Conj Tuple Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisConjCoverFunctionEqConstMulConjTupleStatement.lean

import Mathlib
import Definitions.hex_1b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisConjCoverFunctionEqConstMulConjTuple
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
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


