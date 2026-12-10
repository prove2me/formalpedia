-- Prove2me | Definitions.hex_86.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjThetaClassSumEqRootOfUnityConjTupleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjThetaClassSumEqRootOfUnityConjTupleStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T10:03:19.385088+00:00
-- url     : https://prove2.me/theorems/86bd1cdb-4665-5987-bf85-0c24804cec67
-- title:
--   Conj Theta Class Sum Eq Root Of Unity Conj Tuple Statement
-- statement:
--   Definitions and structural lemmas for Conj Theta Class Sum Eq Root Of Unity Conj Tuple Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjThetaClassSumEqRootOfUnityConjTupleStatement.lean

import Mathlib
import Definitions.hex_7b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjThetaClassSumEqRootOfUnityConjTuple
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


