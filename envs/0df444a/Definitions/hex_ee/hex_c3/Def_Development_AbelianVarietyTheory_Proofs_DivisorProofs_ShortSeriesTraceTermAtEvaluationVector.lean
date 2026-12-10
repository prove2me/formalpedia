-- Prove2me | Definitions.hex_ee.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortSeriesTraceTermAtEvaluationVector
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortSeriesTraceTermAtEvaluationVector
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T12:29:16.360988+00:00
-- url     : https://prove2.me/theorems/eec34837-5e09-5888-8718-6172ce92f91c
-- title:
--   Short Series Trace Term At Evaluation Vector
-- statement:
--   Definitions and structural lemmas for Short Series Trace Term At Evaluation Vector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortSeriesTraceTermAtEvaluationVector.lean

import Mathlib
import Definitions.hex_b2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerDatTuple
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_ae.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortSeriesBaseDatumAdelicFormMultipleStatement
import Definitions.hex_6f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Datum Formalism.IndefR.Lev
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.TraceClassRank
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OnCmp GlobalTheory.BigOn GlobalTheory.RealIndexBound
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
noncomputable section
namespace GlobalTheory.OneTermEval
end GlobalTheory.OneTermEval


