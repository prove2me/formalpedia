-- Prove2me | Definitions.hex_1d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceRationalityAtPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceRationalityAtPlace
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T22:07:31.172487+00:00
-- url     : https://prove2.me/theorems/1d788175-7b20-5ea5-8876-6e447cc49f63
-- title:
--   Trace Rationality At Place
-- statement:
--   Definitions and structural lemmas for Trace Rationality At Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceRationalityAtPlace.lean

import Mathlib
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfAt
import Definitions.hex_c7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSmallGeneration
import Definitions.hex_ca.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLinkOfWeightRows
import Definitions.hex_a3.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTraceLevelCompatibleProofStatement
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
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.SerBase
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT Formalism.IndefR.Datum GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie GlobalTheory.OnCmp
open Formalism.L2.Theta GlobalTheory.ExportSeries GlobalTheory.ConjTwist GlobalTheory.FlatVecSum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.BigOn.Exp.SerBase
end GlobalTheory.BigOn.Exp.SerBase


