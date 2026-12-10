-- Prove2me | Definitions.hex_58.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelTraceAlgebraicAtLowestTypes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelTraceAlgebraicAtLowestTypes
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T09:57:00.05775+00:00
-- url     : https://prove2.me/theorems/584bc873-0099-502a-b17c-6211220f95dd
-- title:
--   Kernel Trace Algebraic At Lowest Types
-- statement:
--   Definitions and structural lemmas for Kernel Trace Algebraic At Lowest Types, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelTraceAlgebraicAtLowestTypes.lean

import Mathlib
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfAt
import Definitions.hex_61.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanTranslatesEqTop
import Definitions.hex_8b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SingleThetaSeriesKEquivariantLowestType
import Definitions.hex_19.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicDiscreteSeriesLowestKTypeSmoothIrredu
import Definitions.hex_75.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolShapeOfOverK
import Definitions.hex_98.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelSpanOverClasses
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Datum Formalism.IndefR.Lev
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.TraceClassRank
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OnCmp GlobalTheory.BigOn GlobalTheory.RealIndexBound
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open GlobalTheory.BigTop GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.SerBase
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Classical
namespace GlobalTheory.TraceRatPf
end GlobalTheory.TraceRatPf
namespace GlobalTheory.TraceRatPf
end GlobalTheory.TraceRatPf
namespace GlobalTheory.TraceRatPf
end GlobalTheory.TraceRatPf


