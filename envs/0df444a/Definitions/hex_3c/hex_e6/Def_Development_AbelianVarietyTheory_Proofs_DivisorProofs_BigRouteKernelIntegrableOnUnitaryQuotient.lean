-- Prove2me | Definitions.hex_3c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigRouteKernelIntegrableOnUnitaryQuotient
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigRouteKernelIntegrableOnUnitaryQuotient
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T16:40:25.179885+00:00
-- url     : https://prove2.me/theorems/3ce68471-22b4-5da3-b7fc-a0f7c0ca7aa8
-- title:
--   Big Route Kernel Integrable On Unitary Quotient
-- statement:
--   Definitions and structural lemmas for Big Route Kernel Integrable On Unitary Quotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigRouteKernelIntegrableOnUnitaryQuotient.lean

import Mathlib
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_c0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RouteBigVertexKernelProductEqConstMulThetaKernelStatement
import Definitions.hex_3c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareThetaTripleExistsSignatureRankAddLtStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.Grid
noncomputable section
namespace GlobalTheory.FunObj
end GlobalTheory.FunObj
end


