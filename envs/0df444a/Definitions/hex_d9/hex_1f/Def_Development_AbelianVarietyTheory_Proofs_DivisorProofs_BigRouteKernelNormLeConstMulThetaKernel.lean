-- Prove2me | Definitions.hex_d9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigRouteKernelNormLeConstMulThetaKernel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigRouteKernelNormLeConstMulThetaKernel
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T06:24:49.528799+00:00
-- url     : https://prove2.me/theorems/d91ff585-93d1-5533-a253-19225b77f269
-- title:
--   Big Route Kernel Norm Le Const Mul Theta Kernel
-- statement:
--   Definitions and structural lemmas for Big Route Kernel Norm Le Const Mul Theta Kernel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigRouteKernelNormLeConstMulThetaKernel.lean

import Mathlib
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExternalProductOnHermitianSumSmulLeft
import Definitions.hex_ce.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaFunOOfMatchedSquareBigRouteStatement
import Definitions.hex_06.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumAdjointNegSourceKernelsAgreeStatement
import Definitions.hex_26.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawOneSourceOrthogonalSumTargetsStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
noncomputable section
namespace GlobalTheory.BigRouteIdent
open GlobalTheory.RouteSeesaw
end GlobalTheory.BigRouteIdent
end


