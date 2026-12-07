-- Prove2me | Definitions.hex_8c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilDatumDiagThetaProductEqScalarSmul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilDatumDiagThetaProductEqScalarSmul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:25.756463+00:00
-- url     : https://prove2.me/theorems/8c5fa423-7e74-51b9-ad00-63ea2dac340f
-- title:
--   Doubled Weil Datum Diag Theta Product Eq Scalar Smul
-- statement:
--   Definitions and structural lemmas for Doubled Weil Datum Diag Theta Product Eq Scalar Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledWeilDatumDiagThetaProductEqScalarSmul.lean

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_cb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUgReindex
import Definitions.hex_38.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActOOneOne
import Definitions.hex_b8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionScalarProductPreservedIsometry
import Definitions.hex_74.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaFunDoubledSpaceBoxProductStatement
import Definitions.hex_77.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSpaceBoxProductInnerFactorizesStatement
import Definitions.hex_f2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunFamiliesSameHeisenbergInnerEqSmulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasMat GlobalTheory.SplitWeil.matrixMeasurableSpace
open Formalism.IndefR.Datum
noncomputable section
namespace GlobalTheory.DblThetaRestrict
open Formalism.IndefR.Datum GlobalTheory.DblBox MeasureTheory
end GlobalTheory.DblThetaRestrict


