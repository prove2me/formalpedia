-- Prove2me | Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumDoubledTargetRestrictBoxTens
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumDoubledTargetRestrictBoxTens
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T08:51:26.574968+00:00
-- url     : https://prove2.me/theorems/2fa0fb76-c6e1-577a-b6f9-621493a0c641
-- title:
--   Transported Weil Datum Doubled Target Restrict Box Tens
-- statement:
--   Definitions and structural lemmas for Transported Weil Datum Doubled Target Restrict Box Tens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportedWeilDatumDoubledTargetRestrictBoxTens.lean

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_cb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUgReindex
import Definitions.hex_ad.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumTransportAdelicSchwartzThetaTrans
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_db.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemAdelicSchwartzSpaceNumberFieldOfMem
import Definitions.hex_5e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformDoubledCoordsBoxProductStatement
import Definitions.hex_d9.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilDatumDiagThetaProductEqScalarSmulStatement
import Definitions.hex_24.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilDatumDiagActsOnExternalProductStatement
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
noncomputable section
namespace GlobalTheory.WeilSchrodinger.DblRestrict
end GlobalTheory.WeilSchrodinger.DblRestrict
end


