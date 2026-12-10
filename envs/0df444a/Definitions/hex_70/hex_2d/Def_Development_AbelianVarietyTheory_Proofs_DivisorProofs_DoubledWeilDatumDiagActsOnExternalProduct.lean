-- Prove2me | Definitions.hex_70.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilDatumDiagActsOnExternalProduct
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilDatumDiagActsOnExternalProduct
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T05:09:30.17548+00:00
-- url     : https://prove2.me/theorems/702da78d-cc60-5de6-ba40-8daffc3c260a
-- title:
--   Doubled Weil Datum Diag Acts On External Product
-- statement:
--   Definitions and structural lemmas for Doubled Weil Datum Diag Acts On External Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledWeilDatumDiagActsOnExternalProduct.lean

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_cb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUgReindex
import Definitions.hex_23.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawOneSourceOrthogonalSumTargets
import Definitions.hex_fb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaHeisenbergConjugationNegHermitianSpace
import Definitions.hex_da.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridHeckeCharactersExist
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
namespace GlobalTheory.DblRestrictChar
open Formalism.IndefR.Datum
end GlobalTheory.DblRestrictChar


