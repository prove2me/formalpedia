-- Prove2me | Definitions.hex_a3.hex_82.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_StandardTraceAdelicAddCharLocalComponentNeOne
-- name    : Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_StandardTraceAdelicAddCharLocalComponentNeOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T17:05:55.660157+00:00
-- url     : https://prove2.me/theorems/a38277e2-31b7-5596-86a0-64884a235e6b
-- title:
--   Standard Trace Adelic Add Char Local Component Ne One
-- statement:
--   Definitions and structural lemmas for Standard Trace Adelic Add Char Local Component Ne One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/TwistedSums/StandardTraceAdelicAddCharLocalComponentNeOne.lean

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_4a.hex_b2.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open IsDedekindDomain NumberField MeasureTheory Matrix
open Classical
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model HasExp SplitsFully Chars)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped GlobalTheory.VacAny
noncomputable section
namespace Tw.PsiNontriv
open _root_.GlobalTheory
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels WithZero
open scoped nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
end Tw.PsiNontriv


