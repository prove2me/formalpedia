-- Prove2me | Definitions.hex_17.hex_ed.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_TensorLatticeAtFinitePlaceEqIntegralSpanGenerato
-- name    : Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_TensorLatticeAtFinitePlaceEqIntegralSpanGenerato
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:14:31.41971+00:00
-- url     : https://prove2.me/theorems/17ed56ac-84d7-5a34-9425-bb92c2686409
-- title:
--   Tensor Lattice At Finite Place Eq Integral Span Generato
-- statement:
--   Definitions and structural lemmas for Tensor Lattice At Finite Place Eq Integral Span Generato, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/TwistedSums/TensorLatticeAtFinitePlaceEqIntegralSpanGenerato.lean

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_ba.hex_50.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_EqAdeleSupportedAtFinitePlaceOfSupportedAt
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
namespace Tw.LatParam
open _root_.GlobalTheory
end Tw.LatParam


