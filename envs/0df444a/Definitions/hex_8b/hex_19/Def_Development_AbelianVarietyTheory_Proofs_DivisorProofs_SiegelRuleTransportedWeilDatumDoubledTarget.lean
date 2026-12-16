-- Prove2me | Definitions.hex_8b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelRuleTransportedWeilDatumDoubledTarget
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelRuleTransportedWeilDatumDoubledTarget
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:44:35.003354+00:00
-- url     : https://prove2.me/theorems/8b19d1d7-e450-52ea-9089-997144461bc5
-- title:
--   Siegel Rule Transported Weil Datum Doubled Target
-- statement:
--   Definitions and structural lemmas for Siegel Rule Transported Weil Datum Doubled Target, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelRuleTransportedWeilDatumDoubledTarget.lean

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_cb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUgReindex
import Definitions.hex_80.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDblCoordDblD
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagInt
import Definitions.hex_1d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalSiegelHeisenbergInvariantFormUniqueStatement
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagonalSiegelParabolicRuleStatement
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DblTargetSiegel
end GlobalTheory.DblTargetSiegel
end


