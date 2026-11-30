-- Prove2me | Definitions.hex_dd.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixIntegralIntegrableLinear
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixIntegralIntegrableLinear
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T06:37:03.93524+00:00
-- url     : https://prove2.me/theorems/dd17570e-c112-5d73-b429-df4afbc3e97a
-- title:
--   Matrix Integral Integrable Linear
-- statement:
--   Definitions and structural lemmas for Matrix Integral Integrable Linear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixIntegralIntegrableLinear.lean

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_4b.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsBicharPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
noncomputable section
namespace GlobalTheory.GamMul
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
section Meas
variable [MeasurableSpace k] [BorelSpace k] (μ : Measure k) [μ.IsAddHaarMeasure]
end Meas
end GlobalTheory.GamMul


