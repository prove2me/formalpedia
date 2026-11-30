-- Prove2me | solution 1 for PI.LocHaarRRW.memO_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:28:02.294053+00:00
-- url     : https://prove2.me/submissions/84f32081-9b0f-4374-955c-fd628ca1196c

import Mathlib
import Definitions.hex_3c.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalHaarSubgroup_ExistsHaarOfSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel MeasureTheory Topology Polynomial
open PI PI.LocHaarRRW
variable {K V : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CharZero K] [CommRing V] [Algebra K V]
namespace PI.LocHaarRRW
theorem _root_.solution {y : K} (h : IsIntegral 𝒪[K] y) : y ∈ 𝒪[K] :=
  (Valuation.integer.integers _).mem_of_integral h
end PI.LocHaarRRW
