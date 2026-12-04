-- Prove2me | solution 2 for GlobalTheory.AdicMaps.span_le_comap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T13:03:29.401389+00:00
-- url     : https://prove2.me/submissions/4dc117f3-6384-44ae-b67d-e9c08251b990

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Theorems.hex_1a.hex_70.Thm_AdicSpanLeComap_Bridge_AdicMaps_span_le_comap
import Theorems.hex_1a.hex_70.Thm_AdicSpanLeComap_Bridge_AdicMaps_span_le_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Formalism.Per
open GlobalTheory GlobalTheory.AdicMaps
open Formalism
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S]
theorem _root_.solution (p : ℕ) (f : R →+* S) :
    Ideal.span {(p : R)} ≤ (Ideal.span {(p : S)}).comap f := by
  first
  | exact (AdicSpanLeComap.Bridge.AdicMaps.span_le_comap R S _ R _ S p f)
  | (intros; exact (AdicSpanLeComap.Bridge.AdicMaps.span_le_comap R S _ R _ S p f))
  | (apply AdicSpanLeComap.Bridge.AdicMaps.span_le_comap <;> first | assumption | infer_instance)
