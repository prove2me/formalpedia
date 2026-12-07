-- Prove2me | solution 1 for GlobalTheory.DiscEval.OnDisc.shiftSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:49:35.236502+00:00
-- url     : https://prove2.me/submissions/af49963e-d3e6-495a-9b69-a88a2a397764

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_2e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EvaluationPowerSeriesShift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DiscEval
open PowerSeries Finset
variable {p : ℕ} {A K C B : Type*} [CommRing A] [CommRing K] [CommRing C] [CommRing B]
  {i : C →+* B} {κ : K →+* B} {a : A →+* K}
namespace GlobalTheory.DiscEval
namespace OnDisc
theorem _root_.solution {L : PowerSeries K} (hL : OnDisc p a L) :
    OnDisc p a (PowerSeries.mk fun k => coeff (k + 1) L) := fun M hM => by
  obtain ⟨D, hD⟩ := hL M hM
  refine ⟨D + 1, fun k => ?_⟩
  obtain ⟨b, hb⟩ := hD (k + 1)
  have h1 : D + (k + 1) / M ≤ D + 1 + k / M := by
    rw [Nat.succ_div]
    split_ifs <;> omega
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h1
  refine ⟨(p : A) ^ e * b, ?_⟩
  rw [coeff_mk, he, pow_add, map_mul, map_pow, map_natCast, ← hb]
  ring
end OnDisc
end GlobalTheory.DiscEval
