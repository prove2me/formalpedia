-- Prove2me | solution 1 for GlobalTheory.TangentComb.in_top_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:01:47.719205+00:00
-- url     : https://prove2.me/submissions/330b7fd2-6b35-4b58-afb3-88fd3e7b5175

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFreePDThickeningFrameValuationIntegers
import Definitions.hex_b8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFreePDThickeningFrameValuationIntegersStatement
import Definitions.hex_11.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentOfQuasiLogarithmStatement
import Definitions.hex_bf.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentLinearKillsIntegralStatement
import Definitions.hex_c5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorQuasiLogarithmOfCongruentCombinatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
open GlobalTheory GlobalTheory.TangentComb
theorem solution {O Q σ : Type} [CommRing O] [CommRing Q] [Algebra O Q]
    {f g : MvPowerSeries σ Q} (hf : In (⊤ : Ideal O) f) (hg : In (⊤ : Ideal O) g) (a : O) :
    In (⊤ : Ideal O) (f + algebraMap O Q a • g) := by
  intro α
  obtain ⟨b, -, hb⟩ := hf α
  obtain ⟨b', -, hb'⟩ := hg α
  refine ⟨b + a * b', trivial, ?_⟩
  rw [map_add, map_smul, hb, hb', map_add, map_mul, smul_eq_mul]
