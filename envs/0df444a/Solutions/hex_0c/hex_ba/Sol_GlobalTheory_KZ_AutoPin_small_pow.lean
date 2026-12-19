-- Prove2me | solution 1 for GlobalTheory.KZ.AutoPin.small_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T18:03:13.380753+00:00
-- url     : https://prove2.me/submissions/5d094ba0-f5a9-4195-9c85-7dad1ec70399

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_b7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefficientCongruenceOfTwistedValues
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesEqZeroOfValsTendstoZero
import Definitions.hex_be.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CoefSup
import Definitions.hex_83.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralIffNormLeOne
import Definitions.hex_b3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesEqOfCongruentValuesAtPrimitiveRoots
import Theorems.hex_66.hex_02.Thm_GlobalTheory_KZ_AutoPin_root_bound
import Theorems.hex_5d.hex_e3.Thm_Formalism_FourierDecayAlt_P_DiagonalPointSigmaFinite_root_bound
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_7c.hex_79.Thm_Formalism_LogVandermondeBounds_StandardLattice_root_bound
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.Ord2 UpperTheory.V.HV Formalism.ConjugateSelfDual PowerSeries
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.AutoPin
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.KZ.AutoPin
theorem _root_.solution {m : ℕ} {z : Qbar l} (hz : IsPrimitiveRoot z (l ^ m)) {N K : ℕ} (hN : K * l ^ m ≤ N) :
    ‖(z - 1) ^ N‖ ≤ ‖((l : ℕ) : Qbar l) ^ K‖ := by
  obtain ⟨h1, h2⟩ := root_bound l m z hz
  rw [norm_pow] at h2 ⊢
  rw [norm_pow]
  calc ‖z - 1‖ ^ N ≤ ‖z - 1‖ ^ (K * l ^ m) := pow_le_pow_of_le_one (norm_nonneg _) h1 hN
    _ = (‖z - 1‖ ^ l ^ m) ^ K := by rw [← pow_mul, mul_comm]
    _ ≤ ‖((l : ℕ) : Qbar l)‖ ^ K := pow_le_pow_left₀ (by positivity) h2 K
end GlobalTheory.KZ.AutoPin
