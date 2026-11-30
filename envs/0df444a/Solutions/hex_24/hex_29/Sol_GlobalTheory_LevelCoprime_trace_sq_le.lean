-- Prove2me | solution 1 for GlobalTheory.LevelCoprime.trace_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:17:33.080237+00:00
-- url     : https://prove2.me/submissions/5886051f-7b6e-473d-bcd0-8db720b53b4b

import Mathlib
import Definitions.hex_1e.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLossDegreeBounds
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeGapBound
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOneIdealIffAdditiveValuationPos
import Definitions.hex_c2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotDvdTrace
import Theorems.hex_0b.hex_a2.Thm_GlobalTheory_LevelCoprime_phi_conj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_2f.hex_a4.Thm_Formalism_Q3_CMConjugation_phi_conj
import Theorems.hex_62.hex_0c.Thm_Formalism_TwoAdicCyclotomicDecomposition_UnitConjugation_phi_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.G NumberField GlobalTheory.IndefiniteRowSideFullHecke.LevelLossDegreeBounds
open GlobalTheory GlobalTheory.LevelCoprime
open Formalism.FrobeniusOrbits
variable {R : Ranks} (H : Host R)
namespace GlobalTheory.LevelCoprime
theorem _root_.solution (x : H.E) (a : ℤ) (T : ℕ) (ha : (a : H.E) = x + H.conj x) (hT : x * H.conj x = T) :
    a ^ 2 ≤ 4 * T := by
  have h1 := congrArg H.φ₀ ha
  have h2 := congrArg H.φ₀ hT
  rw [map_add, phi_conj, map_intCast, Complex.add_conj] at h1
  rw [map_mul, phi_conj, map_natCast, Complex.mul_conj, Complex.normSq_apply] at h2
  have h3 : (a : ℝ) = 2 * (H.φ₀ x).re := by exact_mod_cast h1
  have h4 : (H.φ₀ x).re * (H.φ₀ x).re + (H.φ₀ x).im * (H.φ₀ x).im = (T : ℝ) := by exact_mod_cast h2
  have h5 : (a : ℝ) ^ 2 ≤ 4 * T := by
    rw [h3, ← h4]
    nlinarith [mul_self_nonneg (H.φ₀ x).im]
  exact_mod_cast h5
end GlobalTheory.LevelCoprime
