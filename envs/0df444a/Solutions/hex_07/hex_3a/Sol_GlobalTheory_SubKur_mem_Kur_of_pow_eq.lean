-- Prove2me | solution 1 for GlobalTheory.SubKur.mem_Kur_of_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:42.48729+00:00
-- url     : https://prove2.me/submissions/8944577b-1ef4-4e67-b9fa-afd7e614b281

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_09.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedSubfieldCriterion
import Theorems.hex_8b.hex_0a.Thm_Formalism_ELL_FormalGroupPointsTorsion_two_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubKur
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM Filter Topology
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.SubKur
theorem _root_.solution {N : ℕ} (hN : 0 < N) {t : ℂ_[l]} (ht : t ^ (l ^ N) = t) : t ∈ MaximalUnramifiedExtension l := by
  rcases eq_or_ne t 0 with rfl | h0
  · exact (MaximalUnramifiedExtension l).zero_mem
  have hp : l.Prime := Fact.out
  have hq1 : 2 ≤ l ^ N := le_trans hp.two_le (Nat.le_self_pow hN.ne' l)
  have hpow : t ^ (l ^ N - 1) = 1 := by
    have h2 : t ^ (l ^ N - 1) * t = 1 * t := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), ht, one_mul]
    exact mul_right_cancel₀ h0 h2
  have hnd : ¬ l ∣ l ^ N - 1 := by
    intro hd
    have h1 : l ∣ l ^ N := dvd_pow_self l hN.ne'
    have h3 : l ∣ l ^ N - (l ^ N - 1) := Nat.dvd_sub h1 hd
    rw [show l ^ N - (l ^ N - 1) = 1 by omega] at h3
    exact hp.one_lt.ne' (Nat.dvd_one.1 h3)
  exact Subfield.le_topologicalClosure _ (Subfield.subset_closure ⟨l ^ N - 1, by omega, hnd, hpow⟩)
end GlobalTheory.SubKur
