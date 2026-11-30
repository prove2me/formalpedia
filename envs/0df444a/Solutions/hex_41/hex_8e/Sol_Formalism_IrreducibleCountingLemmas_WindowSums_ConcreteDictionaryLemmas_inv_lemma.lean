-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas.inv_lemma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:10:03.206931+00:00
-- url     : https://prove2.me/submissions/f5eab753-86a2-4f1e-bf4b-e13064c329e0

import Definitions.hex_0e.hex_cb.Def_Formalism_PadicSubsetSums_CentralIdempotents_GL2UnipotentBruhatDecomposition
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Theorems.hex_a3.hex_3d.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_brk_const
import Theorems.hex_f1.hex_14.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_brk_hasSubst
import Theorems.hex_0a.hex_81.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_const_subst
import Theorems.hex_96.hex_52.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_brk_factor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.WindowSums
open Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
open PowerSeries
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
theorem _root_.solution (s : ℕ) (ω : ℤ_[l]) (hω : IsPrimitiveRoot ω s) (T : PowerSeries ℤ_[l])
    (hT : subst (brk l ω) T = T) : X ^ s ∣ T - C (constantCoeff T) := by
  have hs := brk_hasSubst ω
  obtain ⟨Dd, hDd⟩ : ∃ Dd, Dd = T - C (constantCoeff T) := ⟨_, rfl⟩
  have hD : subst (brk l ω) Dd = Dd := by
    rw [hDd, subst_sub hs, hT, subst_C]; rfl
  rw [← hDd, X_pow_dvd_iff]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hdiv : X ^ k ∣ Dd := X_pow_dvd_iff.mpr (fun m hm => ih m hm (hm.trans hk))
    obtain ⟨D', hD'⟩ := hdiv
    have hck : coeff k Dd = constantCoeff D' := by
      have := coeff_X_pow_mul D' k 0
      rw [hD']; simpa using this
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [hDd]
    obtain ⟨g, hg, hg0⟩ := brk_factor ω
    have e1 : X ^ k * D' = X ^ k * (g ^ k * subst (brk l ω) D') := by
      calc X ^ k * D' = Dd := hD'.symm
        _ = subst (brk l ω) Dd := hD.symm
        _ = subst (brk l ω) (X ^ k * D') := congrArg _ hD'
        _ = (brk l ω) ^ k * subst (brk l ω) D' := by rw [subst_mul hs, subst_pow hs, subst_X hs]
        _ = _ := by rw [hg]; ring
    have e2 : D' = g ^ k * subst (brk l ω) D' := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) e1
    have e3 := congrArg constantCoeff e2
    rw [map_mul, map_pow, hg0, const_subst _ _ (brk_const ω)] at e3
    have e4 : (ω ^ k - 1) * constantCoeff D' = 0 := by linear_combination -e3
    rcases mul_eq_zero.mp e4 with h | h
    · exact absurd (sub_eq_zero.mp h) (hω.pow_ne_one_of_pos_of_lt hkpos.ne' hk)
    · rw [hck, h]
end Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
