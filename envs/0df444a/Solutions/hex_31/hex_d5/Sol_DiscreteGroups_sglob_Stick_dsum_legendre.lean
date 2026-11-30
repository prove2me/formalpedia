-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.dsum_legendre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:49:00.511128+00:00
-- url     : https://prove2.me/submissions/2ffb16a4-7d04-4bc5-878d-0a7faedceb3a

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Theorems.hex_b9.hex_c7.Thm_DiscreteGroups_sglob_Stick_dsum_rec
import Theorems.hex_d9.hex_57.Thm_DiscreteGroups_sglob_Stick_dsum_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
namespace DiscreteGroups.sglob.Stick
theorem _root_.solution {p : ℕ} (hp : 2 ≤ p) (f : ℕ) : ∀ a : ℕ, a < p ^ f →
    (p - 1) * ∑ j ∈ Finset.range f, a / p ^ (j + 1) + dsum p a = a := by
  induction f with
  | zero =>
    intro a ha
    have : a = 0 := by simpa using ha
    subst this
    simp [dsum_zero]
  | succ f ih =>
    intro a ha
    have hx : a / p < p ^ f := by
      apply Nat.div_lt_of_lt_mul
      rwa [pow_succ, mul_comm] at ha
    have h1 := ih (a / p) hx
    have h2 : ∑ j ∈ Finset.range (f + 1), a / p ^ (j + 1)
        = ∑ j ∈ Finset.range f, a / p / p ^ (j + 1) + a / p := by
      rw [Finset.sum_range_succ']
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        rw [Nat.div_div_eq_div_mul, pow_succ p (j + 1), mul_comm]
      · simp
    rw [h2, dsum_rec hp a, mul_add]
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    have h3 := Nat.div_add_mod a (k + 1)
    simp only [Nat.add_sub_cancel] at h1 ⊢
    have h4 : (k + 1) * (a / (k + 1)) = k * (a / (k + 1)) + a / (k + 1) := by ring
    omega
end DiscreteGroups.sglob.Stick
