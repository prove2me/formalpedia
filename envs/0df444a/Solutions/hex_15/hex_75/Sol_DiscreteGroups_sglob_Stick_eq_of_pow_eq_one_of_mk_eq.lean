-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.eq_of_pow_eq_one_of_mk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:42:28.27872+00:00
-- url     : https://prove2.me/submissions/fb77db46-4bc3-4a3e-8004-53f734218202

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_ac.hex_2c.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickTeich

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
open NumberField IsDedekindDomain nonZeroDivisors
universe u
namespace DiscreteGroups.sglob.Stick
theorem _root_.solution {A : Type*} [CommRing A] [IsDomain A] (P : Ideal A) {n : ℕ}
    (hn : (n : A) ∉ P) {a b : A} (ha : a ^ n = 1) (hb : b ^ n = 1)
    (h : Ideal.Quotient.mk P a = Ideal.Quotient.mk P b) : a = b := by
  by_contra hab
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h1 : (∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)) * (a - b) = 0 := by
    rw [(Commute.all a b).geom_sum₂_mul, ha, hb, sub_self]
  have h2 : ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i) = 0 :=
    (mul_eq_zero.mp h1).resolve_right hsub
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (by simp)
  have h3 : (n : A ⧸ P) * Ideal.Quotient.mk P b ^ (n - 1) = 0 := by
    have := congrArg (Ideal.Quotient.mk P) h2
    rw [map_sum, map_zero] at this
    rw [← this]
    have : ∀ i ∈ Finset.range n, Ideal.Quotient.mk P (a ^ i * b ^ (n - 1 - i)) =
        Ideal.Quotient.mk P b ^ (n - 1) := by
      intro i hi
      rw [map_mul, map_pow, map_pow, h, ← pow_add]
      congr 1
      have := Finset.mem_range.mp hi
      omega
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h4 : (n : A ⧸ P) = 0 := by
    have h5 : Ideal.Quotient.mk P b ^ (n - 1) * Ideal.Quotient.mk P b = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0), ← map_pow, hb, map_one]
    calc (n : A ⧸ P) = (n : A ⧸ P) * (Ideal.Quotient.mk P b ^ (n - 1) * Ideal.Quotient.mk P b) := by
          rw [h5, mul_one]
      _ = 0 := by rw [← mul_assoc, h3, zero_mul]
  apply hn
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, h4]
end DiscreteGroups.sglob.Stick
