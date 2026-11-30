-- Prove2me | solution 1 for LefebvreVariations.cfsg_order_two_mod_four
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T13:22:37.871902+00:00
-- url     : https://prove2.me/submissions/d27e770f-a6e6-4342-832a-da40264451c1

import Mathlib

/-!
Informal proof (Cayley). Let `n = |G|`, `n = 2m` with `m` odd. By Cauchy there is `g` of order 2.
Left multiplication `λ_g` by `g` has order 2 and no fixed point, so its cycle type is `k` copies
of `2` with `2k = n`, i.e. `k = m`, and `sign λ_g = (-1)^(2m + m) = -1`. Hence the kernel `K` of
`sign ∘ λ : G →* ℤˣ` is a normal subgroup not containing `g`, so `K ≠ ⊤`, and simplicity gives
`K = ⊥`. Then `sign ∘ λ` is injective, so `n ≤ |ℤˣ| = 2`, and `n ≡ 2 mod 4` forces `n = 2`.
A group of prime order 2 is isomorphic to `Multiplicative (ZMod 2)`.
-/

section
universe u

theorem solution (G : Type u) [Group G] [Finite G] [IsSimpleGroup G]
    (h : Nat.card G % 4 = 2) :
    ∃ p : ℕ, p.Prime ∧ Nonempty (G ≃* Multiplicative (ZMod p)) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by omega)
  let σ : G →* Equiv.Perm G := MulAction.toPermHom G G
  have hσinj : Function.Injective σ := by
    intro a b hab
    have := congrArg (fun f : Equiv.Perm G => f 1) hab
    simpa [σ] using this
  have hord : orderOf (σ g) = 2 := by rw [orderOf_injective σ hσinj g, hg]
  have hg1 : g ≠ 1 := by
    rintro rfl
    simp at hg
  have hsupp : (σ g).support = Finset.univ := by
    ext x
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    intro hx
    apply hg1
    have : g * x = x := by simpa [σ] using hx
    simpa using this
  obtain ⟨k, hk⟩ := Equiv.Perm.cycleType_prime_order (σ := σ g) (by rw [hord]; exact Nat.prime_two)
  have hsum := Equiv.Perm.sum_cycleType (σ g)
  rw [hk, hsupp, hord, Multiset.sum_replicate, Finset.card_univ, ← Nat.card_eq_fintype_card,
    smul_eq_mul] at hsum
  have hsign : Equiv.Perm.sign (σ g) = -1 := by
    rw [Equiv.Perm.sign_of_cycleType, hk, hord, Multiset.sum_replicate, Multiset.card_replicate,
      smul_eq_mul]
    have hodd : Odd (k + 1) := by
      rw [Nat.odd_iff]; omega
    rw [show (k + 1) * 2 + (k + 1) = 2 * (k + 1) + (k + 1) by ring, pow_add, pow_mul]
    simp [hodd.neg_one_pow]
  let φ : G →* ℤˣ := Equiv.Perm.sign.comp σ
  have hK : φ.ker = ⊥ := by
    rcases (MonoidHom.normal_ker φ).eq_bot_or_eq_top with hK | hK
    · exact hK
    · exfalso
      have : g ∈ φ.ker := hK ▸ Subgroup.mem_top g
      rw [MonoidHom.mem_ker] at this
      have h1 : φ g = -1 := hsign
      rw [h1] at this
      exact absurd this (by decide)
  have hφinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hK
  have hle : Nat.card G ≤ 2 := by
    have := Nat.card_le_card_of_injective φ hφinj
    simpa [Nat.card_eq_fintype_card, Fintype.card_units_int] using this
  have h2 : Nat.card G = 2 := by omega
  refine ⟨2, Nat.prime_two, ⟨mulEquivOfPrimeCardEq h2 ?_⟩⟩
  simp [Nat.card_eq_fintype_card]

end
