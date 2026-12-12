-- Prove2me | solution 1 for GlobalTheory.KSSymm.eq_zero_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T13:44:49.272475+00:00
-- url     : https://prove2.me/submissions/cbc7ef2d-6921-4d1f-b5c8-dc2aa7d79128

import Mathlib
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealGeneratedPrimeToL
import Definitions.hex_25.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomIdPow
import Definitions.hex_f7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField TensorProduct GlobalTheory.RealMult
open GlobalTheory GlobalTheory.KSSymm
theorem solution {M : Type*} [AddCommGroup M] {x : M}
    (h : ∀ l : ℕ, l.Prime → ∃ n : ℕ, n.Coprime l ∧ n • x = 0) : x = 0 := by
  obtain ⟨n2, hc2, h2⟩ := h 2 Nat.prime_two
  have hn0 : n2 ≠ 0 := by
    rintro rfl
    simp at hc2
  have hd : addOrderOf x ∣ n2 := addOrderOf_dvd_of_nsmul_eq_zero h2
  have hpos : 0 < addOrderOf x := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn0)
  by_contra hx
  have hne : addOrderOf x ≠ 1 := by
    intro h1; exact hx (by simpa using h1)
  obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨n, hc, hn⟩ := h l hl
  have h3 : addOrderOf x ∣ n := addOrderOf_dvd_of_nsmul_eq_zero hn
  have : l ∣ n := hld.trans h3
  have h4 : l ∣ Nat.gcd n l := Nat.dvd_gcd this dvd_rfl
  rw [hc] at h4
  exact hl.one_lt.ne' (Nat.dvd_one.mp h4)
