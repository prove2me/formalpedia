-- Prove2me | Definitions.hex_e5.hex_28.Def_RNotes_PartIII_Chapter06_DedekindReflection
-- name    : RNotes_PartIII_Chapter06_DedekindReflection
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:02:07.92029+00:00
-- url     : https://prove2.me/theorems/e5289e8c-5e58-579b-b53e-527d8f21078b
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.DedekindReflection
-- statement:
--   Support module `RNotes.PartIII.Chapter06.DedekindReflection` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.DedekindReflection of the rnote repository at 70aab5fc.

import Definitions.hex_db.hex_ae.Def_RNotes_PartIII_Chapter06_DedekindInverse

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.DedekindResidues
open scoped BigOperators
open ZuckermanFiniteMultipliers

theorem mul_residue_ne_zero {h k r : ℕ} (hk : 0 < k) (hh : h.Coprime k)
    (hr : r < k) (hr0 : r ≠ 0) : h * r % k ≠ 0 := by
  intro he
  have hm : h * r ≡ h * 0 [MOD k] := by simpa [Nat.ModEq] using he
  have h := Nat.ModEq.cancel_left_of_coprime hh.symm hm
  exact hr0 (h.eq_of_lt_of_lt hr hk)

/-- Opposite nonzero residues add to exactly k, not merely zero modulo k. -/
theorem opposite_residue_sum {h H k r : ℕ} (hk : 0 < k) (hh : h.Coprime k)
    (hH : h + H ≡ 0 [MOD k]) (hr : r < k) (hr0 : r ≠ 0) :
    h * r % k + H * r % k = k := by
  have ha := Nat.mod_lt (h * r) hk
  have hb := Nat.mod_lt (H * r) hk
  have han := mul_residue_ne_zero hk hh hr hr0
  have hab : (h * r % k + H * r % k) % k = 0 := by
    simpa only [Nat.ModEq, Nat.add_mul, Nat.add_mod, Nat.mod_mod, zero_mul, Nat.zero_mod]
      using hH.mul_right r
  have hge : k ≤ h * r % k + H * r % k := by
    by_contra hn
    have hlt : h * r % k + H * r % k < k := by omega
    rw [Nat.mod_eq_of_lt hlt] at hab
    omega
  have hlt : h * r % k + H * r % k - k < k := by omega
  rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt] at hab
  omega

/-- Reflection of the actual Dedekind floor-sum phase for every positive modulus. -/
theorem dedekindPhase_neg_congr {h H k : ℕ} (hk : 0 < k) (hh : h.Coprime k)
    (hH : h + H ≡ 0 [MOD k]) : dedekindPhase H k = -dedekindPhase h k := by
  have hc : (∑ r ∈ Finset.range k, (r : ℝ) * (h * r % k : ℕ)) +
      (∑ r ∈ Finset.range k, (r : ℝ) * (H * r % k : ℕ)) =
        (k : ℝ) ^ 2 * ((k : ℝ) - 1) / 2 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ r ∈ Finset.range k, (k : ℝ) * r := by
        apply Finset.sum_congr rfl
        intro r hr
        by_cases hr0 : r = 0
        · simp [hr0]
        · have hs : (h * r % k : ℝ) + (H * r % k : ℝ) = k := by
            exact_mod_cast opposite_residue_sum hk hh hH (Finset.mem_range.mp hr) hr0
          calc
            _ = (r : ℝ) * ((h * r % k : ℝ) + (H * r % k : ℝ)) := by ring
            _ = _ := by rw [hs]; ring
      _ = _ := by rw [← Finset.mul_sum, sum_residue]; ring
  rw [dedekindPhase_eq_correlation H k hk, dedekindPhase_eq_correlation h k hk]
  apply eq_neg_iff_add_eq_zero.mpr
  calc
    _ = ((∑ r ∈ Finset.range k, (r : ℝ) * (h * r % k : ℕ)) +
        (∑ r ∈ Finset.range k, (r : ℝ) * (H * r % k : ℕ))) / (k : ℝ) ^ 2 -
          ((k : ℝ) - 1) / 2 := by ring
    _ = 0 := by
      rw [hc]
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      field_simp
      ring

/-- Inverse-root phase under numerator reflection, with no unproved phase axiom. -/
theorem omega_neg_congr {h H k : ℕ} (hk : 0 < k) (hh : h.Coprime k)
    (hH : h + H ≡ 0 [MOD k]) : omega H k = (omega h k)⁻¹ := by
  rw [omega, omega, dedekindPhase_neg_congr hk hh hH]
  simp only [Complex.ofReal_neg, mul_neg, Complex.exp_neg]

end RNotes.PartIII.Chapter06.DedekindResidues


