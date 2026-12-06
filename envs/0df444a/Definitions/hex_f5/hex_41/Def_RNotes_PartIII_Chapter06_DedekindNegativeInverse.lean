-- Prove2me | Definitions.hex_f5.hex_41.Def_RNotes_PartIII_Chapter06_DedekindNegativeInverse
-- name    : RNotes_PartIII_Chapter06_DedekindNegativeInverse
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:02:35.103783+00:00
-- url     : https://prove2.me/theorems/f5419968-5f34-57de-941a-77b4c06d9773
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.DedekindNegativeInverse
-- statement:
--   Support module `RNotes.PartIII.Chapter06.DedekindNegativeInverse` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.DedekindNegativeInverse of the rnote repository at 70aab5fc.

import Definitions.hex_e5.hex_28.Def_RNotes_PartIII_Chapter06_DedekindReflection

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.DedekindResidues
open ZuckermanFiniteMultipliers

/-- A canonical-size positive inverse exists by the proved residue permutation. -/
theorem exists_inverse_residue {h k : ℕ} (hk : 0 < k) (hh : h.Coprime k) :
    ∃ H : ℕ, H < k ∧ h * H ≡ 1 [MOD k] := by
  let e := mulResidueEquiv hk hh
  let r : Fin k := ⟨1 % k, Nat.mod_lt 1 hk⟩
  refine ⟨(e.symm r : ℕ), (e.symm r).isLt, ?_⟩
  exact congrArg Fin.val (e.apply_symm_apply r)

/-- The exact negative-inverse convention hH=-1(mod k) from Sills Eq.(3.10).
Its multiplier is the reciprocal phase, uniformly in every positive modulus. -/
theorem dedekindPhase_negative_inverse {h H k : ℕ} (hk : 0 < k) (hh : h.Coprime k)
    (hH : h * H + 1 ≡ 0 [MOD k]) : dedekindPhase H k = -dedekindPhase h k := by
  obtain ⟨R, hRlt, hR⟩ := exists_inverse_residue hk hh
  have hRcop : R.Coprime k := Nat.coprime_of_mul_modEq_one h (by simpa [mul_comm] using hR)
  have hm : h * (H + R) ≡ h * 0 [MOD k] := by
    simpa only [Nat.mul_add, mul_zero] using
      ((Nat.ModEq.refl (h * H)).add hR).trans hH
  have hadd : H + R ≡ 0 [MOD k] := Nat.ModEq.cancel_left_of_coprime hh.symm hm
  have he := dedekindPhase_neg_congr hk hRcop (show R + H ≡ 0 [MOD k] by simpa [add_comm] using hadd)
  rw [← dedekindPhase_inverse hk hR] at he
  exact he

theorem omega_negative_inverse {h H k : ℕ} (hk : 0 < k) (hh : h.Coprime k)
    (hH : h * H + 1 ≡ 0 [MOD k]) : omega H k = (omega h k)⁻¹ := by
  rw [omega, omega, dedekindPhase_negative_inverse hk hh hH]
  simp only [Complex.ofReal_neg, mul_neg, Complex.exp_neg]

/-- A normalized nonnegative solution to the source condition hH=-1(mod k). -/
theorem exists_negative_inverse_residue {h k : ℕ} (hk : 0 < k) (hh : h.Coprime k) :
    ∃ H : ℕ, H < k ∧ h * H + 1 ≡ 0 [MOD k] := by
  obtain ⟨R, hRlt, hR⟩ := exists_inverse_residue hk hh
  let H := (k - R) % k
  have hm : H ≡ k - R [MOD k] := by simp [H, Nat.ModEq]
  have hbase : h * (k - R) + h * R ≡ 0 [MOD k] := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hRlt)]
    simp [Nat.ModEq]
  refine ⟨H, Nat.mod_lt _ hk, ?_⟩
  exact ((hm.mul_left h).add hR.symm).trans hbase

/-- The cusp's required H exists together with the exact reciprocal omega phase. -/
theorem exists_negative_inverse_phase {h k : ℕ} (hk : 0 < k) (hh : h.Coprime k) :
    ∃ H : ℕ, H < k ∧ h * H + 1 ≡ 0 [MOD k] ∧ omega H k = (omega h k)⁻¹ := by
  obtain ⟨H, hHlt, hH⟩ := exists_negative_inverse_residue hk hh
  exact ⟨H, hHlt, hH, omega_negative_inverse hk hh hH⟩

end RNotes.PartIII.Chapter06.DedekindResidues


