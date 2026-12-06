-- Prove2me | Definitions.hex_db.hex_ae.Def_RNotes_PartIII_Chapter06_DedekindInverse
-- name    : RNotes_PartIII_Chapter06_DedekindInverse
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:01:36.831903+00:00
-- url     : https://prove2.me/theorems/dbae2ddd-4076-59cc-85fc-7dfc7d12ed2b
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.DedekindInverse
-- statement:
--   Support module `RNotes.PartIII.Chapter06.DedekindInverse` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.DedekindInverse of the rnote repository at 70aab5fc.

import Definitions.hex_14.hex_50.Def_RNotes_PartIII_Chapter06_DedekindResidues

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.DedekindResidues
open scoped BigOperators
open ZuckermanFiniteMultipliers

theorem dedekindPhase_eq_fin_correlation (h k : ℕ) (hk : 0 < k) :
    dedekindPhase h k =
      (∑ r : Fin k, ((r : ℕ) : ℝ) * (h * r % k : ℕ)) / (k : ℝ) ^ 2 - ((k : ℝ) - 1) / 4 := by
  rw [dedekindPhase_eq_correlation h k hk]
  congr 2
  exact (Fin.sum_univ_eq_sum_range (fun r : ℕ => (r : ℝ) * (h * r % k : ℕ)) k).symm

/-- Modular congruence of numerators preserves the actual floor-sum phase. -/
theorem dedekindPhase_congr {h H k : ℕ} (hk : 0 < k) (hH : h ≡ H [MOD k]) :
    dedekindPhase h k = dedekindPhase H k := by
  rw [dedekindPhase_eq_correlation h k hk, dedekindPhase_eq_correlation H k hk]
  congr 2
  apply Finset.sum_congr rfl
  intro r hr
  rw [show h * r % k = H * r % k from hH.mul_right r]

/-- Positive inverse residues compose to the identity, including the k=1 case. -/
theorem mulResidue_inverse {h H k : ℕ} (hk : 0 < k) (hH : h * H ≡ 1 [MOD k]) (r : Fin k) :
    mulResidue hk h (mulResidue hk H r) = r := by
  apply Fin.ext
  have he := hH.mul_right (r : ℕ)
  change h * (H * (r : ℕ) % k) % k = (r : ℕ)
  simpa only [Nat.ModEq, Nat.mul_mod_mod, ← Nat.mul_assoc, one_mul,
    Nat.mod_eq_of_lt r.isLt] using he

/-- Dedekind phase is invariant under multiplicative inversion modulo every positive k. -/
theorem dedekindPhase_inverse {h H k : ℕ} (hk : 0 < k) (hH : h * H ≡ 1 [MOD k]) :
    dedekindPhase h k = dedekindPhase H k := by
  have hHcop : H.Coprime k := Nat.coprime_of_mul_modEq_one h (by simpa [mul_comm] using hH)
  have hsum : (∑ r : Fin k, ((r : ℕ) : ℝ) * (h * r % k : ℕ)) =
      ∑ r : Fin k, ((r : ℕ) : ℝ) * (H * r % k : ℕ) := by
    calc
      _ = ∑ r : Fin k, ((mulResidue hk H r : ℕ) : ℝ) *
          (h * (mulResidue hk H r : ℕ) % k : ℕ) :=
        (sum_mulResidue hk hHcop (fun r => ((r : ℕ) : ℝ) * (h * r % k : ℕ))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r hr
        have he := congrArg Fin.val (mulResidue_inverse hk hH r)
        change h * (H * (r : ℕ) % k) % k = (r : ℕ) at he
        dsimp [mulResidue]
        rw [he]
        ring
  rw [dedekindPhase_eq_fin_correlation h k hk, dedekindPhase_eq_fin_correlation H k hk, hsum]

/-- The source root-of-unity multiplier itself respects modular inversion. -/
theorem omega_inverse {h H k : ℕ} (hk : 0 < k) (hH : h * H ≡ 1 [MOD k]) :
    omega h k = omega H k := by
  simp only [omega, dedekindPhase_inverse hk hH]

theorem omega_congr {h H k : ℕ} (hk : 0 < k) (hH : h ≡ H [MOD k]) :
    omega h k = omega H k := by
  simp only [omega, dedekindPhase_congr hk hH]

end RNotes.PartIII.Chapter06.DedekindResidues


