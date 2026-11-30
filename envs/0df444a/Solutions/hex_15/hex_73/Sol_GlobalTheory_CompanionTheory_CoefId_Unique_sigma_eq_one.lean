-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CoefId.Unique.sigma_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:05:59.789129+00:00
-- url     : https://prove2.me/submissions/34e843e9-3d3d-4522-9155-1884acbf1713

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_0b.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreRigidityPermEqOne
import Theorems.hex_4c.hex_93.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_pair_le
import Theorems.hex_16.hex_b7.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_tZero_eq
import Theorems.hex_f1.hex_db.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_sum_max_perm
import Theorems.hex_cb.hex_cf.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_rk_lt_of_lev
import Theorems.hex_8a.hex_f0.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_rk_lt_of_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.CompanionTheory.CoefId
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId GlobalTheory.CompanionTheory.CoefId.Unique
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.CoefId.Unique
theorem _root_.solution {lev : Fin n → ℕ} (hlev : Monotone lev) {L : Fin n → ℤ}
    (h3 : ∀ a b, lev a = lev b → L a - L b = ((b : ℕ) : ℤ) - ((a : ℕ) : ℤ))
    (h4 : ∀ a b, lev a = lev b →
      score (tZero lev) a - ((a : ℕ) : ℤ) = score (tZero lev) b - ((b : ℕ) : ℤ))
    (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n × Fin n)) (hT : T ⊆ prs n)
    (hs : ∀ a, score T a = score (tZero lev) a + 2 * (L a - L (σ a)))
    (hl : ∀ a, lev (σ a) = lev a) : σ = 1 := by
  set t := score (tZero lev) with ht
  set r := rk lev with hr
  set d : Fin n → ℤ := fun a => ((σ a : ℕ) : ℤ) - ((a : ℕ) : ℤ) with hd
  have hr1 : ∀ a b, lev a < lev b → r b ≤ r a := fun a b h => (rk_lt_of_lev h).le
  have hr2 : ∀ a b, a < b → lev a = lev b → r a ≤ r b := fun a b h h' => (rk_lt_of_eq h h').le
  have hrd : ∀ a, r (σ a) = r a + d a := by
    intro a
    simp only [hr, rk, hd, hl a]
    ring
  have hLd : ∀ a, L a - L (σ a) = d a := fun a => h3 a (σ a) (hl a).symm
  have hCd : ∀ a, t (σ a) - r (σ a) = t a - r a := by
    intro a
    have := h4 (σ a) a (hl a)
    simp only [hr, rk, hl a]
    linarith
  have key : ∑ a, r (σ a) * score T a ≤ ∑ a, r a * t a := by
    calc ∑ a, r (σ a) * score T a ≤ ∑ p ∈ prs n, max (r (σ p.1)) (r (σ p.2)) :=
          pair_le (fun a => r (σ a)) T hT
      _ = ∑ p ∈ prs n, max (r p.1) (r p.2) := sum_max_perm σ r
      _ = ∑ a, r a * t a := (tZero_eq lev hlev r hr1 hr2).symm
  have e1 : ∑ a, r (σ a) * score T a
      = ∑ a, r a * t a + 3 * ∑ a, r a * d a + ∑ a, d a * (t a - r a) + 2 * ∑ a, d a ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hs a, hLd a, hrd a]
    ring
  have e2 : ∑ a, d a * (t a - r a) = 0 := by
    have h := Equiv.sum_comp σ (fun a => r a * (t a - r a))
    have h' : ∑ a, r (σ a) * (t (σ a) - r (σ a))
        = ∑ a, r a * (t a - r a) + ∑ a, d a * (t a - r a) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hCd a, hrd a]
      ring
    linarith
  have e3 : 2 * ∑ a, r a * d a + ∑ a, d a ^ 2 = 0 := by
    have h := Equiv.sum_comp σ (fun a => r a ^ 2)
    have h' : ∑ a, r (σ a) ^ 2 = ∑ a, r a ^ 2 + (2 * ∑ a, r a * d a + ∑ a, d a ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hrd a]
      ring
    linarith
  have hdd : ∑ a, d a ^ 2 = 0 := by
    refine le_antisymm (by linarith) (Finset.sum_nonneg fun a _ => by positivity)
  ext a
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => by positivity)).1 hdd a
    (Finset.mem_univ _)
  have h1 : d a = 0 := by simpa using h0
  have h2 : ((σ a : ℕ) : ℤ) = ((a : ℕ) : ℤ) := by
    simp only [hd] at h1
    linarith
  simpa using h2
end GlobalTheory.CompanionTheory.CoefId.Unique
