-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.AltPf.cZ_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:18:20.121772+00:00
-- url     : https://prove2.me/submissions/357f6896-da01-4816-9cc5-89918fea6073

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents
import Theorems.hex_79.hex_2c.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_sumG_den_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open GlobalTheory.CompanionTheory.Jp.AltPf
variable {n : ℕ}
variable {k : Type} [Field k] [Fintype k]
namespace GlobalTheory.CompanionTheory.Jp.AltPf
theorem _root_.solution (hPos : JpPos) {r t : ℕ} (hrt : r + t = n) (ψ₀ : AddChar k ℂ) (hψ : ψ₀ ≠ 1)
    (β : Matrix (Fin n) (Fin n) k) (hβ : β.rank = r) : cZ ψ₀ β ((t : ℂ) / 2) ≠ 0 := by
  have hq : (Fintype.card k : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨x, hx, hsum⟩ := hPos k n r (n + t) ψ₀ hψ β hβ (by omega)
  have hnum : (fun g : GL (Ix n) k => (Fintype.card k : ℂ) ^ (2 * n * iD g) * Wz ψ₀ β ((t : ℂ) / 2) g) =
      fun g => ∑ Y : Matrix (Fin n) (Fin n) k, (Fintype.card k : ℂ) ^ (r * iD g) * coY ψ₀ β Y *
        (Fintype.card k : ℂ) ^ ((n + t) * iD (g * nU Y)) := by
    funext g
    unfold Wz
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun Y _ => ?_)
    have e1 : (Fintype.card k : ℂ) ^ (((iD (g * nU Y) : ℂ) - iD g) * (2 * ((t : ℂ) / 2) + n)) *
        (Fintype.card k : ℂ) ^ ((n + t) * iD g) = (Fintype.card k : ℂ) ^ ((n + t) * iD (g * nU Y)) := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hq]
      congr 1
      push_cast
      ring
    have e2 : (Fintype.card k : ℂ) ^ (2 * n * iD g) =
        (Fintype.card k : ℂ) ^ (r * iD g) * (Fintype.card k : ℂ) ^ ((n + t) * iD g) := by
      rw [← pow_add]
      congr 1
      have : 2 * n = r + (n + t) := by omega
      rw [this, add_mul]
    rw [e2, ← e1]
    ring
  unfold cZ
  rw [hnum, hsum]
  exact div_ne_zero (by exact_mod_cast hx.ne') sumG_den_ne
end GlobalTheory.CompanionTheory.Jp.AltPf
