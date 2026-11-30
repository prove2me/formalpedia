-- Prove2me | solution 1 for GlobalTheory.MirTower.exists_eq_colGen_mul_blkU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:06:13.176133+00:00
-- url     : https://prove2.me/submissions/87c726f2-56ae-46e0-8fa3-6c0504fcfeb3

import Mathlib
import Definitions.hex_14.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerLawUpperTriangularUnipotentAdelic
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Theorems.hex_0c.hex_43.Thm_GlobalTheory_MirTower_blkU_apply
import Theorems.hex_54.hex_9f.Thm_GlobalTheory_MirTower_exists_peel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.MirTower
variable {R : Type} [CommRing R] {a : ℕ}
namespace GlobalTheory.MirTower
theorem _root_.solution {n : ℕ} {u : GL (Fin a) R} (hu : u ∈ lateU R a n) :
    ∃ v ∈ colGen R a (n + 1), ∃ y : UnipotentBlockColumnIndex a n n → R, u = v * blkU y := by
  obtain ⟨v, hv, g₀, hg₀, rfl, h1, h2⟩ := exists_peel (Nat.le_succ n) hu.1
  refine ⟨v, hv, fun t => g₀.val t.1.1 t.1.2, ?_⟩
  congr 1
  ext i k
  rw [blkU_apply]
  split_ifs with h
  · rw [Matrix.one_apply_ne (fun e => by rw [e] at h; omega), zero_add]
  · rw [add_zero]
    rcases lt_trichotomy (k : ℕ) n with hk | hk | hk
    · rw [h2 i k (by omega)]; exact hu.2 i k hk
    · exact hg₀ i k (by omega) (by change (k : ℕ) ≤ i; omega)
    · exact h1 i k hk
end GlobalTheory.MirTower
