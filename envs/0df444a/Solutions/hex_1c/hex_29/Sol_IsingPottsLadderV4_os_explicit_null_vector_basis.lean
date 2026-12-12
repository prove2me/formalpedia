-- Prove2me | solution 1 for IsingPottsLadderV4.os_explicit_null_vector_basis
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:45:22.003406+00:00
-- url     : https://prove2.me/submissions/e64a93af-d15b-47e0-acfa-70915ecb11d3

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH
import Theorems.hex_f7.hex_b5.Thm_IsingPottsLadderV4_os_multitime_gns_nullspace_iff
import Theorems.hex_8b.hex_68.Thm_IsingPottsLadderV4_sumFin_congr
import Theorems.hex_46.hex_02.Thm_IsingPottsLadderV4_sumFin_zero

open IsingPottsLadderV4

theorem solution (Wplus : Bool → Nat → Int) (M k : Nat)
    (hk1 : 1 ≤ k) (hk2 : k < M) (sStar : Bool) :
    osPairing Wplus (osNullVec Wplus sStar k) (osNullVec Wplus sStar k) M = 0 := by
  rw [os_multitime_gns_nullspace_iff]
  have hsum_zero : ∀ s, osBoundaryProj Wplus (osNullVec Wplus sStar k) M s = 0 := by
    intro s
    unfold osBoundaryProj
    by_cases hs : s = sStar
    · subst hs
      have haux : ∀ m, m ≤ M →
          sumFin (fun i => osNullVec Wplus s k s i * Wplus s i) m =
          (if 0 < m then Wplus s k * Wplus s 0 else 0) +
          (if k < m then (-Wplus s 0) * Wplus s k else 0) := by
        intro m hm
        induction m with
        | zero => simp [sumFin]
        | succ m ih =>
          rw [sumFin, ih (by omega)]
          dsimp only [osNullVec]
          by_cases hm0 : m = 0
          · subst hm0
            have hkm : ¬ (k < 1) := by omega
            simp [hkm]
          · by_cases hmk : m = k
            · subst hmk
              have hlt0 : 0 < m := by omega
              have hlt0' : 0 < m + 1 := by omega
              have hnotm : ¬ (m < m) := by omega
              have hltm : m < m + 1 := by omega
              simp only [hm0, ↓reduceIte, hlt0, hlt0', hnotm, hltm]
              omega
            · have hlt0 : 0 < m := by omega
              have hlt0' : 0 < m + 1 := by omega
              by_cases hkm : k < m
              · have hkm' : k < m + 1 := by omega
                simp [hm0, hmk, hlt0, hlt0', hkm, hkm']
              · have hkm' : ¬ (k < m + 1) := by omega
                simp [hm0, hmk, hlt0, hlt0', hkm, hkm']
      rw [haux M (Nat.le_refl M)]
      have h0M : 0 < M := by omega
      simp only [h0M, hk2, ↓reduceIte]
      grind
    · rw [sumFin_congr _ (fun _ => 0) M (fun i _ => by simp [osNullVec, hs])]
      exact sumFin_zero M
  exact ⟨hsum_zero false, hsum_zero true⟩
