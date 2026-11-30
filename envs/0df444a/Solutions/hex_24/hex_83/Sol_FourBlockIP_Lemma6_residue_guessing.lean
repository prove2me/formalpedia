-- Prove2me | solution 1 for FourBlockIP.Lemma6.residue_guessing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:09:52.380155+00:00
-- url     : https://prove2.me/submissions/9e66a35f-7840-49b5-a27e-7eb4768671f3

import Mathlib

theorem solution {p M : ℕ} (hM : 1 ≤ M) (F : (Fin p → ℤ) → EReal) :
    (⨅ y, F y) = ⨅ (r : Fin p → Fin M), ⨅ (v : Fin p → ℤ), F (fun i => ((r i : ℕ) : ℤ) + (M : ℤ) * v i) := by
  apply le_antisymm
  · refine le_iInf (fun r => le_iInf (fun v => iInf_le _ _))
  · refine le_iInf (fun y => ?_)
    have hMz : (0 : ℤ) < M := by exact_mod_cast hM
    let r : Fin p → Fin M := fun i => ⟨(y i % (M : ℤ)).toNat, by
      have h0 := Int.emod_nonneg (y i) hMz.ne'
      have h1 := Int.emod_lt_of_pos (y i) hMz
      omega⟩
    let v : Fin p → ℤ := fun i => y i / (M : ℤ)
    have hy : (fun i => ((r i : ℕ) : ℤ) + (M : ℤ) * v i) = y := by
      funext i
      have h0 := Int.emod_nonneg (y i) hMz.ne'
      simp only [r, v, Int.toNat_of_nonneg h0]
      have := Int.emod_add_mul_ediv (y i) (M : ℤ)
      linarith
    calc (⨅ r : Fin p → Fin M, ⨅ v : Fin p → ℤ, F (fun i => ((r i : ℕ) : ℤ) + (M : ℤ) * v i))
        ≤ ⨅ v' : Fin p → ℤ, F (fun i => ((r i : ℕ) : ℤ) + (M : ℤ) * v' i) := iInf_le _ r
      _ ≤ F (fun i => ((r i : ℕ) : ℤ) + (M : ℤ) * v i) := iInf_le _ v
      _ = F y := by rw [hy]
