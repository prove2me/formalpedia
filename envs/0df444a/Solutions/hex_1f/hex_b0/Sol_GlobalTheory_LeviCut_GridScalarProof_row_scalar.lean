-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridScalarProof.row_scalar
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:28:40.927641+00:00
-- url     : https://prove2.me/submissions/fb6bd900-2632-4d94-a4f9-26a71b25308f

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
import Theorems.hex_b0.hex_82.Thm_GlobalTheory_LeviCut_GridScalarProof_kill_pow
import Theorems.hex_7c.hex_f5.Thm_GlobalTheory_LeviCut_GridScalarProof_rowP_mem
import Theorems.hex_7e.hex_fc.Thm_GlobalTheory_LeviCut_GridScalarProof_step
import Theorems.hex_c1.hex_ce.Thm_GlobalTheory_LeviCut_GridScalarProof_van_union
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]
theorem solution (hS : StepScalar) {a b K : ℕ} {e : ℕ → ℕ → Module.End ℚ V} {lam : ℕ → ℤ} {v : V}
    {φ : V →ₗ[ℚ] ℚ} (he : GlRel (a + b) e) (hD : Dom (a + b) e lam) (hv : IsWt (a + b) e lam v)
    (hij : ∀ i j : ℕ, i < j → j < a + b → e i j v = 0 ∧ (∀ x, φ (e j i x) = 0) ∧ lam j ≤ lam i ∧ lam i ≤ lam j + K)
    {i : ℕ} (hia : i < a) {U : Module.End ℚ V} (hU : U ∈ vanSub (a + b) e lam (Finset.Ico i a)) :
    ∀ n s, s + n = a + b → a ≤ s →
      φ (rowP (fun c d => adj (e c d)) K i s n U v) *
        ∏ j ∈ Finset.Ico s (a + b), (((lam i - lam j + (j : ℤ) - (i : ℤ) : ℤ)) : ℚ) = φ (U v) := by
  intro n
  induction n with
  | zero =>
    intro s hs _
    have : s = a + b := by omega
    subst this
    simp [rowP]
  | succ n ih =>
    intro s hs has
    have hsN : s < a + b := by omega
    have hWmem : rowP (fun c d => adj (e c d)) K i (s + 1) n U ∈
        vanSub (a + b) e lam (Finset.Ico i a ∪ Finset.Ico (s + 1) (a + b)) := by
      refine rowP_mem he (by omega) (by omega) ?_ K U (van_union hD (by omega) (by omega) hU)
      intro j h1 h2
      simp only [Finset.mem_union, Finset.mem_Ico]
      omega
    have hrow : rowP (fun c d => adj (e c d)) K i s (n + 1) U =
        rootP (fun c d => adj (e c d)) K i s (rowP (fun c d => adj (e c d)) K i (s + 1) n U) := by
      simp only [rowP, List.range'_succ, List.map_cons, List.prod_cons, Module.End.mul_apply]
    obtain ⟨hE, hφ, hl1, hl2⟩ := hij i s (by omega) hsN
    have hst := step hS he (by omega : i < s) hsN hv hE hφ hl1 hl2
      (kill_pow he (by omega) hsN (by simp only [Finset.mem_union, Finset.mem_Ico]; omega)
        (by simp only [Finset.mem_union, Finset.mem_Ico]; omega) hv hWmem)
    rw [hrow, Finset.prod_eq_prod_Ico_succ_bot hsN, ← mul_assoc, hst]
    exact ih (s + 1) (by omega) (by omega)
