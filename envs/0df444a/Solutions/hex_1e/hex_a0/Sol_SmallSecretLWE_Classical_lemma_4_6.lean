-- Prove2me | solution 1 for SmallSecretLWE.Classical.lemma_4_6
-- status  : ACCEPTED   (disprove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:43:19.893844+00:00
-- url     : https://prove2.me/submissions/b3b98fc7-6e66-4a6f-ab54-1bc018f925d4

import Mathlib
import Definitions.hex_c1.hex_09.Def_SmallSecretLWE_Classical_Kikuchi

open SmallSecretLWE.Classical

/-- With `m = 0` the Kikuchi graph `K_l(A)` has no edges at all, so `ν ≡ 0`, every iteration of
Algorithm 1 has probability `0` of any outcome and `alg1ReturnProb = 0 < 1 - δ`. -/
theorem solution : ¬ (∀ {m n q : ℕ} [NeZero q] (k l : ℕ) (A : Matrix (Fin m) (Fin n) (ZMod q))
    (hA : HasKSparseRows k A) (hl₁ : (k + 1) / 2 ≤ l) (hl₂ : l ≤ n) (T : ℕ) (hT : 1 ≤ T)
    (R : ℝ) (hR₀ : 0 ≤ R) (hRq : R < (q : ℝ) / 2) (δ : ℝ) (hδ₀ : 0 < δ) (hδ : δ < 1 / 2),
    1 - δ ≤ alg1ReturnProb A l T R δ (fun x =>
      let G := kikuchi A l
      let u₀ := G.walkVtx x.1 x.2.1 (Fin.last T)
      G.IsWalk x.1 x.2.1 ∧ G.IsWalk x.1 x.2.2 ∧ G.IsGood x.1 x.2.1 ∧ G.IsGood x.1 x.2.2 ∧
        G.IsWalk u₀ (joinWalk x.2.1 x.2.2) ∧
        l1 ((G.walkVtx u₀ (joinWalk x.2.1 x.2.2) (Fin.last (T + T))).val - u₀.val) ≤ R)) := by
  intro h
  set A : Matrix (Fin 0) (Fin 1) (ZMod 2) := 0 with hAdef
  have hcard : Fintype.card (KEdge A 0) = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun e => e.1.1.elim0⟩
  have hnu : ∀ w : KVert 1 2 0, (kikuchi A 0).nu w = 0 := by
    intro w
    simp [MultiDigraph.nu]
  have hiter : ∀ (T L : ℕ) (Q : Option (KVert 1 2 0 × (Fin T → KEdge A 0) × (Fin T → KEdge A 0)) →
      Prop), alg1IterProb A 0 (0 : ℝ) T L Q = 0 := by
    intro T L Q
    refine Finset.sum_eq_zero ?_
    intro w _
    rw [hnu w, zero_mul]
  have key := h (m := 0) (n := 1) (q := 2) 0 0 A (fun i => i.elim0) (by norm_num) (by norm_num)
    1 (le_refl 1) 0 (le_refl 0) (by norm_num) (1 / 4) (by norm_num) (by norm_num)
  rw [alg1ReturnProb] at key
  rw [Finset.sum_eq_zero (fun b _ => by simp [hiter])] at key
  norm_num at key
