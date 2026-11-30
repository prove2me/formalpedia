-- Prove2me | solution 1 for MetricTSPSublinear.claim_8_14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:54:52.852596+00:00
-- url     : https://prove2.me/submissions/d1a7f224-3584-4cfa-b3c5-ea17e54e72eb

import Mathlib
import Definitions.hex_40.hex_93.Def_MTSPR_MATH1

open scoped Classical

theorem solution {V ι : Type} [Fintype V] [Fintype ι] (T : MTSP814.RTree V) (d : V → V → ℝ) (hsymm : ∀ u v, d u v = d v u)
    (w : V → ℝ) (hw : ∀ x, x ≠ T.root → w x = d x (T.par x))
    (σ : ℝ) (hσ : 0 < σ) (m : V → ℕ)
    (hUw : ∀ x, x ≠ T.root → σ * m x ≤ w x)
    (hUd : ∀ u v, σ * (T.dist m u v : ℝ) ≤ d u v)
    (F : ι → Finset V) (hF : Pairwise fun i j => Disjoint (F i) (F j)) (o : ι → V)
    (ho : ∀ j, o j ∈ F j) (hFpar : ∀ j, ∀ x ∈ F j, x ≠ o j → T.par x ∈ F j)
    (hFo : ∀ j, ∀ x ∈ F j, T.IsAnc (o j) x)
    (H : Finset V) (hHup : ∀ x ∈ H, T.par x ≠ T.root → T.par x ∈ H)
    (hH1 : ∀ x, x ≠ T.root → x ∉ H → ∃ j, x ∈ F j ∧ x ≠ o j)
    (hH2 : ∀ j z, z ∉ F j → T.par z ∈ F j → T.up (o j) (T.par z) ⊆ H)
    (N : ι → V → ℕ) (hN0 : ∀ j x, (x ∈ F j → x = o j) → N j x = 0)
    (htw : ∀ j x, x ≠ T.root → σ * N j x ≤ w x)
    (hadm : ∀ j, ∀ v ∈ F j, ∀ x ∉ F j, σ * ((∑ y ∈ T.up (o j) v, N j y : ℕ) : ℝ) ≤ d v x) :
    ∃ y : ι × V × ℕ → ℝ, (∀ s, 0 ≤ y s ∧ y s ≤ 1) ∧
      (∀ s ∈ MTSP814.allSegs N, ∀ s' ∈ MTSP814.allSegs N,
        MTSP814.Conflict T d σ F o N s s' → 1 ≤ y s + y s') ∧
      σ * ∑ s ∈ MTSP814.allSegs N, y s ≤
        (∑ j, ∑ x ∈ H, σ * N j x) / 2 + 3 * ∑ x ∈ Finset.univ.erase T.root, (w x - σ * m x) :=
  MTSP814.claim_8_14 T d hsymm w hw σ hσ m hUw hUd F hF o ho hFpar hFo H hHup hH1 hH2 N hN0 htw hadm
