-- Prove2me | Definitions.hex_bf.hex_b4.Def_Chemotaxis_Paper1_WaveRotheHelly
-- name    : Chemotaxis_Paper1_WaveRotheHelly
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:50:00.062986+00:00
-- url     : https://prove2.me/theorems/bfb414fe-4ce5-5acb-a837-f9123662a785
-- title:
--   Diagonal subsequence convergence on rational points
-- statement:
--   Let $(g_n)_{n\in\mathbb N}$ be a sequence of real-valued functions on $\mathbb R$ uniformly bounded in $[-\Lambda,\Lambda]$. There exist a strictly increasing subsequence index map $\sigma\colon\mathbb N\to\mathbb N$ and a function $f_0\colon\mathbb Q\to\mathbb R$ such that
--   $$
--   \lim_{n\to\infty}g_{\sigma(n)}(q)=f_0(q)\qquad\text{for every }q\in\mathbb Q.
--   $$
--
--   The result supplies one subsequence with simultaneous pointwise convergence on the rational grid.
-- source:
--   Chemotaxis/Paper1/WaveRotheHelly.lean, lines 55-80, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter Topology Set
namespace Chemotaxis.Paper1
/-- **Diagonal extraction (Tychonoff seq-compactness packaging).**
From a uniformly `[-Λ,Λ]`-bounded sequence `gs`, there is a `StrictMono`
subsequence `φ` together with a limit-on-rationals `f₀ : ℚ → ℝ` such that
`gs (φ n) q → f₀ q` for every rational `q`.  This is the genuine Cantor diagonal,
realised as the sequential compactness of the cube `[-Λ,Λ]^ℚ`. -/
theorem helly_rational_diagonal {Λ : ℝ}
    (gs : ℕ → ℝ → ℝ) (hB : ∀ k x, |gs k x| ≤ Λ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f₀ : ℚ → ℝ,
      ∀ q : ℚ, Tendsto (fun n => gs (φ n) (q : ℝ)) atTop (𝓝 (f₀ q)) := by
  -- the compact Tychonoff cube `[-Λ,Λ]^ℚ`
  set S : Set (ℚ → ℝ) := Set.pi univ (fun _ : ℚ => Icc (-Λ) Λ) with hS
  have hScompact : IsCompact S := isCompact_univ_pi (fun _ => isCompact_Icc)
  -- iterate `k` as a point of the cube
  set F : ℕ → (ℚ → ℝ) := fun k q => gs k (q : ℝ) with hF
  have hFmem : ∀ k, F k ∈ S := by
    intro k q _
    have hk := hB k (q : ℝ)
    rw [abs_le] at hk
    exact ⟨hk.1, hk.2⟩
  -- sequential compactness extracts the diagonal subsequence
  obtain ⟨f₀, _hf₀S, φ, hφ, hconv⟩ := hScompact.isSeqCompact hFmem
  refine ⟨φ, hφ, f₀, ?_⟩
  -- product-topology convergence is pointwise convergence at each rational
  have hpt := (tendsto_pi_nhds (f := F ∘ φ) (g := f₀) (u := atTop)).1 hconv
  intro q
  exact hpt q
end Chemotaxis.Paper1
end


