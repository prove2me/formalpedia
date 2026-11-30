-- Prove2me | solution 1 for SmallGainISS.OmegaPath.lemma_8_7
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T17:41:03.191439+00:00
-- url     : https://prove2.me/submissions/be7a10c0-4694-48f8-b060-7b76a34a0c78

import Definitions.hex_50.hex_c4.Def_SmallGainISS_OmegaPath_GainOperator
import Mathlib.Logic.Function.Iterate


open scoped NNReal
open Filter Topology
namespace SmallGainISS.OmegaPath

/-- Lemma 8.7 (p. 23). Let `T : ℝⁿ₊ → ℝⁿ₊` be continuous and monotone
(the standing assumption of §8.1, p. 22) and `D = diag(ρ)`, `ρ ∈ 𝒦∞`, `ρ > id`.
(i) `Tᵏ⁺¹(Ψ) ⊂ Tᵏ(Ψ)` for all `k ≥ 0`;
(ii) if `T(v) < T(w)` whenever `v < w`, then `Ψ(D ∘ T) ∩ {s > 0} ⊂ Ω(T)` and
`Ψ(T ∘ D) ∩ {s > 0} ⊂ Ω(T)`. -/
theorem _root_.solution {n : ℕ} (T : (Fin n → ℝ≥0) → (Fin n → ℝ≥0)) (hT : Monotone T)
    (hcont : Continuous T)
    (ρ : ℝ≥0 → ℝ≥0) (hρ : SmallGainISS.Lyapunov.IsKInf ρ) (hρid : GtId ρ) :
    (∀ k : ℕ, T^[k + 1] '' Psi T ⊆ T^[k] '' Psi T) ∧
    (StrictlyIncreasingOp T →
      Psi (diagOp ρ ∘ T) ∩ {s | SPos s} ⊆ SmallGainISS.Lyapunov.Omega T ∧
      Psi (T ∘ diagOp ρ) ∩ {s | SPos s} ⊆ SmallGainISS.Lyapunov.Omega T) := by
  classical
  constructor
  · intro k x hx
    obtain ⟨s,hs,rfl⟩ := hx
    refine ⟨T s,hT hs,?_⟩
    exact (Function.iterate_succ_apply T k s).symm
  · intro hstrict
    constructor
    · intro s hs i
      have hle : ρ (T s i) ≤ s i := hs.1 i
      change T s i < s i
      by_cases hz : T s i = 0
      · rw [hz]
        exact hs.2 i
      · exact (hρid _ (lt_of_le_of_ne zero_le (Ne.symm hz))).trans_le hle
    · intro s hs
      have hlt : SmallGainISS.Lyapunov.SLt s (diagOp ρ s) := fun i => hρid _ (hs.2 i)
      exact fun i => (hstrict _ _ hlt i).trans_le (hs.1 i)


end SmallGainISS.OmegaPath
