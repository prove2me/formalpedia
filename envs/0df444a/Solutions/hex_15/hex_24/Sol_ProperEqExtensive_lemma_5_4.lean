-- Prove2me | solution 1 for ProperEqExtensive.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:35:47.348183+00:00
-- url     : https://prove2.me/submissions/b6883f66-6f6e-42a7-be70-58aba5b81674

import Theorems.hex_a8.hex_53.Thm_ProperEqExtensive_L54_circuit
import Theorems.hex_1e.hex_25.Thm_ProperEqExtensive_L54_limit_floor_isNFProper

open Filter Topology ProperEqExtensive ProperEqExtensive.L54

theorem solution :
    ∃ A : List Bool → List Bool, CookPvsNP.PolyTimeComputable A ∧
      ∀ Γ : EFG, ∃ (F : Circuit) (t : ℕ), A Γ.enc = encCircuit F ∧
        F.HasShape (1 + Γ.dim + t) (Γ.dim + t) ∧
        F.MapsCube (1 + Γ.dim + t) (Γ.dim + t) ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ v : ℕ → ℝ,
          (∀ k, 1 ≤ k → k < 1 + Γ.dim + t → v k ∈ Set.Icc (0 : ℝ) 1) →
          (∀ o, o < Γ.dim + t → F.outVal (Function.update v 0 ε) o = v (1 + o)) →
          Γ.IsEpsSeqProperEqFloor ε (Γ.unflat v)) ∧
        (∀ sel : ℝ → ℕ → ℝ,
          (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
            (∀ k, 1 ≤ k → k < 1 + Γ.dim + t → sel ε k ∈ Set.Icc (0 : ℝ) 1) ∧
            ∀ o, o < Γ.dim + t → F.outVal (Function.update (sel ε) 0 ε) o = sel ε (1 + o)) →
          ∀ xs : Γ.Profile, MapClusterPt xs (𝓝[>] (0 : ℝ)) (fun ε => Γ.unflat (sel ε)) →
            Γ.IsNFProperEqPoint xs) ∧
        (Γ.IsPolymatrix → F.IsPLInParam 0) := by
  obtain ⟨A, hA, hspec⟩ := circuit
  refine ⟨A, hA, fun Γ => ?_⟩
  obtain ⟨F, t, h1, h2, h3, h4, h5⟩ := hspec Γ
  refine ⟨F, t, h1, h2, h3, h4, ?_, h5⟩
  intro sel hsel xs hxs
  exact limit_floor_isNFProper Γ (fun ε => Γ.unflat (sel ε))
    (fun ε hε hε1 => h4 ε hε hε1 (sel ε) (hsel ε hε hε1).1 (hsel ε hε hε1).2) xs hxs
