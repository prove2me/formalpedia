-- Prove2me | solution 1 for QIPCPQMA.lemma_6_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:47:31.421059+00:00
-- url     : https://prove2.me/submissions/9ddf0921-155b-41ae-95fb-7762e90ed3a7

import Definitions.hex_f5.hex_77.Def_QIPCPQMA_Setup

namespace Sol
open Matrix QIPCPQMA

theorem l64 (C : CodeSetup) (W : PauliBasis) (u v : F2Vec C.M)
    (hu : C.H W *ᵥ u = 0) (hv : C.H W *ᵥ v = 0) (huv : (hamming u v : ℕ∞) < C.dW W) :
    C.K W *ᵥ u = C.K W *ᵥ v := by
  have hw0 : C.H W *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, hu, hv, sub_zero]
  have hmem : (u - v) ∈ Set.range (fun y => (C.H' W)ᵀ *ᵥ y) := by
    by_contra hn
    have : C.dW W ≤ (hw (u - v) : ℕ∞) := by
      unfold CodeSetup.dW dqW
      exact iInf₂_le (u - v) ⟨hw0, hn⟩
    exact absurd huv (not_lt.2 this)
  obtain ⟨y, hy⟩ := hmem
  have hK : C.K W * (C.H' W)ᵀ = 0 := by
    cases W
    · exact C.logical.2.2.2.2.2.2.2.1
    · exact C.logical.2.2.2.2.2.2.2.2
  have : C.K W *ᵥ (u - v) = 0 := by
    rw [← hy]; simp only []; rw [Matrix.mulVec_mulVec, hK, Matrix.zero_mulVec]
  rw [Matrix.mulVec_sub] at this; exact sub_eq_zero.1 this

theorem l65 (C : CodeSetup) (W : PauliBasis) (p : F2Vec C.M)
    (hp : BelowEtaD (C.η W) (C.dW W) (hw p)) (v : F2Vec (C.BW W)) :
    C.K W *ᵥ (C.E W *ᵥ C.D W (p + C.E W *ᵥ v)) = C.K W *ᵥ (C.E W *ᵥ v) := by
  have hgen : IsGenerator (C.H W) (C.E W) := by
    cases W
    · exact C.genX
    · exact C.genZ
  have hloc : IsLocalDecoder (C.H W) (C.H' W) (C.E W) (C.D W) (C.η W) := by
    cases W
    · exact C.locX
    · exact C.locZ
  obtain ⟨hη, hl⟩ := hloc
  have h1 := hl p v hp
  apply l64 C W _ _ (hgen.1 _) (hgen.1 _)
  have hham : hamming (C.E W *ᵥ C.D W (p + C.E W *ᵥ v)) (C.E W *ᵥ v)
      = hw (C.E W *ᵥ v + C.E W *ᵥ C.D W (C.E W *ᵥ v + p)) := by
    unfold hamming; congr 1
    rw [add_comm p]
    ext i; simp only [Pi.sub_apply, Pi.add_apply]; rw [CharTwo.sub_eq_add, add_comm]
  rw [hham, ← ENat.toENNReal_lt, ENat.toENNReal_coe]
  unfold BelowEtaD at hp
  calc ((hw (C.E W *ᵥ v + C.E W *ᵥ C.D W (C.E W *ᵥ v + p)) : ℕ) : ENNReal)
      = ENNReal.ofReal (hw (C.E W *ᵥ v + C.E W *ᵥ C.D W (C.E W *ᵥ v + p)) : ℕ) :=
        (ENNReal.ofReal_natCast _).symm
    _ ≤ ENNReal.ofReal ((hw p : ℝ) / C.η W) := ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal (hw p) / ENNReal.ofReal (C.η W) := ENNReal.ofReal_div_of_pos hη
    _ < _ := by
        rw [ENNReal.div_lt_iff (Or.inl (by simpa using hη)) (Or.inl ENNReal.ofReal_ne_top)]
        rwa [mul_comm]

end Sol

open Matrix QIPCPQMA in
theorem solution (C : CodeSetup) (W : PauliBasis) (p : F2Vec C.M)
    (hp : BelowEtaD (C.η W) (C.dW W) (hw p)) (v : F2Vec (C.BW W)) :
    C.K W *ᵥ (C.E W *ᵥ C.D W (p + C.E W *ᵥ v)) = C.K W *ᵥ (C.E W *ᵥ v) := Sol.l65 C W p hp v
