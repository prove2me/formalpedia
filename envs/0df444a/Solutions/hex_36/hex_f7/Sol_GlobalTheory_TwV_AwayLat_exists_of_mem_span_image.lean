-- Prove2me | solution 1 for GlobalTheory.TwV.AwayLat.exists_of_mem_span_image
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T07:45:56.982815+00:00
-- url     : https://prove2.me/submissions/f4562680-2cbc-4bcf-a606-1b039b72ab99

import Mathlib
set_option maxHeartbeats 400000

open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (iE : K ≃+* K') {m : ℕ}

theorem solution (N : Submodule (𝓞 K) (Fin m → K)) (z : Fin m → K')
    (hz : z ∈ Submodule.span (𝓞 K') ((fun (x : Fin m → K) (i : Fin m) => iE (x i)) '' (N : Set (Fin m → K)))) :
    ∃ w ∈ N, (fun i => iE (w i)) = z := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨w, hw, rfl⟩
  | zero => exact ⟨0, N.zero_mem, by funext i; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨w1, hw1, rfl⟩ := hx
    obtain ⟨w2, hw2, rfl⟩ := hy
    exact ⟨w1 + w2, N.add_mem hw1 hw2, by funext i; simp⟩
  | smul a x _ hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    have hint : IsIntegral ℤ (iE.symm (a : K')) := by
      have := (a.2 : IsIntegral ℤ (a : K'))
      exact this.map (iE.symm : K' →+* K).toIntAlgHom
    have hmem : iE.symm (a : K') ∈ integralClosure ℤ K := hint
    refine ⟨(⟨iE.symm (a : K'), hmem⟩ : 𝓞 K) • w, N.smul_mem _ hw, ?_⟩
    funext i
    show iE ((iE.symm (a : K')) * w i) = (a : K') * iE (w i)
    simp

