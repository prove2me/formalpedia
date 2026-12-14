-- Prove2me | solution 1 for DCPSim.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:29:21.669609+00:00
-- url     : https://prove2.me/submissions/cb47620e-079f-4ae5-a1d0-1df2eb4aa94e

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

open DCPSim

/-- arXiv:2610.06811v1, Proposition 4, p. 9. For any groups `G, H ≤ D_n`, `Fix(G) = Fix(H)` iff
their stabilizing closures coincide, `Ḡ = H̄`. -/
theorem solution {n : ℕ} (G H : Subgroup (Mat n)ˣ) (hG : G ≤ DCPGroup n)
    (hH : H ≤ DCPGroup n) :
    FixG G = FixG H ↔ stabClosure G = stabClosure H := by
  constructor
  · intro h
    unfold stabClosure
    rw [h]
  · intro h
    have key : ∀ A B : Subgroup (Mat n)ˣ, A ≤ DCPGroup n → stabClosure A = stabClosure B →
        FixG B ≤ FixG A := by
      intro A B hA hAB v hv
      rintro _ ⟨g, hg, rfl⟩
      have hg' : g ∈ stabClosure A := by
        refine Subgroup.mem_inf.mpr ⟨hA hg, ?_⟩
        intro w hw
        exact hw _ ⟨g, hg, rfl⟩
      rw [hAB] at hg'
      exact (Subgroup.mem_inf.mp hg').2 v hv
    exact le_antisymm (key H G hH h.symm) (key G H hG h)
