-- Prove2me | solution 1 for DCPSim.proposition_8
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:47:48.88796+00:00
-- url     : https://prove2.me/submissions/8f61b43b-011a-4406-b6e8-de04a2715351

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

open DCPSim

/-- arXiv:2610.06811v1, Proposition 8, p. 14. Let a set `S` of matrices stabilize `ψ` and let `U`
be unitary. Then `USU^† = {UgU^† : g ∈ S}` stabilizes `Uψ`, and `dim Fix(S) = dim Fix(USU^†)`. -/
theorem solution {n : ℕ} (ψ : Bits n → ℂ) (S : Set (Mat n))
    (hS : ∀ L ∈ S, L.mulVec ψ = ψ) (U : Mat n) (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ) :
    (∀ L ∈ S, (U * L * star U).mulVec (U.mulVec ψ) = U.mulVec ψ) ∧
      Module.finrank ℂ (FixSet S) = Module.finrank ℂ (FixSet ((fun L => U * L * star U) '' S)) := by
  have h1 : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  have h2 : U * star U = 1 := Unitary.mul_star_self_of_mem hU
  refine ⟨?_, ?_⟩
  · intro L hL
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      h1, Matrix.mul_one, ← Matrix.mulVec_mulVec, hS L hL]
  · let E : (Bits n → ℂ) ≃ₗ[ℂ] (Bits n → ℂ) :=
      { toFun := fun v => U.mulVec v
        invFun := fun v => (star U).mulVec v
        map_add' := fun a b => Matrix.mulVec_add _ _ _
        map_smul' := fun c a => Matrix.mulVec_smul _ _ _
        left_inv := fun v => by
          show (star U).mulVec (U.mulVec v) = v
          rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
        right_inv := fun v => by
          show U.mulVec ((star U).mulVec v) = v
          rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] }
    have hmap : (FixSet S).map (E : (Bits n → ℂ) →ₗ[ℂ] (Bits n → ℂ)) =
        FixSet ((fun L => U * L * star U) '' S) := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        rintro _ ⟨L, hL, rfl⟩
        show (U * L * star U).mulVec (U.mulVec v) = U.mulVec v
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
          h1, Matrix.mul_one, ← Matrix.mulVec_mulVec, hv L hL]
      · intro hw
        refine ⟨(star U).mulVec w, ?_, ?_⟩
        · intro L hL
          have hw' := hw (U * L * star U) ⟨L, hL, rfl⟩
          have : L.mulVec ((star U).mulVec w) = (star U).mulVec ((U * L * star U).mulVec w) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
              h1, Matrix.one_mul]
          rw [this, hw']
        · show U.mulVec ((star U).mulVec w) = w
          rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    rw [← hmap, LinearEquiv.finrank_map_eq]
