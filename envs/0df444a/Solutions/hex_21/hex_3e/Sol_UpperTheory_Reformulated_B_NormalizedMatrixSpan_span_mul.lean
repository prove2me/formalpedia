-- Prove2me | solution 1 for UpperTheory.Reformulated.B.NormalizedMatrixSpan.span_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:30:36.699538+00:00
-- url     : https://prove2.me/submissions/17d19594-cc22-427f-9446-132b956571ea

import Mathlib
import Definitions.hex_b0.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormalizedMatrixSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.NormalizedMatrixSpan
theorem _root_.solution :
    ∀ {Γ C : Type} [inst : Group Γ] [inst_1 : Field C] {N : ℕ} (ρ : Γ →* GL (Fin N) C)
      (A : Subalgebra C (UpperTheory.Reformulated.B.NormalizedMatrixSpan.Mat C N)),
      UpperTheory.Reformulated.B.NormalizedMatrixSpan.Normd ρ A →
        ∀ (x y : UpperTheory.Reformulated.B.NormalizedMatrixSpan.Mat C N),
          x ∈ Submodule.span C (UpperTheory.Reformulated.B.NormalizedMatrixSpan.gens ρ A) →
            y ∈ Submodule.span C (UpperTheory.Reformulated.B.NormalizedMatrixSpan.gens ρ A) → x * y ∈ Submodule.span C (UpperTheory.Reformulated.B.NormalizedMatrixSpan.gens ρ A) := by
  intro Γ C _ _ N ρ A hA x y hx hy
  have h := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨a, ha, g, rfl⟩, _, ⟨b, hb, k, rfl⟩, rfl⟩
  refine ⟨a * ((ρ g : Matrix (Fin N) (Fin N) C) * b * (ρ g⁻¹ : Matrix (Fin N) (Fin N) C)),
    A.mul_mem ha (hA g b hb), g * k, ?_⟩
  have e : (ρ g⁻¹ : Matrix (Fin N) (Fin N) C) * (ρ (g * k) : Matrix (Fin N) (Fin N) C)
      = (ρ k : Matrix (Fin N) (Fin N) C) := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel_left]
  simp only [mul_assoc, e]
end UpperTheory.Reformulated.B.NormalizedMatrixSpan
