-- Prove2me | Definitions.hex_42.hex_55.Def_Development_EtaleCohomology_DivisorCycles_BigCorner2
-- name    : Development_EtaleCohomology_DivisorCycles_BigCorner2
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:48:32.767743+00:00
-- url     : https://prove2.me/theorems/425513a5-cc77-508d-bf0b-ba271d9a56de
-- title:
--   Big Corner2
-- statement:
--   Definitions and structural lemmas for Big Corner2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/BigCorner2.lean

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_b0.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormalizedMatrixSpan
import Theorems.hex_21.hex_3e.Thm_UpperTheory_Reformulated_B_NormalizedMatrixSpan_span_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
namespace LateralTheory.DivDb.BigCorner₂
open LateralTheory.DivDb
variable {Γ C : Type} [Group Γ] [Field C] {N n : ℕ}
def gens (ρ : Γ →* GL (Fin N) C) (A : Subalgebra C (Mat C N)) : Set (Mat C N) :=
  {x | ∃ a ∈ A, ∃ g, x = a * (ρ g : Mat C N)}
lemma rone (ρ : Γ →* GL (Fin N) C) : (ρ 1 : Mat C N) = 1 := by simp
lemma span_mul (ρ : Γ →* GL (Fin N) C) (A : Subalgebra C (Mat C N)) (hN : Normd ρ A)
    (x y : Mat C N) (hx : x ∈ Submodule.span C (gens ρ A)) (hy : y ∈ Submodule.span C (gens ρ A)) :
    x * y ∈ Submodule.span C (gens ρ A) :=
  _root_.UpperTheory.Reformulated.B.NormalizedMatrixSpan.span_mul ρ A hN x y hx hy
lemma one_mem_span (ρ : Γ →* GL (Fin N) C) (A : Subalgebra C (Mat C N)) :
    (1 : Mat C N) ∈ Submodule.span C (gens ρ A) :=
  Submodule.subset_span ⟨1, A.one_mem, 1, by rw [rone, one_mul]⟩
noncomputable def RR (ρ : Γ →* GL (Fin N) C) (A : Subalgebra C (Mat C N)) (hN : Normd ρ A) :
    Subalgebra C (Mat C N) :=
  (Submodule.span C (gens ρ A)).toSubalgebra (one_mem_span ρ A) (span_mul ρ A hN)
end LateralTheory.DivDb.BigCorner₂


