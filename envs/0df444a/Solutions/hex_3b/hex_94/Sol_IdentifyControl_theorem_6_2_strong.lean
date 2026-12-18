-- Prove2me | solution 1 for IdentifyControl.theorem_6_2_strong
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:40:55.869455+00:00
-- url     : https://prove2.me/submissions/52a92901-e29c-4e73-9e92-9274a8dccedc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity
import Theorems.hex_0f.hex_4a.Thm_IdentifyControl_set_cover_inapprox
import Theorems.hex_6a.hex_34.Thm_IdentifyControl_SCY_ident_approx_to_setCoverY

set_option autoImplicit false

open IdentifyControl

theorem theorem_6_2_strong_main (hPNP : PneNP) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∀ n₀ : ℕ, ¬ ∃ A : List Sym → List Sym, CookPvsNP.PolyTimeComputable A ∧
      ∀ I : ExplicitInst, ∃ S : Finset (Fin I.m), A I.enc = encSet S ∧
        IsIdentifying I.toSet S ∧
        (n₀ ≤ I.card → ∀ S' : Finset (Fin I.m), IsIdentifying I.toSet S' →
          (S.card : ℝ) ≤ c * Real.log I.card * S'.card) := by
  intro n₀ ⟨A, hA, hspec⟩
  have happ := SCY.ident_approx_to_setCoverY c hc hc1 n₀ A hA hspec
  have heq : (fun n : ℕ => (1 + c) / 2 * Real.log n) = (fun n : ℕ => (1 - (1 - c) / 2) * Real.log n) := by
    funext n; ring
  rw [heq] at happ
  exact set_cover_inapprox hPNP ((1 - c) / 2) (by linarith) happ

theorem solution (hPNP : PneNP) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∀ n₀ : ℕ, ¬ ∃ A : List Sym → List Sym, CookPvsNP.PolyTimeComputable A ∧
      ∀ I : ExplicitInst, ∃ S : Finset (Fin I.m), A I.enc = encSet S ∧
        IsIdentifying I.toSet S ∧
        (n₀ ≤ I.card → ∀ S' : Finset (Fin I.m), IsIdentifying I.toSet S' →
          (S.card : ℝ) ≤ c * Real.log I.card * S'.card) :=
  theorem_6_2_strong_main hPNP c hc hc1
