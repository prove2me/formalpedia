-- Prove2me | Definitions.hex_31.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_Window
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_Window
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:37:03.569133+00:00
-- url     : https://prove2.me/theorems/319c9aab-37d2-5982-881c-be6a1560b46d
-- title:
--   Window
-- statement:
--   Definitions and structural lemmas for Window, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/Window.lean

import Definitions.hex_d3.hex_57.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_WindowOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.Lit.Dr
variable {Γ V S : Type} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
def stab (G : Geo Γ V S d) (s : S) : Subgroup Γ where
  carrier := {γ | G.σ γ s = s}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [map_mul, Equiv.Perm.mul_apply, hb, ha]
  inv_mem' {a} ha := by
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, ha]
def geoStab (G : Geo Γ V S d) (s : S) : Geo (stab G s) V Unit d where
  ρ := G.ρ.comp (stab G s).subtype
  σ := 1
  ξ := 1
  Y := G.Y
  isOpen := G.isOpen
  maps γ := G.maps γ.1
end UpperTheory.V.Lit.Dr


