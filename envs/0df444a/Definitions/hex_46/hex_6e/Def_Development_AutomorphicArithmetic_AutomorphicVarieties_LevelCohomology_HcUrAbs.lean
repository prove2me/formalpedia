-- Prove2me | Definitions.hex_46.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcUrAbs
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcUrAbs
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:01:11.050601+00:00
-- url     : https://prove2.me/theorems/466ef90e-c7cf-59f8-95ae-fe8f292e6587
-- title:
--   Hc Ur Abs
-- statement:
--   Definitions and structural lemmas for Hc Ur Abs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/HcUrAbs.lean

import Definitions.hex_32.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDefs
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.X
namespace UpperTheory.V.X.UnramifiedH1RankEqH0
variable {k D M : Type} [Field k] [Group D] [AddCommGroup M] [Module k M]
def NI (ρ : Representation k D M) (I : Subgroup D) : Submodule k M where
  carrier := {m | ∀ s ∈ I, ρ s m = m}
  zero_mem' := fun s _ => map_zero _
  add_mem' := fun {a b} ha hb s hs => by rw [map_add, ha s hs, hb s hs]
  smul_mem' c a ha s hs := by rw [map_smul, ha s hs]
variable [TopologicalSpace D] [IsTopologicalGroup D]
variable [TopologicalSpace M] [DiscreteTopology M]
def Z0 (ρ : Representation k D M) (I : Subgroup D) : Submodule k (Z1 ρ) where
  carrier := {z | ∀ s ∈ I, z.1 s = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {a b} ha hb s hs => by
    change a.1 s + b.1 s = 0
    rw [ha s hs, hb s hs, add_zero]
  smul_mem' c a ha s hs := by
    change c • a.1 s = 0
    rw [ha s hs, smul_zero]
end UpperTheory.V.X.UnramifiedH1RankEqH0


