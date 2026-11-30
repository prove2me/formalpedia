-- Prove2me | Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdFMapAlgebraMap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdFMapAlgebraMap
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:03:17.929815+00:00
-- url     : https://prove2.me/theorems/8929a883-0d97-5600-b074-a4d18ecf1907
-- title:
--   Id FMap Algebra Map
-- statement:
--   Definitions and structural lemmas for Id FMap Algebra Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdFMapAlgebraMap.lean

import Mathlib
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSub
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
namespace GlobalTheory.LKTorus
variable (L : Type) [Field L] [NumberField L]
def simTA (c : L →ₐ[ℚ] L) : Subgroup (AfE ℚ L)ˣ where
  carrier := {x | ∃ t : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ, x * conjId c x = idF ℚ L t}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s * t, ?_⟩
    rw [map_mul, map_mul, ← hs, ← ht]
    exact mul_mul_mul_comm x y (conjId c x) (conjId c y)
  inv_mem' := by
    rintro x ⟨s, hs⟩
    refine ⟨s⁻¹, ?_⟩
    rw [map_inv, map_inv, ← hs, mul_inv]
def ratT (c : L →ₐ[ℚ] L) : Subgroup (simTA L c) :=
  ((simT ℚ c).map (ratId ℚ L)).subgroupOf (simTA L c)
end GlobalTheory.LKTorus


