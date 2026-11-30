-- Prove2me | Definitions.hex_6f.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_RepEigCompl
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_RepEigCompl
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:30:29.080304+00:00
-- url     : https://prove2.me/theorems/6f94f42b-00c7-4c18-a835-0362cf7fd742
-- title:
--   Rep Eig Compl
-- statement:
--   Definitions and structural lemmas for Rep Eig Compl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/RepEigCompl.lean

import Definitions.hex_1e.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_TopLeCopiesSelf
import Definitions.hex_eb.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_RepAvg
import Theorems.hex_19.hex_0b.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_piRep_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.piRep_apply


set_option autoImplicit false
open GlobalTheory.PRep Matrix UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
open scoped ComplexOrder
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
section SlopeTestRemainingChoices
variable {k H V : Type} [Field k] [Group H] [AddCommGroup V] [Module k V]
def ecStab (T : Representation k H V) (v : V) : Subgroup H where
  carrier := {g | T g v = v}
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq, map_mul, Module.End.mul_apply] at *
    rw [hy, hx]
  one_mem' := by simp
  inv_mem' := by
    intro x hx
    simp only [Set.mem_setOf_eq] at *
    conv_lhs => rw [← hx]
    rw [← Module.End.mul_apply, ← map_mul]
    simp
variable {G : Type} [Group G]
def ecTw (ρ : Representation k G V) (K : Subgroup G) (χ : K →* kˣ) : Representation k K V where
  toFun x := (((χ x)⁻¹ : kˣ) : k) • ρ x
  map_one' := by simp
  map_mul' a b := by
    ext v
    simp [smul_smul, mul_comm]
end SlopeTestRemainingChoices
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite


