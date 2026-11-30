-- Prove2me | Definitions.hex_87.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobQFixedMemRange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobQFixedMemRange
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-30T15:48:39.167804+00:00
-- url     : https://prove2.me/theorems/8722befa-3251-5ad5-95e8-95ba88b80144
-- title:
--   Frob QFixed Mem Range
-- statement:
--   Definitions and structural lemmas for Frob QFixed Mem Range, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobQFixedMemRange.lean

import Mathlib
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_59.hex_d4.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtC
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtD
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Theorems.hex_04.hex_11.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteDimensional_Kn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField GlobalTheory.LKRes
namespace GlobalTheory.LKRes
variable (p : ℕ) [Fact p.Prime]
noncomputable def frobQEquiv (r : ℕ) (hr : 0 < r) : Qr p r ≃ₐ[ℚ_[p]] Qr p r :=
  haveI : FiniteDimensional ℚ_[p] (Qr p r) := finiteDimensional_Kn p (Q0 p) inferInstance hr
  AlgEquiv.ofBijective (frobQ p r)
    ((frobQ p r).toLinearMap.injective_iff_surjective.mp (frobQ p r).toRingHom.injective |>
      fun hs => ⟨(frobQ p r).toRingHom.injective, hs⟩)
end GlobalTheory.LKRes


