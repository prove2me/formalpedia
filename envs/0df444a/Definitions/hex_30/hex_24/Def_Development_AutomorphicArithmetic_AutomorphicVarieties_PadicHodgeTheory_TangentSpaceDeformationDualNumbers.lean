-- Prove2me | Definitions.hex_30.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TangentSpaceDeformationDualNumbers
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TangentSpaceDeformationDualNumbers
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:59.381481+00:00
-- url     : https://prove2.me/theorems/30245639-9432-5fa0-8221-6f3362e5a18c
-- title:
--   Tangent Space Deformation Dual Numbers
-- statement:
--   Definitions and structural lemmas for Tangent Space Deformation Dual Numbers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TangentSpaceDeformationDualNumbers.lean

import Definitions.hex_bc.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsFirstOrderDeformationOfRZero
import Definitions.hex_42.hex_e1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpTanP
import Definitions.hex_ca.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsUniqueUnramifiedHomOfFrobeniusValue
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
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
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.HV UpperTheory.V.Base IsLocalRing
section Core
variable {H E : Type} [Group H] [Field E]
variable [TopologicalSpace H] [TopologicalSpace E] [IsTopologicalRing E]
def P2M_TangentSpaceDeformationDualNumbers_Q (χ : Fin 4 → H →* Eˣ) (I : H → Prop) (j : ℤ × ℤ) (γ : H → M4 E) : Prop :=
  (∀ g h a b, γ (g * h) a b = γ g a b + (χ a g : E) / χ b g * γ h a b) ∧ (∀ g, γ g ∈ sp4 E) ∧
    (∃ X ∈ sp4 E, ∀ g a b, a ≠ b → γ g a b = (1 - (χ a g : E) / χ b g) * X a b) ∧ (∀ s, I s → ∀ a, γ s a a = 0) ∧
      (∀ a b, Continuous fun g => γ g a b) ∧ ∀ g a b, wt a b ≠ j → γ g a b = 0
end Core


