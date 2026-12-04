-- Prove2me | Definitions.hex_99.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_IsHermOfInner
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_IsHermOfInner
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T16:40:31.208183+00:00
-- url     : https://prove2.me/theorems/99d3891f-f232-5843-b951-3c5edeb8a0d7
-- title:
--   Is Herm Of Inner
-- statement:
--   Definitions and structural lemmas for Is Herm Of Inner, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HeckeAdjoints/IsHermOfInner.lean

import Mathlib
import Definitions.hex_9a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_HasPairingOfHerm
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory UpperTheory.V.TR GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.UnitaryAdmissible
attribute [local instance 100] LieRing.ofAssociativeRing
namespace UpperTheory.V.Af.Gk
def ToFound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (a : ℕ) (φ : Sm F a), TR.IsCuspForm φ → φ.1 ∈ cuspForms F a
def LieMatch : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (a : ℕ),
    ∃ e : TR.Lie F a →ₗ[ℝ] (isExpLieAlgebra F a).lieSubalgebra, centralZ F a = centralExp F a • e (oneL F a) ∧
      ∀ X (φ : Sm F a) (h : φ.1 ∈ cuspForms F a), (lieActionCusp F a (e X) ⟨φ.1, h⟩).1 = (TR.lie F a X φ).1
end UpperTheory.V.Af.Gk


