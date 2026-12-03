-- Prove2me | Definitions.hex_a9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAlgebraStrictlyHenselianInduction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAlgebraStrictlyHenselianInduction
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T23:44:59.471482+00:00
-- url     : https://prove2.me/theorems/a90ebd63-59b6-53de-beab-56157cafe509
-- title:
--   Finite Algebra Strictly Henselian Induction
-- statement:
--   Definitions and structural lemmas for Finite Algebra Strictly Henselian Induction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAlgebraStrictlyHenselianInduction.lean

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
namespace GlobalTheory.EtC.GmStep.FinSH
open IsLocalRing
def optionProdEquiv (A : Type) [CommRing A] {α : Type} (T : Option α → Type) [∀ i, CommRing (T i)]
    [∀ i, Algebra A (T i)] : (∀ o, T o) ≃ₐ[A] T none × ∀ a, T (some a) :=
  { Equiv.piOptionEquivProd with
    map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
end GlobalTheory.EtC.GmStep.FinSH


