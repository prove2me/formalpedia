-- Prove2me | Definitions.hex_90.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CountLoc
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CountLoc
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:27:31.223955+00:00
-- url     : https://prove2.me/theorems/908cd33e-16ae-5b33-a2ae-3b115a675cbf
-- title:
--   Count Loc
-- statement:
--   Definitions and structural lemmas for Count Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/CountLoc.lean

import Definitions.hex_bf.hex_eb.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeValueEstimateOfRecordValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
def CountLoc : Prop :=
  ∀ (p n' : ℕ) (W Qq : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq],
    IsFractionRing W Qq → Irreducible (p : W) → Nat.card (W ⧸ Ideal.span {(p : W)}) = p ^ n' →
    ∀ (N N' g i : ℕ), N' = N + g → ∀ (A : Submodule W (Fin N → Qq)) (B : Submodule W (Fin N' → Qq)),
      IsLattice W A → IsLattice W B → ∀ x : Matrix (Fin N') (Fin N) Qq,
      Nat.card {B1 : Submodule W (Fin N' → Qq) // IsEdge p n' i ⟨B1, B⟩ ∧ ∀ y ∈ A, x.mulVec y ∈ B1} =
        ∑ l ∈ range (i + 1), (p ^ n') ^ ((i - l) * (g - l)) * Formalism.G0.gaussBinom (p ^ n') g l *
          Nat.card {A1 : Submodule W (Fin N → Qq) // IsEdge p n' (i - l) ⟨A, A1⟩ ∧ ∀ y ∈ A1, x.mulVec y ∈ B}
end Formalism.MainNotions.FormalGroupSystem.Pf


