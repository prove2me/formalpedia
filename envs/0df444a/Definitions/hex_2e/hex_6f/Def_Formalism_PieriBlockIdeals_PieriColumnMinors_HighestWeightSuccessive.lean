-- Prove2me | Definitions.hex_2e.hex_6f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightSuccessive
-- name    : Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightSuccessive
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T05:56:50.707078+00:00
-- url     : https://prove2.me/theorems/2e6f61c4-0a2c-4d5e-be07-a42732d57417
-- title:
--   Highest Weight Successive
-- statement:
--   Definitions and structural lemmas for Highest Weight Successive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/HighestWeightSuccessive.lean

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
section Tower
variable {K N : Type} {q : ℕ} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup N] [Module K N]
def PathTo (lam2 : Fin q → ℕ) (j : ℕ) (κ : ℕ → Fin q → ℕ) : Prop :=
  κ 0 = lam2 ∧ (∀ i < j, ∃ ρ, κ (i + 1) = κ i + Pi.single ρ 1) ∧ ∀ i ≤ j, Antitone (κ i)
def Eig (D : ℕ → Fin q → Fin q → Module.End K N) (j : ℕ) (κ : ℕ → Fin q → ℕ) : Submodule K N :=
  ⨅ i : ℕ, ⨅ _ : i ≤ j, Module.End.eigenspace (casOp (D i)) ((casVal (κ i) : ℤ) : K)
variable {n : ℕ} {D ε : ℕ → Fin q → Fin q → Module.End K N} {B : LinearMap.BilinForm K N}
end Tower
end Formalism.CohomologicalDescent.LP


