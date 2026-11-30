-- Prove2me | Definitions.hex_79.hex_2a.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_RootOfNe
-- name    : Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_RootOfNe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:16:15.735801+00:00
-- url     : https://prove2.me/theorems/792a6132-fe64-40ab-b924-67954c87f7f8
-- title:
--   Root Of Ne
-- statement:
--   Definitions and structural lemmas for Root Of Ne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/RootOfNe.lean

import Definitions.hex_20.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliAbstractCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
namespace PositivityTheory.UnitaryDecomposition.Com
open Formalism.REAL Formalism.FourierDecayAlt.P.CapelliAbstractCharacter
section Alg
variable {V : Type} [AddCommGroup V] [Module ℂ V] {N : ℕ} {E : Fin (N + 1) → Fin (N + 1) → Module.End ℂ V}
  {m : Fin (N + 1) → ℂ}
end Alg
section Norm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} {E : Fin n → Fin n → Module.End ℂ V}
end Norm
end PositivityTheory.UnitaryDecomposition.Com


