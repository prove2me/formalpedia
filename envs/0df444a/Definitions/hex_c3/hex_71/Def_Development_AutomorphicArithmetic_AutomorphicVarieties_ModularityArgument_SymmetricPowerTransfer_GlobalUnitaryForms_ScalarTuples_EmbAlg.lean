-- Prove2me | Definitions.hex_c3.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_EmbAlg
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_EmbAlg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T18:20:49.695689+00:00
-- url     : https://prove2.me/theorems/c3711119-b165-5d51-b237-0cab7c0d6506
-- title:
--   Emb Alg
-- statement:
--   Definitions and structural lemmas for Emb Alg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/ScalarTuples/EmbAlg.lean

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.Z.Sym.Glob
open Matrix
section Coord
variable {K : Type} [Field K] {Δ : K}
def Q (Δ a b c d : K) : Matrix (Fin 2) (Fin 2) (Lsq K Δ) :=
  !![⟨a, b⟩, ⟨c, d⟩; ⟨-c, d⟩, ⟨a, -b⟩]
end Coord
end UpperTheory.V.Z.Sym.Glob


