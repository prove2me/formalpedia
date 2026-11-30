-- Prove2me | Definitions.hex_f0.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSGIffFlagC
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSGIffFlagC
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:34:20.878607+00:00
-- url     : https://prove2.me/theorems/f07353d0-17e4-50da-abf7-c2cedf698b70
-- title:
--   Mem SGIff Flag C
-- statement:
--   Definitions and structural lemmas for Mem SGIff Flag C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSGIffFlagC.lean

import Definitions.hex_8b.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_RowFlagIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataIdxStIm
open Matrix Formalism.FourierDecayAlt.S3
variable {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}
def FlagC (M : Matrix n n K) (v : Fin m → n → K) : Prop :=
  ∀ b, M *ᵥ v b - v b ∈ Submodule.span K (v '' {a | a < b})
variable {r k : ℕ}
end MassDataIdxStIm


