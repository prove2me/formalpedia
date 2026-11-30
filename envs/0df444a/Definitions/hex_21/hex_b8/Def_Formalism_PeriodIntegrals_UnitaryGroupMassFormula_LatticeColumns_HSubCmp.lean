-- Prove2me | Definitions.hex_21.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HSubCmp
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HSubCmp
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:07:17.137231+00:00
-- url     : https://prove2.me/theorems/21b89787-326d-51db-9526-a022ee1dfa0c
-- title:
--   HSub Cmp
-- statement:
--   Definitions and structural lemmas for HSub Cmp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/HSubCmp.lean

import Definitions.hex_5a.hex_69.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSsubIffFlagC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PIW.MassDataColumns
open Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub MassDataIdxSpl MassDataIdxStIm
open scoped TensorProduct
section Split
variable {F E R : Type} [Field F] [Field E] [Algebra F E] [Field R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (θ : R ⊗[F] E ≃ₐ[R] R × R)
end Split
end PIW.MassDataColumns


