-- Prove2me | Definitions.hex_c6.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSsubIffSG
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSsubIffSG
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:06:46.69033+00:00
-- url     : https://prove2.me/theorems/c6c84764-a89d-57a8-afa5-870e48ad1759
-- title:
--   Mem Ssub Iff SG
-- statement:
--   Definitions and structural lemmas for Mem Ssub Iff SG, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSsubIffSG.lean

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
namespace MassDataIdxStIm
open Matrix Formalism.FourierDecayAlt.S3 Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub MassDataIdxSpl
open scoped TensorProduct
variable {F E R : Type} [Field F] [Field E] [Algebra F E] [Field R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (θ : R ⊗[F] E ≃ₐ[R] R × R)
end MassDataIdxStIm


