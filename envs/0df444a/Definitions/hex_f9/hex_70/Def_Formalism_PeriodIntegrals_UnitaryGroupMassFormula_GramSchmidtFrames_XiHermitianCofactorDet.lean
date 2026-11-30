-- Prove2me | Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:15:49.043832+00:00
-- url     : https://prove2.me/theorems/f970d828-38ab-402d-9b4b-0c9423a179be
-- title:
--   Xi Hermitian Cofactor Det
-- statement:
--   Definitions and structural lemmas for Xi Hermitian Cofactor Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/XiHermitianCofactorDet.lean

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
namespace PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
section qrefl
variable {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
def qr (u : Fin m → ℂ) (c : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  1 - c⁻¹ • vecMulVec u (star u ᵥ* H)
end qrefl
section hpk
variable {k r : ℕ}
end hpk
end PI.UnitaryGroupMassFormula.GsFr


