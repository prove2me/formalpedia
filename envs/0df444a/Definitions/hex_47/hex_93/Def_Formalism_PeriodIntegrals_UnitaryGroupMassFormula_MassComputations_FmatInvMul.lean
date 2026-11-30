-- Prove2me | Definitions.hex_47.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_FmatInvMul
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_FmatInvMul
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:10:30.817354+00:00
-- url     : https://prove2.me/theorems/4793cf20-96b6-5b3e-bd87-20ebec618544
-- title:
--   Fmat Inv Mul
-- statement:
--   Definitions and structural lemmas for Fmat Inv Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/FmatInvMul.lean

import Mathlib
import Definitions.hex_a9.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SigROneTmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace MassDataMassesW.NLev
section Grp
variable {I : AutInst}
def Tm (Ai By A : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Af I.F)) (v : VA I) : VA I :=
  Ai *ᵥ ((By - 1) *ᵥ (A *ᵥ v))
end Grp
variable {D : Formalism.BasicNotions.D7} (X : HidaSetting D)
end MassDataMassesW.NLev


