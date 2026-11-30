-- Prove2me | Definitions.hex_73.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_DenomHolds
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_DenomHolds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:54:11.700179+00:00
-- url     : https://prove2.me/theorems/7343bd2d-4b53-5fca-b46d-62f937773982
-- title:
--   Denom Holds
-- statement:
--   Definitions and structural lemmas for Denom Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/DenomHolds.lean

import Mathlib
import Definitions.hex_83.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain Formalism.BasicNotions
  Formalism.L2.SG.HidaSetting Polynomial
open scoped TensorProduct
section Loc
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
end Loc
end MassDataIdxSteps


