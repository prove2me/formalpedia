-- Prove2me | Definitions.hex_46.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_InvBaseChange
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_InvBaseChange
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T17:07:20.589402+00:00
-- url     : https://prove2.me/theorems/4682800c-da00-5d1b-aaee-c2255332a3d1
-- title:
--   Inv Base Change
-- statement:
--   Definitions and structural lemmas for Inv Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CoefficientBaseChange/InvBaseChange.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
namespace PI.CoefExt
def InvBaseChange : Prop :=
  ∀ (LL LL' : Type) [Field LL] [Field LL'] [Algebra LL LL'] (W : Type) [AddCommGroup W] [Module LL W]
    (G : Type) (T : G → W →ₗ[LL] W),
    Module.finrank LL' (⨅ g, LinearMap.ker ((T g).baseChange LL' - LinearMap.id) : Submodule LL' (LL' ⊗[LL] W))
      = Module.finrank LL (⨅ g, LinearMap.ker (T g - LinearMap.id) : Submodule LL W)
end PI.CoefExt


