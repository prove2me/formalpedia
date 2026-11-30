-- Prove2me | Definitions.hex_34.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseMulEquiv
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseMulEquiv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:20:50.880068+00:00
-- url     : https://prove2.me/theorems/3496a8f5-d250-52e9-9ea7-6755d3d4615e
-- title:
--   Ring Inverse Mul Equiv
-- statement:
--   Definitions and structural lemmas for Ring Inverse Mul Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/RingInverseMulEquiv.lean

import Mathlib
import Definitions.hex_75.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_Development
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.CntNotIntW
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def LocGen : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep),
    (∀ p, Agree δ M p) → ∀ (p : PlF D) (m : ℕ), ∃ x : D.host.E,
      x ∈ ((ddS D) ^ (-(m : ℤ)) : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) ∧ star x = x ∧
      ∃ w ∈ (D.s.atP p).O,
        Ring.inverse ((algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (δ p) * (D.s.atP p).ιE (uP p : D.host.E)) ^ m) =
          w * (D.s.atP p).ιE x
end PI.CntNotIntW


