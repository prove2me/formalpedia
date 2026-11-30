-- Prove2me | Definitions.hex_2f.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_FrIntGOfDelta
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_FrIntGOfDelta
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:54:07.52198+00:00
-- url     : https://prove2.me/theorems/2f6cdb68-81a3-5ee9-8131-b6b980990d0e
-- title:
--   Fr Int GOf Delta
-- statement:
--   Definitions and structural lemmas for Fr Int GOf Delta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/FrIntGOfDelta.lean

import Mathlib
import Definitions.hex_e2.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NGDefs
import Definitions.hex_74.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGDefs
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
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def DiffG : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) (p : PlF D), (D.s.atP p).split.isSome → ∀ t : D.host.F,
    (∀ a : 𝓞 D.host.F, ∃ n : ℤ, Algebra.trace ℚ D.host.F (t * a) = n) → (D.s.atP p).ιF t ∈ 𝒪[(D.s.atP p).Fp]
def DeltaInvG : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep),
    (∀ p, Agree δ M p) → ∀ p (g : Loc.SplitG (M p).L), (M p).split = some g → (δ p)⁻¹ ∈ 𝒪[(D.s.atP p).Fp]
end PI.CntNotIntW


