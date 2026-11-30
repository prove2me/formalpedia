-- Prove2me | Definitions.hex_0b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_DeterminantFormIdentity
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_DeterminantFormIdentity
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T07:53:45.637578+00:00
-- url     : https://prove2.me/theorems/0b5433b4-efdc-4cb7-9466-075c99853df6
-- title:
--   Determinant Form Identity
-- statement:
--   Definitions and structural lemmas for Determinant Form Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/DeterminantFormIdentity.lean

import Mathlib
import Definitions.hex_aa.hex_e4.Def_Formalism_PeriodIntegrals_SupportParts
import Definitions.hex_36.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_Blocks
import Definitions.hex_30.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_PowModTwoOfSq
import Definitions.hex_8b.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_ModKUnitMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.SupportDatumW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def cKind (D : Formalism.BasicNotions.D7) (δ : ∀ p : PlF D, (D.s.atP p).Fp) (T T' : ℕ) (p : PlF D) :
    Option D.host.E → (D.s.atP p).Ep
  | none => Hm D δ p 1 (D.R.rS + 1)
  | some ζ => Hm D δ p 1 D.R.rS * gF D δ T T' p (D.R.rS + 1) 1 ζ
end PI.SupportDatumW


