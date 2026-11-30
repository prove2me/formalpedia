-- Prove2me | Definitions.hex_4e.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LocPBLatTransport
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LocPBLatTransport
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T08:16:54.46404+00:00
-- url     : https://prove2.me/theorems/4e5fd698-d1d6-4455-891a-0283b7d42dfc
-- title:
--   Loc PBLat Transport
-- statement:
--   Definitions and structural lemmas for Loc PBLat Transport, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/LocPBLatTransport.lean

import Mathlib
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
abbrev fO (n : S.V ≃ₗ[E] S.V) : S.V →ₗ[𝓞 E] S.V := (n : S.V →ₗ[E] S.V).restrictScalars (𝓞 E)
variable {Λ : Submodule (𝓞 E) S.V}
end Gen
end PI.TermAttrConst.UnitaryGroupMassFormula


