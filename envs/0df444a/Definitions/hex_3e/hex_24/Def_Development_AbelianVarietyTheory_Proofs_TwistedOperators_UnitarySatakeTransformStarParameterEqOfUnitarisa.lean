-- Prove2me | Definitions.hex_3e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitarySatakeTransformStarParameterEqOfUnitarisa
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitarySatakeTransformStarParameterEqOfUnitarisa
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T02:27:02.275136+00:00
-- url     : https://prove2.me/theorems/3e24929d-61c8-512b-9c09-1544893fe602
-- title:
--   Unitary Satake Transform Star Parameter Eq Of Unitarisa
-- statement:
--   Definitions and structural lemmas for Unitary Satake Transform Star Parameter Eq Of Unitarisa, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitarySatakeTransformStarParameterEqOfUnitarisa.lean

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
namespace GlobalTheory.LFun.ConjParam
section General
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {K : Subgroup G}
end General
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n : ℕ}
end GlobalTheory.LFun.ConjParam
end


