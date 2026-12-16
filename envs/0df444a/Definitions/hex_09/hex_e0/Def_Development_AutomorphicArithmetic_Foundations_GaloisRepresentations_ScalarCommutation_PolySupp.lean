-- Prove2me | Definitions.hex_09.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_PolySupp
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_PolySupp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:32:33.333215+00:00
-- url     : https://prove2.me/theorems/09e0b017-0f08-548e-8c60-5474058674f8
-- title:
--   Poly Supp
-- statement:
--   Definitions and structural lemmas for Poly Supp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/PolySupp.lean

import Mathlib
import Definitions.hex_9a.hex_11.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_TypeSlice
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ed.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_CommensuratedOfIsOpenIsCompact
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism.UG (Hecke conv IsCommensurated)
open UpperTheory.Gal.LocalSmoothExtension (wordFn polyFn)
namespace UpperTheory.Gal.Spc
section Abstract
variable {H J : Type} [Group H] {K : Subgroup H}
end Abstract
end UpperTheory.Gal.Spc


