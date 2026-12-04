-- Prove2me | Definitions.hex_88.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateJumpRestrictFiniteExt
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateJumpRestrictFiniteExt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:28:44.015973+00:00
-- url     : https://prove2.me/theorems/884023ed-0b64-5a0e-bc71-7afcf651c45a
-- title:
--   Hodge Tate Jump Restrict Finite Ext
-- statement:
--   Definitions and structural lemmas for Hodge Tate Jump Restrict Finite Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HodgeTateJumpRestrictFiniteExt.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_26.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdaptedOfSurjective
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_b3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
namespace GlobalTheory.Per.JumpRestrict
open GlobalTheory.DRFil
end GlobalTheory.Per.JumpRestrict


