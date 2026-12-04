-- Prove2me | Definitions.hex_fd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeJumpMultiplicityRestrictFiniteExt
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeJumpMultiplicityRestrictFiniteExt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T16:04:21.706379+00:00
-- url     : https://prove2.me/theorems/fd08507e-39e9-52ca-842a-e1d8743c7e9b
-- title:
--   Hodge Jump Multiplicity Restrict Finite Ext
-- statement:
--   Definitions and structural lemmas for Hodge Jump Multiplicity Restrict Finite Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HodgeJumpMultiplicityRestrictFiniteExt.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.JumpRestrict
open GlobalTheory.DRFil
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.JumpRestrict


