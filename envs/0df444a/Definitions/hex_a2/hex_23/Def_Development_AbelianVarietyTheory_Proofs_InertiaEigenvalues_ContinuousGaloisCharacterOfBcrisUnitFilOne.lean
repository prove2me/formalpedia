-- Prove2me | Definitions.hex_a2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousGaloisCharacterOfBcrisUnitFilOne
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousGaloisCharacterOfBcrisUnitFilOne
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:40:19.102846+00:00
-- url     : https://prove2.me/theorems/a223c6fa-857c-57db-929f-0080053222e8
-- title:
--   Continuous Galois Character Of Bcris Unit Fil One
-- statement:
--   Definitions and structural lemmas for Continuous Galois Character Of Bcris Unit Fil One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousGaloisCharacterOfBcrisUnitFilOne.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_7d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundedAndEventuallySubMemLat
import Definitions.hex_5b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisExtra
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open Classical
namespace GlobalTheory.LtCharCont
open GlobalTheory.ExpImage Filter Topology Formalism.MainNotions.LocalSituation
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.LtCharCont


