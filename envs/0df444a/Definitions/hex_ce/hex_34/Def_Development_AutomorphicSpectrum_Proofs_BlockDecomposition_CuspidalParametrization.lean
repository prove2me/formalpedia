-- Prove2me | Definitions.hex_ce.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalParametrization
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalParametrization
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:03:31.66037+00:00
-- url     : https://prove2.me/theorems/ce3429d8-dfa7-5d09-b16a-306f416959ae
-- title:
--   Cuspidal Parametrization
-- statement:
--   Definitions and structural lemmas for Cuspidal Parametrization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalParametrization.lean

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_83.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GreenLabelCharpoly_IrreducibleCharpolyInv
import Definitions.hex_c7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabel
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IrrCharEqOneOfSubsingleton
import Definitions.hex_71.hex_6a.Def_Development_AbelianVarietyTheory_Counterexamples_SubgroupCharacterSums_SumSubgroupEqZeroIff
import Definitions.hex_22.hex_37.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvariantSubspaceMobiusInverseOneProdIcoStatement
import Definitions.hex_07.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePowStatement
import Definitions.hex_84.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCuspidalWithLabelStatement
import Definitions.hex_f6.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalLabelUniqueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin
open Formalism.IrreducibleCountingLemmas.TYPES hiding zIdem IsCuspidal
open Polynomial CategoryTheory
namespace GlobalTheory.CompanionTheory.TyFin
section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
end
end GlobalTheory.CompanionTheory.TyFin


