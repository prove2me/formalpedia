-- Prove2me | Definitions.hex_af.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianValuationSplitCriterion
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianValuationSplitCriterion
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T12:07:04.932767+00:00
-- url     : https://prove2.me/theorems/afb7e0c8-48c8-5ec7-a963-742d77dcf44c
-- title:
--   Hermitian Valuation Split Criterion
-- statement:
--   Definitions and structural lemmas for Hermitian Valuation Split Criterion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianValuationSplitCriterion.lean

import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct NNReal
namespace GlobalTheory.CompanionTheory.KFin.EvenAniso
section Form
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {c : R →+* R} {h : V → V → R}
end Form
end GlobalTheory.CompanionTheory.KFin.EvenAniso


