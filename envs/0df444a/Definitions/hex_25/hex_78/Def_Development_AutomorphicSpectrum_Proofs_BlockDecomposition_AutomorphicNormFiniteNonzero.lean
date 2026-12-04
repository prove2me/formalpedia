-- Prove2me | Definitions.hex_25.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AutomorphicNormFiniteNonzero
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AutomorphicNormFiniteNonzero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:55:38.013272+00:00
-- url     : https://prove2.me/theorems/257881fb-2ae5-5c13-9569-a6c5efc28d9e
-- title:
--   Automorphic Norm Finite Nonzero
-- statement:
--   Definitions and structural lemmas for Automorphic Norm Finite Nonzero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AutomorphicNormFiniteNonzero.lean

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_d6.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SqIntAt
import Definitions.hex_5c.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PosNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation
noncomputable section
namespace GlobalTheory.CompanionTheory.FinDisc
end GlobalTheory.CompanionTheory.FinDisc
end


