-- Prove2me | Definitions.hex_2b.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelSumBoundUniformStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelSumBoundUniformStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:13:45.074824+00:00
-- url     : https://prove2.me/theorems/2b47abb2-31cd-5afc-b665-265b63643df6
-- title:
--   Kernel Sum Bound Uniform Statement
-- statement:
--   Definitions and structural lemmas for Kernel Sum Bound Uniform Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelSumBoundUniformStatement.lean

import Mathlib
import Definitions.hex_fc.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelSumBoundUniform
import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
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


