-- Prove2me | Definitions.hex_5c.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PosNorm
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PosNorm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:15:48.599724+00:00
-- url     : https://prove2.me/theorems/5c974d01-9b58-5d54-961f-522eb102f382
-- title:
--   Pos Norm
-- statement:
--   Definitions and structural lemmas for Pos Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PosNorm.lean

import Definitions.hex_e9.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_SquareIntegrableAtPlace_SqIntAt
import Definitions.hex_25.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormGLContinuous
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLLocalComponentIsUnitaris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.FD
open scoped Pointwise
namespace GlobalTheory.CompanionTheory.PosNormFD
end GlobalTheory.CompanionTheory.PosNormFD


