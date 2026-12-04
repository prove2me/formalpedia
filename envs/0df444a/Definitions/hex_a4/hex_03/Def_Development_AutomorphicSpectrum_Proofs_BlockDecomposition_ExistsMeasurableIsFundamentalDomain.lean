-- Prove2me | Definitions.hex_a4.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMeasurableIsFundamentalDomain
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMeasurableIsFundamentalDomain
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:48:14.170028+00:00
-- url     : https://prove2.me/theorems/a4034b07-0e25-5a3d-a9a8-935011b0e6d2
-- title:
--   Exists Measurable Is Fundamental Domain
-- statement:
--   Definitions and structural lemmas for Exists Measurable Is Fundamental Domain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsMeasurableIsFundamentalDomain.lean

import Mathlib
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_e9.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_SquareIntegrableAtPlace_SqIntAt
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
open scoped GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
namespace GlobalTheory.CompanionTheory.LatticeFD
end GlobalTheory.CompanionTheory.LatticeFD
end


