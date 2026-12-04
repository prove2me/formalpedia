-- Prove2me | Definitions.hex_d6.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SqIntAt
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SqIntAt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:15:59.996933+00:00
-- url     : https://prove2.me/theorems/d6c5d411-15ac-575e-9f07-80f4fa86416f
-- title:
--   Sq Int At
-- statement:
--   Definitions and structural lemmas for Sq Int At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SqIntAt.lean

import Mathlib
import Definitions.hex_e9.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_SquareIntegrableAtPlace_SqIntAt
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.AutomorphicL2Unitary PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.FD
open scoped GlobalTheory.CuspRep.CuspidalL2GL
namespace GlobalTheory.CompanionTheory.SqIntFD
end GlobalTheory.CompanionTheory.SqIntFD


