-- Prove2me | Definitions.hex_cc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiscriminantIdentity
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiscriminantIdentity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:18:41.080242+00:00
-- url     : https://prove2.me/theorems/ccc7c051-5e36-592f-bd90-ad601d988499
-- title:
--   Finite Discriminant Identity
-- statement:
--   Definitions and structural lemmas for Finite Discriminant Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiscriminantIdentity.lean

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_e8.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFundamentalDomainGLStatement
import Definitions.hex_52.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AutomorphicNormFiniteNonzeroStatement
import Definitions.hex_72.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalOfNonIsomorphicStatement
import Definitions.hex_61.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TypedSpaceApproximationStatement
import Definitions.hex_2b.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelSumBoundUniformStatement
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
namespace GlobalTheory.CompanionTheory.FinDiscP
end GlobalTheory.CompanionTheory.FinDiscP
end


