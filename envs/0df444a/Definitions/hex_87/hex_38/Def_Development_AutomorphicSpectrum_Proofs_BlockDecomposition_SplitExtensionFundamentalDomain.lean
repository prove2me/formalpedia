-- Prove2me | Definitions.hex_87.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitExtensionFundamentalDomain
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitExtensionFundamentalDomain
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T19:41:06.203951+00:00
-- url     : https://prove2.me/theorems/87380af4-912b-45b0-81da-3e3eb171e067
-- title:
--   Split Extension Fundamental Domain
-- statement:
--   Definitions and structural lemmas for Split Extension Fundamental Domain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitExtensionFundamentalDomain.lean

import Mathlib
import Definitions.hex_67.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitHomeoApply
import Definitions.hex_4b.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicFundamentalDomainSplitStatement
import Definitions.hex_2b.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModularCharacterTrivialFiniteCovolumeStatement
import Definitions.hex_0d.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicHaarDecompositionStatement
import Definitions.hex_5d.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicQuotientMeasureStatement
import Definitions.hex_6f.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicFundamentalDomainVolumeStatement
import Definitions.hex_34.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicIntegralUnfoldingStatement
import Definitions.hex_d5.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicLeviIntegralFormulaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open scoped ENNReal NNReal Matrix Pointwise
namespace GlobalTheory.CompanionTheory.SplitExtLat
end GlobalTheory.CompanionTheory.SplitExtLat


