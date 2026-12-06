-- Prove2me | Definitions.hex_b8.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelDomainOpenSubgroupBoundStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelDomainOpenSubgroupBoundStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T21:22:41.220874+00:00
-- url     : https://prove2.me/theorems/b8660a54-75da-595a-a446-b2347afcbf44
-- title:
--   Siegel Domain Open Subgroup Bound Statement
-- statement:
--   Definitions and structural lemmas for Siegel Domain Open Subgroup Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelDomainOpenSubgroupBoundStatement.lean

import Mathlib
import Definitions.hex_5d.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelDomainOpenSubgroupBound
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RapidDecay
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal Topology


