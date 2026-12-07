-- Prove2me | Definitions.hex_bc.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormRapidDecay
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormRapidDecay
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:53:13.431111+00:00
-- url     : https://prove2.me/theorems/bc949a9d-977b-5330-84d7-77ac11cf1500
-- title:
--   Cusp Form Rapid Decay
-- statement:
--   Definitions and structural lemmas for Cusp Form Rapid Decay, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspFormRapidDecay.lean

import Mathlib
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
import Definitions.hex_2f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodFunctionLineDerivativeStatement
import Definitions.hex_f1.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelSetUniformSmoothBoundStatement
import Definitions.hex_94.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConstantTermSmallStatement
import Definitions.hex_b8.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelDomainOpenSubgroupBoundStatement
import Definitions.hex_be.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundSiegelTorusStatement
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
noncomputable section
namespace GlobalTheory.CompanionTheory.RapidDecay
end GlobalTheory.CompanionTheory.RapidDecay
end


