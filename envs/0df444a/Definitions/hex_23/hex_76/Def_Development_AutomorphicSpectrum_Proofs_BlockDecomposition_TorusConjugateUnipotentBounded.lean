-- Prove2me | Definitions.hex_23.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusConjugateUnipotentBounded
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusConjugateUnipotentBounded
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T23:45:52.237935+00:00
-- url     : https://prove2.me/theorems/237627ae-c378-538e-a9f7-c2088e70687c
-- title:
--   Torus Conjugate Unipotent Bounded
-- statement:
--   Definitions and structural lemmas for Torus Conjugate Unipotent Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusConjugateUnipotentBounded.lean

import Mathlib
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
import Definitions.hex_e9.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumFrameIdem
import Definitions.hex_e1.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusArchimedeanFrameActionStatement
import Definitions.hex_4d.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentFrameLevelTriangularStatement
import Definitions.hex_c8.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeFrameWeightRatioBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RapidDecay
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal Topology
namespace GlobalTheory.CompanionTheory.RapidDecay
end GlobalTheory.CompanionTheory.RapidDecay
end


