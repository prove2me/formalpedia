-- Prove2me | Definitions.hex_5d.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelDomainOpenSubgroupBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelDomainOpenSubgroupBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T20:03:55.757069+00:00
-- url     : https://prove2.me/theorems/5d2d7131-ea2e-5d04-be6c-a85602f320e8
-- title:
--   Siegel Domain Open Subgroup Bound
-- statement:
--   Definitions and structural lemmas for Siegel Domain Open Subgroup Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelDomainOpenSubgroupBound.lean

import Mathlib
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
import Definitions.hex_3d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicMemPartialFlagStatement
import Definitions.hex_fd.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentRadicalCompactFundamentalDomainStatement
import Definitions.hex_06.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusConjugateUnipotentBoundedStatement
import Definitions.hex_50.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicUnitaryEveryPointHasCuspScale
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
namespace GlobalTheory.CompanionTheory.RapidDecay.NearCusp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
end GlobalTheory.CompanionTheory.RapidDecay.NearCusp
noncomputable section
namespace GlobalTheory.CompanionTheory.RapidDecay.NearCusp
end GlobalTheory.CompanionTheory.RapidDecay.NearCusp
namespace GlobalTheory.CompanionTheory.RapidDecay
end GlobalTheory.CompanionTheory.RapidDecay


