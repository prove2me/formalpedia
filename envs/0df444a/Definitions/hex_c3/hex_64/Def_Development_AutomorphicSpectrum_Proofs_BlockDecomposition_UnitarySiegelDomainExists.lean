-- Prove2me | Definitions.hex_c3.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitarySiegelDomainExists
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitarySiegelDomainExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:10:12.345181+00:00
-- url     : https://prove2.me/theorems/c36403ed-4fde-589c-ac5a-b7ad03e4411f
-- title:
--   Unitary Siegel Domain Exists
-- statement:
--   Definitions and structural lemmas for Unitary Siegel Domain Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitarySiegelDomainExists.lean

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_8c.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryAdelicIwasawaStatement
import Definitions.hex_78.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicRationalCompactStatement
import Definitions.hex_ef.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRankStatement
import Definitions.hex_08.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalUnitarySendsIsotropicStatement
import Definitions.hex_f5.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalUnitaryWittExtensionStatement
import Definitions.hex_22.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicScalesIsotropicStatement
import Definitions.hex_d2.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNearMinimalVectorStatement
import Definitions.hex_2b.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionTheoryHeightBoundStatement
import Definitions.hex_e3.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionTheoryLowerBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal Pointwise
open GlobalTheory.CompanionTheory.RedCov
namespace GlobalTheory.CompanionTheory.RedCov
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
end GlobalTheory.CompanionTheory.RedCov
namespace GlobalTheory.CompanionTheory.RedCov
end GlobalTheory.CompanionTheory.RedCov
end


