-- Prove2me | Definitions.hex_07.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryAdelicIwasawaCompact
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryAdelicIwasawaCompact
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T15:10:00.386586+00:00
-- url     : https://prove2.me/theorems/0785de0c-bae6-55b9-98b8-fd2edd37bac8
-- title:
--   Unitary Adelic Iwasawa Compact
-- statement:
--   Definitions and structural lemmas for Unitary Adelic Iwasawa Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryAdelicIwasawaCompact.lean

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Definitions.hex_2e.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagTransitiveOfBaseStatement
import Definitions.hex_d6.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMaxEvenAdaptedLatticeStatement
import Definitions.hex_d3.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHermitianRingStatement
import Definitions.hex_6a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHermitianHasBaseStatement
import Definitions.hex_06.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFormHermitianPerfectStatement
import Definitions.hex_35.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalWittFrameStatement
import Definitions.hex_7b.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeMaxEvenAlmostAllStatement
import Definitions.hex_4e.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeStabilizerCompactStatement
import Definitions.hex_ed.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxEvenLatticeFlagTransitiveLocalStatement
import Definitions.hex_a7.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockTriangularMemMinimalParabolicLocalStatement
import Definitions.hex_23.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockTriangularMemMinimalParabolicStatement
import Definitions.hex_42.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMatrixMapBaseChangeStatement
import Definitions.hex_19.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMatrixOneStatement
import Definitions.hex_a2.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxEvenLatticeAdaptedBasisStatement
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
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.KFin
open GlobalTheory.CompanionTheory.KFin Filter
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}
end GlobalTheory.CompanionTheory.KFin
end


