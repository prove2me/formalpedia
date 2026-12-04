-- Prove2me | Definitions.hex_f2.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousLogSizeM
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousLogSizeM
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T14:00:24.389215+00:00
-- url     : https://prove2.me/theorems/f2021f26-5d29-5650-91d0-3d41588fe74c
-- title:
--   Continuous Log Size M
-- statement:
--   Definitions and structural lemmas for Continuous Log Size M, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousLogSizeM.lean

import Mathlib
import Definitions.hex_10.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ThetaBasic
import Definitions.hex_50.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeBasicOfConjPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1 PositivityTheory.Rg.BcB.E1
open GlobalTheory.CompanionTheory.Size
namespace GlobalTheory.CompanionTheory.SizeCont
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
end GlobalTheory.CompanionTheory.SizeCont
end


