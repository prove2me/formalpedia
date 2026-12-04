-- Prove2me | Definitions.hex_6c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCVPosIdele
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCVPosIdele
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T15:03:48.176167+00:00
-- url     : https://prove2.me/theorems/6c46cbdd-ed66-5747-8998-039bd0a2c5a9
-- title:
--   Norm CVPos Idele
-- statement:
--   Definitions and structural lemmas for Norm CVPos Idele, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCVPosIdele.lean

import Mathlib
import Definitions.hex_10.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ThetaBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1 PositivityTheory.Rg.BcB.E1
open GroundTheory.Automorphic.Reduction
namespace GlobalTheory.CompanionTheory.TorNorm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
end GlobalTheory.CompanionTheory.TorNorm
end


