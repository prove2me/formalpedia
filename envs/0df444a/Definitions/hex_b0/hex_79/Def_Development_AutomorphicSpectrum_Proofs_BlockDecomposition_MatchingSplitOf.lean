-- Prove2me | Definitions.hex_b0.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingSplitOf
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingSplitOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:28:22.413683+00:00
-- url     : https://prove2.me/theorems/b0796668-64b5-5591-8297-6517ea281b5e
-- title:
--   Matching Split Of
-- statement:
--   Definitions and structural lemmas for Matching Split Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatchingSplitOf.lean

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_11.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHolds
import Definitions.hex_dd.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalOneOfLocalAlgebra
import Definitions.hex_d3.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSphNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT
open PositivityTheory.Rg.BcB.F.Eig (lconv)
open PositivityTheory.Rg.BcB.F.U (lpow lone)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
namespace GlobalTheory.CompanionTheory.MatchPowers
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.CompanionTheory.MatchPowers
end


