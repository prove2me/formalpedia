-- Prove2me | Definitions.hex_e2.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImgEqOfInvariant
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImgEqOfInvariant
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:46:52.774502+00:00
-- url     : https://prove2.me/theorems/e270c2c3-2adc-4a48-97b1-7634852d4899
-- title:
--   Img Eq Of Invariant
-- statement:
--   Definitions and structural lemmas for Img Eq Of Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImgEqOfInvariant.lean

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_ef.hex_e9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalIntertwining
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix PositivityTheory.Rg.BcB
noncomputable section
namespace GlobalTheory.CompanionTheory.PairParam
section Comb
variable {A : Type} [Finite A]
end Comb
section Lin
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
end Lin
section Main
open PositivityTheory.Rg.BcB.D4
end Main
end GlobalTheory.CompanionTheory.PairParam


