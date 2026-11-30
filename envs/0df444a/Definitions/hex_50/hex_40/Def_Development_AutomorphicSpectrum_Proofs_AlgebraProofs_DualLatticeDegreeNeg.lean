-- Prove2me | Definitions.hex_50.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeDegreeNeg
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeDegreeNeg
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T10:30:08.83667+00:00
-- url     : https://prove2.me/theorems/5040a6ac-e41b-5845-991b-bcc8a14cb71a
-- title:
--   Dual Lattice Degree Neg
-- statement:
--   Definitions and structural lemmas for Dual Lattice Degree Neg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualLatticeDegreeNeg.lean

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_b1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuationsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Crv.DegDual
open GlobalTheory.CompanionTheory.Ar.Crv Module
variable {K : Type} [Field K] (C : ACurve K)
  {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
end GlobalTheory.CompanionTheory.Ar.Crv.DegDual


