-- Prove2me | Definitions.hex_e4.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckePowerCosetFormula
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckePowerCosetFormula
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:29:25.062699+00:00
-- url     : https://prove2.me/theorems/e470495c-a44f-563f-9f2b-fca734c3517f
-- title:
--   Hecke Power Coset Formula
-- statement:
--   Definitions and structural lemmas for Hecke Power Coset Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckePowerCosetFormula.lean

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_0d.hex_2d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AOpRightInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
noncomputable section
namespace GlobalTheory.CompanionTheory.SatPow.HeckeTrace
variable {G : Type} [Group G]
end GlobalTheory.CompanionTheory.SatPow.HeckeTrace
end


