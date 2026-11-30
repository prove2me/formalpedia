-- Prove2me | Definitions.hex_a4.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabFiniteIndexOfSmooth
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabFiniteIndexOfSmooth
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:17:49.848979+00:00
-- url     : https://prove2.me/theorems/a4b30067-f38e-4596-bc0b-8962175b1a1d
-- title:
--   Stab Finite Index Of Smooth
-- statement:
--   Definitions and structural lemmas for Stab Finite Index Of Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StabFiniteIndexOfSmooth.lean

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_16.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAveragingProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
namespace GlobalTheory.CompanionTheory.KAvg
open GlobalTheory.OrbitAvg
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
end GlobalTheory.CompanionTheory.KAvg


