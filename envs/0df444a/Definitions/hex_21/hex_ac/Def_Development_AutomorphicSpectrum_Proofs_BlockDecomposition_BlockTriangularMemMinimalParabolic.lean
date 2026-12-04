-- Prove2me | Definitions.hex_21.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockTriangularMemMinimalParabolic
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockTriangularMemMinimalParabolic
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T12:08:31.197196+00:00
-- url     : https://prove2.me/theorems/21ac4f14-eb84-5631-aace-2ff8c744d103
-- title:
--   Block Triangular Mem Minimal Parabolic
-- statement:
--   Definitions and structural lemmas for Block Triangular Mem Minimal Parabolic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockTriangularMemMinimalParabolic.lean

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.CompanionTheory.KFin.LeviPt
section Abstract
variable {K : Type} [CommRing K] (c : K →+* K)
end Abstract
section Place
end Place
end GlobalTheory.CompanionTheory.KFin.LeviPt


