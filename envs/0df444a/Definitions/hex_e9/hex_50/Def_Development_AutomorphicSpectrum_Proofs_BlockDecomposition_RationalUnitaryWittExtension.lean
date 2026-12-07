-- Prove2me | Definitions.hex_e9.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalUnitaryWittExtension
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalUnitaryWittExtension
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:27:04.193039+00:00
-- url     : https://prove2.me/theorems/e950cfa9-c383-5ed1-b355-040816b2a85b
-- title:
--   Rational Unitary Witt Extension
-- statement:
--   Definitions and structural lemmas for Rational Unitary Witt Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RationalUnitaryWittExtension.lean

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
namespace GlobalTheory.CompanionTheory.RedCov
end GlobalTheory.CompanionTheory.RedCov
end


