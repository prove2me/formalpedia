-- Prove2me | Definitions.hex_36.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicTensorRationalApproximation
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicTensorRationalApproximation
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:26:19.25896+00:00
-- url     : https://prove2.me/theorems/365ba238-980c-5da3-a6b5-f1ebef06b068
-- title:
--   Adelic Tensor Rational Approximation
-- statement:
--   Definitions and structural lemmas for Adelic Tensor Rational Approximation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicTensorRationalApproximation.lean

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_3c.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroMemBoxF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.RedCov.Simple.Dirichlet
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.CompanionTheory.RedCov.Simple.Dirichlet
end


