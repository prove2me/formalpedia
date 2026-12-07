-- Prove2me | Definitions.hex_43.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmallHeightVectorIsotropic
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmallHeightVectorIsotropic
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:29:48.442439+00:00
-- url     : https://prove2.me/theorems/439a3eb9-1dbe-531e-89d7-551513cf84ef
-- title:
--   Small Height Vector Isotropic
-- statement:
--   Definitions and structural lemmas for Small Height Vector Isotropic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmallHeightVectorIsotropic.lean

import Mathlib
import Definitions.hex_0c.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CvecSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal NumberField.AdeleRing
open GroundTheory.Automorphic GroundTheory.Automorphic.Anisotropic
namespace GlobalTheory.CompanionTheory.RedCov.Bridge
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
end GlobalTheory.CompanionTheory.RedCov.Bridge
namespace GlobalTheory.CompanionTheory.RedCov
end GlobalTheory.CompanionTheory.RedCov
end


