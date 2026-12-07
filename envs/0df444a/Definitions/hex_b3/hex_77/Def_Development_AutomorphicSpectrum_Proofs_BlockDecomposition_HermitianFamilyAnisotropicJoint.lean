-- Prove2me | Definitions.hex_b3.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianFamilyAnisotropicJoint
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianFamilyAnisotropicJoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:29:10.300632+00:00
-- url     : https://prove2.me/theorems/b3775971-fb24-5d32-b217-41232a5b57e5
-- title:
--   Hermitian Family Anisotropic Joint
-- statement:
--   Definitions and structural lemmas for Hermitian Family Anisotropic Joint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianFamilyAnisotropicJoint.lean

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.ParCocompact.HermNondeg
variable {F E : Type} [Field F] [Field E] [Algebra F E]
end GlobalTheory.CompanionTheory.ParCocompact.HermNondeg
namespace GlobalTheory.CompanionTheory.ParCocompact
end GlobalTheory.CompanionTheory.ParCocompact
end


