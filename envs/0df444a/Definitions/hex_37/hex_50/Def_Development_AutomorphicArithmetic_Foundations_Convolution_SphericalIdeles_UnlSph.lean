-- Prove2me | Definitions.hex_37.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_UnlSph
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_UnlSph
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T03:03:42.247673+00:00
-- url     : https://prove2.me/theorems/3750cd90-ac49-583c-be0a-e43d4d90ac04
-- title:
--   Unl Sph
-- statement:
--   Definitions and structural lemmas for Unl Sph, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalIdeles/UnlSph.lean

import Mathlib
import Definitions.hex_5a.hex_57.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_WeakStable
import Definitions.hex_6a.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_NoLinkRev
import Definitions.hex_9d.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_IsSmoothCharUnr
import Definitions.hex_02.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueCardEqAbsNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.TypeTwo GlobalTheory.ThetaGL GlobalTheory.LocGL
open GlobalTheory.TypeTwo.PowIrrProof
namespace UpperTheory.ConvolutionTheory.Sph.UnramifiedSpherical
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end UpperTheory.ConvolutionTheory.Sph.UnramifiedSpherical


