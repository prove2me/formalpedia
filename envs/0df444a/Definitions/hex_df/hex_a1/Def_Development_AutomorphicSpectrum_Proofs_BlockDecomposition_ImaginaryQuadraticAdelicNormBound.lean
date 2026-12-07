-- Prove2me | Definitions.hex_df.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImaginaryQuadraticAdelicNormBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImaginaryQuadraticAdelicNormBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:33.623285+00:00
-- url     : https://prove2.me/theorems/dfa116c4-4126-53ef-a7d4-8985cab1d6c2
-- title:
--   Imaginary Quadratic Adelic Norm Bound
-- statement:
--   Definitions and structural lemmas for Imaginary Quadratic Adelic Norm Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImaginaryQuadraticAdelicNormBound.lean

import Mathlib
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open scoped NumberField.AdeleRing Classical
namespace GlobalTheory.CompanionTheory.MajHeightK
variable {K : Type} [Field K] [NumberField K]
end GlobalTheory.CompanionTheory.MajHeightK


