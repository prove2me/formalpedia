-- Prove2me | Definitions.hex_50.hex_a2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AdUnique
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AdUnique
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:15:39.460749+00:00
-- url     : https://prove2.me/theorems/50a22ca9-3a12-5062-8a14-936c2a492d88
-- title:
--   Ad Unique
-- statement:
--   Definitions and structural lemmas for Ad Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/AdUnique.lean

import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Automorphic GroundTheory.Automorphic.Reduction Formalism.L2.Host
section SlopeTestRemainingChoices
open Filter Topology
variable {K : Type} [Field K] [NumberField K]
noncomputable def zf (y : FiniteAdeleRing (𝓞 K) K) : AdeleRing (𝓞 K) K :=
  ((0, y) : InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K)
noncomputable def zi (y : InfiniteAdeleRing K) : AdeleRing (𝓞 K) K :=
  ((y, 0) : InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K)
end SlopeTestRemainingChoices


