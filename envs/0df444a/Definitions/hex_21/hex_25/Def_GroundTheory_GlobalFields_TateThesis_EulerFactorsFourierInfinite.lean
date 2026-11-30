-- Prove2me | Definitions.hex_21.hex_25.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierInfinite
-- name    : GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierInfinite
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:24:43.280805+00:00
-- url     : https://prove2.me/theorems/2125195d-951b-4802-869f-3e0cea4db5a3
-- title:
--   Euler Factors Fourier Infinite
-- statement:
--   Definitions and structural lemmas for Euler Factors Fourier Infinite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierInfinite.lean

import Mathlib
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
import Definitions.hex_42.hex_99.Def_GroundTheory_GlobalFields_TateThesis_GaussianComplexFourier
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace MeasureTheory Complex ComplexConjugate NumberField.mixedEmbedding
open scoped Real FourierTransform Classical
namespace GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace HeckeCharacter
variable (χ : HeckeCharacter K)
end HeckeCharacter
end
end GroundTheory.Global


