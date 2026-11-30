-- Prove2me | Definitions.hex_37.hex_15.Def_GroundTheory_GlobalFields_TateThesis_EulerFactors
-- name    : GroundTheory_GlobalFields_TateThesis_EulerFactors
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:20:45.982057+00:00
-- url     : https://prove2.me/theorems/3715e917-32ed-53f5-9c40-120b59d50b97
-- title:
--   Euler Factors
-- statement:
--   Definitions and structural lemmas for Euler Factors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactors.lean

import Mathlib
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
import Definitions.hex_f7.hex_af.Def_GroundTheory_GlobalFields_TateThesis_GlobalZeta
import Definitions.hex_5c.hex_f4.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex
open scoped NumberField.AdeleRing Real
namespace GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace HeckeCharacter
variable (χ : HeckeCharacter K)
def gammaFactor (s : ℂ) : ℂ := ∏ w, χ.infiniteGamma w s
def testFunction : 𝔸[K] → ℂ := schwartzBruhatTensor χ.infiniteSchwartz χ.finiteTestFun
end HeckeCharacter
end
end GroundTheory.Global


