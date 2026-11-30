-- Prove2me | Definitions.hex_8a.hex_fa.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_TameLpOfCharIff
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_TameLpOfCharIff
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T06:01:36.729373+00:00
-- url     : https://prove2.me/theorems/8afa94ac-206d-5a71-ac86-1ce1dd2ecc70
-- title:
--   Tame Lp Of Char Iff
-- statement:
--   Definitions and structural lemmas for Tame Lp Of Char Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/TameLpOfCharIff.lean

import Mathlib
import Definitions.hex_bd.hex_2c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroCuspidalLL_1bce63c678141676
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.LocalParametersCuspidal.DZC
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
end PositivityTheory.LocalParametersCuspidal.DZC
end


