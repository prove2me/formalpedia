-- Prove2me | Definitions.hex_18.hex_1d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_DzcDegOneFwd
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_DzcDegOneFwd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:08:28.440344+00:00
-- url     : https://prove2.me/theorems/181d6d52-698f-5e15-9a23-03a24cfdc10c
-- title:
--   Dzc Deg One Fwd
-- statement:
--   Definitions and structural lemmas for Dzc Deg One Fwd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/DzcDegOneFwd.lean

import Mathlib
import Definitions.hex_e2.hex_cf.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_DegOneOfChar
import Definitions.hex_9b.hex_ef.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_FixedOfCharNeBotIff
import Definitions.hex_8a.hex_fa.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_TameLpOfCharIff
import Definitions.hex_33.hex_d4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_LeviInductionForms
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


