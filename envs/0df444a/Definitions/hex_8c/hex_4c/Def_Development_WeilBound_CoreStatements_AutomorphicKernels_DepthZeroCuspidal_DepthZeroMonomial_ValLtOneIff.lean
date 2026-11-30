-- Prove2me | Definitions.hex_8c.hex_4c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_DepthZeroMonomial_ValLtOneIff
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_DepthZeroMonomial_ValLtOneIff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T06:15:17.893244+00:00
-- url     : https://prove2.me/theorems/8c4cb298-91d8-514e-95e8-ed200bd09d60
-- title:
--   Val Lt One Iff
-- statement:
--   Definitions and structural lemmas for Val Lt One Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/DepthZeroMonomial/ValLtOneIff.lean

import Mathlib
import Definitions.hex_1c.hex_6c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsLevelOne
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Whittaker PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.DzMono
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
end PositivityTheory.DzMono
end


