-- Prove2me | Definitions.hex_d4.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_SsCalcP
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_SsCalcP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T09:48:56.702603+00:00
-- url     : https://prove2.me/theorems/d41b9cea-04e8-5a03-bc1c-782a526831b1
-- title:
--   Ss Calc P
-- statement:
--   Definitions and structural lemmas for Ss Calc P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SemisimpleLevels/SsCalcP.lean

import Definitions.hex_a0.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_CsdSsOfFull
import Definitions.hex_b5.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationOperations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.CompanionTheory.RelOpsLeaf
namespace UpperTheory.V.Lev
variable {K Ω : Type} [Field Ω] [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω] {A : ValuationSubring Ω}
  {v : HeightOneSpectrum (𝓞 K)} {h : IsPlaceOver A v}
end UpperTheory.V.Lev


