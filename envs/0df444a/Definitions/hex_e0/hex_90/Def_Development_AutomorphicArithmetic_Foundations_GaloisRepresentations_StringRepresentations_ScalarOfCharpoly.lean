-- Prove2me | Definitions.hex_e0.hex_90.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_ScalarOfCharpoly
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_ScalarOfCharpoly
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T14:57:17.43135+00:00
-- url     : https://prove2.me/theorems/e0902a63-93f7-55d9-bae8-f4556e89dc17
-- title:
--   Scalar Of Charpoly
-- statement:
--   Definitions and structural lemmas for Scalar Of Charpoly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/ScalarOfCharpoly.lean

import Definitions.hex_53.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_WeightsConj
import Definitions.hex_e5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilRepEquivOfCharpolyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial Module
open GlobalTheory GlobalTheory.WeilDeligne
namespace UpperTheory.GalN
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
end UpperTheory.GalN


