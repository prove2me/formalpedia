-- Prove2me | Definitions.hex_b4.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_MonodromyFreeOfNoRatio
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_MonodromyFreeOfNoRatio
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:25:49.487232+00:00
-- url     : https://prove2.me/theorems/b41e341b-931e-53aa-b82c-aebbc937587b
-- title:
--   Monodromy Free Of No Ratio
-- statement:
--   Definitions and structural lemmas for Monodromy Free Of No Ratio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/MonodromyFreeOfNoRatio.lean

import Definitions.hex_5a.hex_12.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_SphericalOfHasSat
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
namespace UpperTheory.GalN.V
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
def NoRatio (x : WD h) (g : ↥(Weil h)) : Prop := ∀ α ∈ x.eig g, ((normV w : ℕ) : ℂ) ^ deg g * α ∉ x.eig g
end UpperTheory.GalN.V


