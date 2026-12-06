-- Prove2me | Definitions.hex_f6.hex_26.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_ExistsLocalQuadraticGaloisDataAtNonsplitPlace
-- name    : Development_AutomorphicArithmetic_UnitaryInvolutions_ExistsLocalQuadraticGaloisDataAtNonsplitPlace
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T20:12:44.481615+00:00
-- url     : https://prove2.me/theorems/f6262a62-564b-559e-8881-d8e5b2d38cef
-- title:
--   Exists Local Quadratic Galois Data At Nonsplit Place
-- statement:
--   Definitions and structural lemmas for Exists Local Quadratic Galois Data At Nonsplit Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnitaryInvolutions/ExistsLocalQuadraticGaloisDataAtNonsplitPlace.lean

import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_87.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_IsHerm
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
namespace UpperTheory.G3.FixRing
section Abstract
variable {O : Type} [CommRing O]
abbrev S (c : O →+* O) : Subring O := c.eqLocus (RingHom.id O)
noncomputable def cE (c : O →+* O) (hc : ∀ x, c (c x) = x) : O ≃ₐ[S c] O :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom c c (RingHom.ext hc) (RingHom.ext hc)) (fun r => r.2)
end Abstract
section Val
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end Val
section Main
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end Main
end UpperTheory.G3.FixRing


