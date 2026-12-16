-- Prove2me | Definitions.hex_c0.hex_d7.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ReMulSignatureIPosOfHermitianTraceFormula
-- name    : Development_AutomorphicArithmetic_PAdicLatticeApproximation_ReMulSignatureIPosOfHermitianTraceFormula
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T11:24:56.69168+00:00
-- url     : https://prove2.me/theorems/c0d73a2d-f581-5871-81cd-4a65bd4fecc6
-- title:
--   Re Mul Signature IPos Of Hermitian Trace Formula
-- statement:
--   Definitions and structural lemmas for Re Mul Signature IPos Of Hermitian Trace Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ReMulSignatureIPosOfHermitianTraceFormula.lean

import Definitions.hex_32.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LineBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo Polynomial
open scoped Matrix TensorProduct Classical
open scoped ComplexOrder
open UpperTheory.Gal.W2
section
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {G : HTGroup p}
noncomputable def thR (th : VQ D →+ Arch G) : ℝ ⊗[ℚ] VQ D →ₗ[ℝ] Arch G :=
  LinearMap.liftBaseChange ℝ th.toRatLinearMap
end


