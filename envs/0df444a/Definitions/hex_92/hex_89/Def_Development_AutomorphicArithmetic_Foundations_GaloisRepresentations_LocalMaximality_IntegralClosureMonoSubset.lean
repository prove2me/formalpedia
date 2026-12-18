-- Prove2me | Definitions.hex_92.hex_89.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_IntegralClosureMonoSubset
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_IntegralClosureMonoSubset
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T01:49:50.389053+00:00
-- url     : https://prove2.me/theorems/92894bca-69b2-5c4a-8dcb-2f48f44265d8
-- title:
--   Integral Closure Mono Subset
-- statement:
--   Definitions and structural lemmas for Integral Closure Mono Subset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/IntegralClosureMonoSubset.lean

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct
section ValuationRepresentative
variable {L : Type} [Field L] [Algebra ℂ L] {B : Subalgebra ℂ L} {e : B →ₐ[ℂ] ℂ}
end ValuationRepresentative
section Mono
variable {F K K' : Type} [Field F] [Field K] [Field K'] [Algebra ℂ F] [Algebra ℂ K] [Algebra ℂ K'] [Algebra F K]
  [IsScalarTower ℂ F K] {d : ℕ}
end Mono
section Main
variable {F K K' : Type} [Field F] [Field K] [Field K'] [Algebra ℂ F] [Algebra ℂ K] [Algebra ℂ K'] [Algebra F K]
  [IsScalarTower ℂ F K] [Algebra K K'] [IsScalarTower ℂ K K'] [Algebra F K'] [IsScalarTower F K K'] [IsScalarTower ℂ F K']
  {d : ℕ} (x : Fin (d + 1) → Fˣ) (j2 : K →ₐ[ℂ] K')
abbrev Xv (a : Fin (d + 1)) : K' := algebraMap F K' (x a)
abbrev Yv (a : Fin (d + 1)) : K' := j2 (algebraMap F K (x a))
end Main


