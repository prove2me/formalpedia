-- Prove2me | Definitions.hex_51.hex_29.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_RedNorm
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_RedNorm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T03:22:08.604725+00:00
-- url     : https://prove2.me/theorems/5129bfe9-0bfe-5147-ba1e-a133f018e9e6
-- title:
--   Red Norm
-- statement:
--   Definitions and structural lemmas for Red Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/RedNorm.lean

import Mathlib
import Definitions.hex_e0.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_FrobeniusTwistedHilbertNinetyAlt
import Definitions.hex_0b.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_LiftVal
import Definitions.hex_cc.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_FrobFacts
import Definitions.hex_63.hex_03.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_InflFacts
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix Polynomial GlobalTheory.DZA GlobalTheory.LBC
open scoped Classical
namespace UpperTheory.Gal.InertialTypesAlt.L
section Val
variable {k K : Type} [Field k] [ValuativeRel k] [Field K] [ValuativeRel K] [Algebra k K]
  [ValuativeExtension k K]
end Val
section Int
variable {k K : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra k K]
  [ValuativeExtension k K]
end Int
section Norm
variable {k K : Type} [Field k] [Field K] [Algebra k K]
end Norm
section Lift
variable {K : Type} [Field K] [ValuativeRel K] {k F₀ F₁ : Type} [Field k] [Algebra k K] [Field F₀]
  [Field F₁] [Algebra F₀ F₁] {rK : 𝒪[K] →+* F₁} {s : K ≃ₐ[k] K} {sb : F₁ ≃ₐ[F₀] F₁} {n : ℕ}
end Lift
end UpperTheory.Gal.InertialTypesAlt.L


