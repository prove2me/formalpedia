-- Prove2me | Definitions.hex_7a.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GluePlaces
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GluePlaces
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:52:54.049477+00:00
-- url     : https://prove2.me/theorems/7af0cc6a-4555-523e-a5f0-c437cf3c1fbc
-- title:
--   Glue Places
-- statement:
--   Definitions and structural lemmas for Glue Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GluePlaces.lean

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_fb.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableCpowDiscr
import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentIdealRat
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ComplexConjugate
namespace GlobalTheory.CompanionTheory.GlueSign
section Local
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
end Local
section Local2
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E]
end Local2
section Sym
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
instance isAbelianGalois_quadratic : IsAbelianGalois ℚ K := {}
end Sym
section Sym2
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
end Sym2
section Inf
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
end Inf
section Prod
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
attribute [local instance] galCommGroup
end Prod
section Root
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K]
end Root
section Root2
open Complex
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K] [IsTotallyComplex K]
end Root2
section Main
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
end Main
end GlobalTheory.CompanionTheory.GlueSign


