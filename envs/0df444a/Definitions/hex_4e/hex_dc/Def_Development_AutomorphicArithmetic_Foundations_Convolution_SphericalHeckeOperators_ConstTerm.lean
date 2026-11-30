-- Prove2me | Definitions.hex_4e.hex_dc.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_ConstTerm
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_ConstTerm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T15:47:21.546696+00:00
-- url     : https://prove2.me/theorems/4edced25-a78d-58f8-b612-52b6e57719f4
-- title:
--   Const Term
-- statement:
--   Definitions and structural lemmas for Const Term, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/ConstTerm.lean

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H
section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
def ctCell (l : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) : Set (GL (Fin n) F) :=
  {g | ∃ u ∈ unipotent F n, ∃ y ∈ iwahori F n, g = u * torusPow F n l * permGL F σ * y}
def ctBig (σ : Equiv.Perm (Fin n)) : Set (GL (Fin n) F) := {g | ∃ l, g ∈ ctCell l σ}
noncomputable def ctFun (σ : Equiv.Perm (Fin n)) (z : Fin n → ℂˣ) : GL (Fin n) F → ℂ :=
  (ctBig σ).indicator (sphericalFun (paramChar F z))
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)] (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure]
end


