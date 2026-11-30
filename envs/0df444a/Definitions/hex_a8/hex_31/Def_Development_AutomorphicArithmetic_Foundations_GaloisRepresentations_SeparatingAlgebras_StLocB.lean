-- Prove2me | Definitions.hex_a8.hex_31.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_StLocB
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_StLocB
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-30T15:49:47.550843+00:00
-- url     : https://prove2.me/theorems/a831ffe7-c414-562c-814a-05d2dc776fd7
-- title:
--   St Loc B
-- statement:
--   Definitions and structural lemmas for St Loc B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/StLocB.lean

import Definitions.hex_cc.hex_39.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_GammaConjAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
namespace UpperTheory.Gal.Gen
def DensSymm : Prop :=
  ∀ (n : ℕ) (t : ℂ) (z : Fin n → ℂˣ) (σ : Equiv.Perm (Fin n)), dens t (z ∘ σ) = dens t z
def GammaEig : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
    [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)] (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure]
    (z : Fin n → ℂˣ) (h : SphericalHecke μ (F := F) (n := n)) (g : GL (Fin n) F),
    ∫ x, (h : HeckeAlgebra μ) x * zonalSpherical μ z (g * x) ∂μ = evalAt z (satakeTransform μ h) * zonalSpherical μ z g
def InjAE : Prop := ∀ n : ℕ, ∀ᵐ θ : Fin n → UnitAddCircle, Function.Injective (pt θ)
end UpperTheory.Gal.Gen
end


