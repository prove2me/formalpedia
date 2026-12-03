-- Prove2me | Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
-- name    : GroundTheory_AutomorphicForms_Satake
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T05:28:49.377251+00:00
-- url     : https://prove2.me/theorems/744080fb-941b-5b99-9645-43e865705e2c
-- title:
--   Satake
-- statement:
--   Definitions and structural lemmas for Satake, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Satake.lean

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
import Definitions.hex_d1.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideLast
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_9d.hex_41.Thm_GroundTheory_Automorphic_Spherical_satakeTransform_injective
import Theorems.hex_82.hex_05.Thm_GroundTheory_Automorphic_Spherical_satakeTransform_mem_symmetric
import Theorems.hex_1a.hex_5e.Thm_GroundTheory_Automorphic_Spherical_symmetricLaurent_le_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
namespace GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra HeckeAlgebraLevel AddMonoidAlgebra
namespace Spherical
variable {n : ℕ}
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
section Measure
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
theorem range_satakeTransform :
    (satakeTransform μ (F := F) (n := n)).range = symmetricLaurent n := by
  refine le_antisymm (fun p hp => ?_) symmetricLaurent_le_range
  obtain ⟨h, rfl⟩ := (AlgHom.mem_range _).1 hp
  exact satakeTransform_mem_symmetric h
variable (μ) in

def satakeEquiv : SphericalHecke μ (F := F) (n := n) ≃ₐ[ℂ] symmetricLaurent n :=
  (AlgEquiv.ofInjective (satakeTransform μ) satakeTransform_injective).trans
    (Subalgebra.equivOfEq _ _ range_satakeTransform)
def IsSatakeParameter {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure]
    (z : Fin n → ℂˣ) : Prop :=
  ∀ (h : SphericalHecke μ (F := F) (n := n)), ∀ v ∈ fixedVectors ρ (integralGL F n),
    heckeAct μ ρ (h : HeckeAlgebra μ) v = evalAt z (satakeTransform μ h) • v
end Measure
section Classification
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
end Classification
end Spherical
end GroundTheory.Automorphic


