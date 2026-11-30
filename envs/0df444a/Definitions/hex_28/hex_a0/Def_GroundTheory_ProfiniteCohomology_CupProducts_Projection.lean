-- Prove2me | Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
-- name    : GroundTheory_ProfiniteCohomology_CupProducts_Projection
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T21:33:07.003457+00:00
-- url     : https://prove2.me/theorems/28a0d956-46f4-5f7e-bc20-232f0459ff26
-- title:
--   Projection
-- statement:
--   Definitions and structural lemmas for Projection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Projection.lean

import Mathlib
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory TensorProduct
universe u
variable {k G : Type u} [CommRing k] [Group G]
section Coind
variable (U : Subgroup G) (A B : Rep.{u} k G)
def coindTensorRightFun (f : Rep.coind U.subtype (Rep.res U.subtype A)) (b : B) :
    Rep.coind U.subtype (Rep.res U.subtype (A ⊗ B)) :=
  ⟨fun x => (f.1 x ⊗ₜ[k] B.ρ x b : (A ⊗ B : Rep k G)), fun u x => by
    change f.1 (U.subtype u * x) ⊗ₜ[k] B.ρ (U.subtype u * x) b =
      A.ρ (u : G) (f.1 x) ⊗ₜ[k] B.ρ (u : G) (B.ρ x b)
    rw [f.2 u x, map_mul, Module.End.mul_apply]
    rfl⟩
def coindTensorLeftFun (a : A) (f : Rep.coind U.subtype (Rep.res U.subtype B)) :
    Rep.coind U.subtype (Rep.res U.subtype (A ⊗ B)) :=
  ⟨fun x => (A.ρ x a ⊗ₜ[k] f.1 x : (A ⊗ B : Rep k G)), fun u x => by
    change A.ρ (U.subtype u * x) a ⊗ₜ[k] f.1 (U.subtype u * x) =
      A.ρ (u : G) (A.ρ x a) ⊗ₜ[k] B.ρ (u : G) (f.1 x)
    rw [f.2 u x, map_mul, Module.End.mul_apply]
    rfl⟩
def coindTensorRight :
    Rep.coind U.subtype (Rep.res U.subtype A) ⊗ B ⟶
      Rep.coind U.subtype (Rep.res U.subtype (A ⊗ B)) :=
  Rep.ofHom ⟨TensorProduct.lift (LinearMap.mk₂ k (coindTensorRightFun U A B)
      (fun f f' b => Subtype.ext (funext fun x => TensorProduct.add_tmul _ _ _))
      (fun c f b => Subtype.ext (funext fun x => (TensorProduct.smul_tmul' _ _ _).symm))
      (fun f b b' => Subtype.ext (funext fun x => by
        change f.1 x ⊗ₜ[k] B.ρ x (b + b') = f.1 x ⊗ₜ[k] B.ρ x b + f.1 x ⊗ₜ[k] B.ρ x b'
        rw [map_add, TensorProduct.tmul_add]))
      (fun c f b => Subtype.ext (funext fun x => by
        change f.1 x ⊗ₜ[k] B.ρ x (c • b) = c • (f.1 x ⊗ₜ[k] B.ρ x b)
        rw [map_smul, TensorProduct.tmul_smul]))),
    fun g => TensorProduct.ext' fun f b => Subtype.ext (funext fun x => by
      change f.1 (x * g) ⊗ₜ[k] B.ρ x (B.ρ g b) = f.1 (x * g) ⊗ₜ[k] B.ρ (x * g) b
      rw [map_mul, Module.End.mul_apply])⟩
def coindTensorLeft :
    A ⊗ Rep.coind U.subtype (Rep.res U.subtype B) ⟶
      Rep.coind U.subtype (Rep.res U.subtype (A ⊗ B)) :=
  Rep.ofHom ⟨TensorProduct.lift (LinearMap.mk₂ k (coindTensorLeftFun U A B)
      (fun a a' f => Subtype.ext (funext fun x => by
        change A.ρ x (a + a') ⊗ₜ[k] f.1 x = A.ρ x a ⊗ₜ[k] f.1 x + A.ρ x a' ⊗ₜ[k] f.1 x
        rw [map_add, TensorProduct.add_tmul]))
      (fun c a f => Subtype.ext (funext fun x => by
        change A.ρ x (c • a) ⊗ₜ[k] f.1 x = c • (A.ρ x a ⊗ₜ[k] f.1 x)
        rw [map_smul, TensorProduct.smul_tmul']))
      (fun a f f' => Subtype.ext (funext fun x => TensorProduct.tmul_add _ _ _))
      (fun c a f => Subtype.ext (funext fun x => TensorProduct.tmul_smul _ _ _))),
    fun g => TensorProduct.ext' fun a f => Subtype.ext (funext fun x => by
      change A.ρ x (A.ρ g a) ⊗ₜ[k] f.1 (x * g) = A.ρ (x * g) a ⊗ₜ[k] f.1 (x * g)
      rw [map_mul, Module.End.mul_apply])⟩
variable [U.FiniteIndex]
attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex
end Coind
variable [TopologicalSpace G] [IsTopologicalGroup G]
section Composition
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →* G)
  (hφ : Continuous φ) {p : ℕ}
end Composition
section Projection
variable [CompactSpace G] (U : OpenSubgroup G) {A B : Rep.{u} k G} [IsDiscreteRep A]
  [IsDiscreteRep B] {p q n : ℕ}
instance isDiscreteRep_coind_res_tensor_right :
    IsDiscreteRep (Rep.coind (U : Subgroup G).subtype (Rep.res (U : Subgroup G).subtype A) ⊗ B) :=
  isDiscreteRep_tensor _ _
end Projection
end GroundTheory.ProfCoh


