-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Swap.Half.integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:08:54.674616+00:00
-- url     : https://prove2.me/submissions/f9c8a69b-589f-48b1-8f13-f434fe9badf7

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_14.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DualLattice
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGLStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaGramDetEqOneOfSelfDualLatticeStatement
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity
import Theorems.hex_cc.hex_f1.Thm_GlobalTheory_UnitLemma_Swap_sigma_integral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
section Gen
variable {E : Type} [Field E] {C : Type} [CommRing C] [Algebra E C] [Module.Finite E C]
end Gen
section Orb
variable {O : Type} [CommRing O] {A A' : Type} [CommRing A] [Algebra O A] [CommRing A'] [Algebra O A']
end Orb
variable {K : UQ}
section Half
variable {C : Type} [CommRing C] [Algebra K.E C] [Algebra K.O C] [IsScalarTower K.O K.E C] [Module.Finite K.E C]
namespace Half
variable {B : InvAlg K} {e : B.A} {π : B.A →ₐ[K.E] C}
private theorem idempotent_mul_aeval_mul_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {e : S} (y : S)
    (he : e * e = e) (p : R[X]) : e * aeval (e * y) p = e * aeval y p := by
  have key : ∀ i : ℕ, e * e ^ i = e := by
    intro i
    induction i with
    | zero => rw [pow_zero, mul_one]
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, he]
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, mul_smul_comm, mul_pow, ← mul_assoc, key]
private theorem isIntegral_idempotent_mul_of_monic {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {e y : S}
    (he : e * e = e) (p : R[X]) (hp : p.Monic) (h0 : e * aeval y p = 0) : IsIntegral R (e * y) := by
  refine ⟨X * p, monic_X.mul hp, ?_⟩
  rw [← aeval_def, map_mul, aeval_X]
  calc e * y * aeval (e * y) p = y * (e * aeval (e * y) p) := by ring
  _ = 0 := by rw [idempotent_mul_aeval_mul_eq y he, h0, mul_zero]
end Half
namespace Half
variable {B : InvAlg K} {e : B.A} {π : B.A →ₐ[K.E] C}
end Half
end Half
end GlobalTheory.UnitLemma.Swap
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
variable {K : UQ}
variable {C : Type} [CommRing C] [Algebra K.E C] [Algebra K.O C] [IsScalarTower K.O K.E C] [Module.Finite K.E C]
open GlobalTheory.UnitLemma.Swap.Half
variable {B : InvAlg K} {e : B.A} {π : B.A →ₐ[K.E] C}
namespace GlobalTheory.UnitLemma.Swap.Half
theorem _root_.solution (h : Half B e π) {y : B.A} (h1 : IsIntegral K.O (π y)) (h2 : IsIntegral K.O (π (B.σ y))) :
    IsIntegral K.O y := by
  have hey : IsIntegral K.O (e * y) := by
    obtain ⟨p, hp, hpy⟩ := h1
    refine isIntegral_idempotent_mul_of_monic h.idem p hp ((h.ker _).1 ?_)
    have e1 : π (aeval y p) = aeval (π y) p :=
      (Polynomial.aeval_algHom_apply (π.restrictScalars K.O) y p).symm
    rw [e1, aeval_def]
    exact hpy
  have hez : IsIntegral K.O (e * B.σ y) := by
    obtain ⟨p, hp, hpy⟩ := h2
    refine isIntegral_idempotent_mul_of_monic h.idem p hp ((h.ker _).1 ?_)
    have e1 : π (aeval (B.σ y) p) = aeval (π (B.σ y)) p :=
      (Polynomial.aeval_algHom_apply (π.restrictScalars K.O) (B.σ y) p).symm
    rw [e1, aeval_def]
    exact hpy
  have hy : y = e * y + B.σ (e * B.σ y) := by rw [map_mul, B.σ_σ, ← add_mul, h.swap, one_mul]
  rw [hy]
  exact hey.add (sigma_integral B hez)
end GlobalTheory.UnitLemma.Swap.Half
