-- Prove2me | solution 1 for GlobalTheory.AdeleBaseChange.isOpen_of_tmul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:51:34.398529+00:00
-- url     : https://prove2.me/submissions/1e507f00-50c3-4eb4-b9d2-9e1b9d2725be

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_b4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorFiniteAdeleEquiv
import Definitions.hex_e4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousSymmFinite
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_58.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalOrderFiniteAdeles
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7a.hex_82.Thm_GlobalTheory_AdLat_OpenLat_nsmul_integral_mem_nhds
import Theorems.hex_74.hex_25.Thm_GlobalTheory_AdeleBaseChange_exists_nat_mul_integral
import Theorems.hex_94.hex_5f.Thm_GlobalTheory_IntegralFinAdele_exists_nat_mul_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open GlobalTheory GlobalTheory.AdeleBaseChange
namespace GlobalTheory.AdeleBaseChange
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (S : AddSubgroup (Af F ⊗[F] E))
    (hS : ∀ a : Af F, (∀ v, a v ∈ v.adicCompletionIntegers F) → ∀ x : 𝓞 E, a ⊗ₜ[F] (x : E) ∈ S) :
    IsOpen (S : Set (Af F ⊗[F] E)) := by
  classical
  haveI : IsModuleTopology (Af F) (Af F ⊗[F] E) := ⟨rfl⟩
  haveI : IsTopologicalAddGroup (Af F ⊗[F] E) := IsModuleTopology.topologicalAddGroup (Af F) _
  refine S.isOpen_of_mem_nhds (g := 0) ?_
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  let b := Module.finBasis F E
  let B := Algebra.TensorProduct.basis (Af F) b
  obtain ⟨D, hD, hb⟩ := exists_nat_mul_integral (Finset.univ.image b)
  choose o ho using fun i => hb _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hn : ∀ᶠ z : Af F ⊗[F] E in 𝓝 0, ∀ k, ∃ a : Af F,
      (∀ v, a v ∈ v.adicCompletionIntegers F) ∧ B.repr z k = D • a := by
    rw [Filter.eventually_all]
    intro k
    have hc : Continuous fun z : Af F ⊗[F] E => B.coord k z :=
      IsModuleTopology.continuous_of_linearMap (B.coord k)
    have := GlobalTheory.AdLat.OpenLat.nsmul_integral_mem_nhds F D hD
    have h0 : B.coord k (0 : Af F ⊗[F] E) = 0 := map_zero _
    exact hc.continuousAt.preimage_mem_nhds (x := 0) (h0 ▸ this)
  refine Filter.mem_of_superset hn fun z hz => ?_
  choose a ha hza using hz
  rw [← B.sum_repr z]
  refine sum_mem fun k _ => ?_
  have e : B.repr z k • B k = a k ⊗ₜ[F] ((o k : 𝓞 E) : E) := by
    change _ = a k ⊗ₜ[F] algebraMap (𝓞 E) E (o k)
    rw [ho, hza, Algebra.TensorProduct.basis_apply, TensorProduct.tmul_smul, smul_assoc]
    congr 1
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [e]
  exact hS _ (ha k) _
end GlobalTheory.AdeleBaseChange
