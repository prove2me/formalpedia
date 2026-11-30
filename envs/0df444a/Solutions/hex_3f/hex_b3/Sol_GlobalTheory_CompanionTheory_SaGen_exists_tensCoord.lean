-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.exists_tensCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:00:53.982679+00:00
-- url     : https://prove2.me/submissions/b76d56ee-657e-48bb-808b-ed07a18ce98b

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_c1.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseVectorPairTwoPlaces
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen
variable {F E : Type} [Field F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SaGen
theorem _root_.solution (K : Type) [NontriviallyNormedField K] [Algebra F K] {ι : Type} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι F E) :
    ∃ ψ : (ι → K) → K ⊗[F] E, Continuous ψ ∧ Function.Surjective ψ ∧
      ∀ c : ι → F, ψ (fun i => algebraMap F K (c i)) = inclR K (∑ i, c i • b i) := by
  haveI : IsModuleTopology K (K ⊗[F] E) := ⟨rfl⟩
  haveI : ContinuousAdd (K ⊗[F] E) := IsModuleTopology.toContinuousAdd K (K ⊗[F] E)
  haveI : ContinuousSMul K (K ⊗[F] E) := IsModuleTopology.toContinuousSMul K (K ⊗[F] E)
  let e := (Algebra.TensorProduct.basis K b).equivFun
  refine ⟨e.symm, IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap, e.symm.surjective, fun c => ?_⟩
  change (Algebra.TensorProduct.basis K b).equivFun.symm _ = (1 : K) ⊗ₜ[F] (∑ i, c i • b i)
  rw [Module.Basis.equivFun_symm_apply, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]
end GlobalTheory.CompanionTheory.SaGen
