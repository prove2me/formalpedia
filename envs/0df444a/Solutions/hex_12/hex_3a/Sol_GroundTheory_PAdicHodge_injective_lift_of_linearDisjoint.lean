-- Prove2me | solution 1 for GroundTheory.PAdicHodge.injective_lift_of_linearDisjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:09:25.097377+00:00
-- url     : https://prove2.me/submissions/7b08eca2-f4b6-418c-aed1-c14e6705e94e

import Mathlib
import Definitions.hex_55.hex_a1.Def_GroundTheory_PAdicHodge_BCrisTensorKAlg
import Theorems.hex_07.hex_cf.Thm_GroundTheory_PAdicHodge_le_natDegree_minpoly_of_linearDisjoint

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
open GroundTheory GroundTheory.PAdicHodge
open Polynomial TensorProduct
variable {K₀ C E : Type*} [Field K₀] [Field C] [Field E] [Algebra K₀ C] [Algebra K₀ E]
  (j : C →ₐ[K₀] E) (F : IntermediateField K₀ E) (M N : IntermediateField K₀ C)
  (L : Type*) [Field L] [Algebra K₀ L] [Algebra L C] [IsScalarTower K₀ L C]
namespace GroundTheory.PAdicHodge
theorem _root_.solution [FiniteDimensional K₀ L] [Algebra.IsSeparable K₀ L]
    (hM : ∀ y : C, j y ∈ F → y ∈ M)
    (hN : ∀ x : L, ((minpoly K₀ x).map (algebraMap K₀ N)).Splits)
    (hdisj : (M ⊓ N).LinearDisjoint L) :
    Function.Injective (Algebra.TensorProduct.lift (j.comp (IsScalarTower.toAlgHom K₀ L C)) F.val
      fun _ _ => Commute.all _ _) := by
  let pb := Field.powerBasisOfFiniteOfSeparable K₀ L
  set x : E := j (algebraMap L C pb.gen) with hx
  have hle := le_natDegree_minpoly_of_linearDisjoint j F M N L pb hM (hN pb.gen) hdisj
  have li : LinearIndependent F (fun k : Fin pb.dim => x ^ (k : ℕ)) :=
    (linearIndependent_pow x).comp (Fin.castLE hle) (Fin.castLE_injective hle)
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left pb.basis z
  have hc : c = 0 := by
    ext k
    have h3 := Fintype.linearIndependent_iff.1 li (fun k => c k) (by
      rw [map_finsuppSum, Finsupp.sum_fintype _ _ (by simp)] at hz
      rw [← hz]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.TensorProduct.lift_tmul, PowerBasis.coe_basis, Algebra.smul_def, mul_comm]
      simp [x, map_pow])
    simpa using h3 k
  rw [hc, Finsupp.sum_zero_index]
end GroundTheory.PAdicHodge
