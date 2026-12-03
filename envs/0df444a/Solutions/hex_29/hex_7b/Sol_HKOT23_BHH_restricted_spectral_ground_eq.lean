-- Prove2me | solution 1 for HKOT23.BHH.restricted_spectral_ground_eq
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:04:11.520356+00:00
-- url     : https://prove2.me/submissions/1ad8d9dc-a498-45d6-917f-f85b1d796605

import Definitions.hex_dc.hex_cb.Def_HKOT23Verified_HKOT23AmbientGroundSpaces
import Definitions.hex_76.hex_48.Def_HKOT23Verified_HKOT23AmbientMomentHamiltonian
import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
import Definitions.hex_0e.hex_de.Def_HKOT23Verified_HKOT23BHHGroundSpaceIntersection
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_c0.hex_62.Thm_HKOT23_BHH_positive_sum_kernel_iff
import Theorems.hex_5b.hex_44.Thm_HKOT23_BHH_spectralComplement_range
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false

namespace HKOT23.BHH

variable {J E : Type*} [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]



theorem mem_edgeGroundSpace (P : J → E →L[ℂ] E) (s : Finset J) (x : E) :
    x ∈ edgeGroundSpace P s ↔ ∀ j ∈ s,P j x=x := by
  simp only [edgeGroundSpace,Submodule.mem_iInf,LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,sub_eq_zero]





theorem edgeGroundProjection_isStarProjection (P : J → E →L[ℂ] E) (s : Finset J) :
    IsStarProjection (edgeGroundProjection P s) := isStarProjection_starProjection













end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace HKOT23.BHH
open Matrix





/-- Ground space of a sum of complementary orthogonal projections. This
is the first equivalence (56) in the proof of BHH16 Lemma 17. -/
theorem complementary_projection_sum_kernel_iff {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J]
    (P : I → Matrix J J ℂ) (hP : ∀ i,(P i).IsHermitian)
    (hPP : ∀ i,P i*P i=P i) (x : J → ℂ) :
    (∑ i,(1-P i))*ᵥx=0 ↔ ∀ i,(P i)*ᵥx=x := by
  rw [positive_sum_kernel_iff (fun i => 1-P i)
    (fun i => orthogonal_complement_posSemidef (P i) (hP i) (hPP i))]
  simp only [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero,eq_comm]



end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace HKOT23.BHH





theorem restrictedMomentHamiltonian_kernel_iff {b : ℕ} (hb : 2 ≤ b) (k : ℕ)
    (s : Finset (Fin (b-1))) (x : HKOT23.MomentIndex (2^b) k → ℂ) :
    restrictedMomentHamiltonian hb k s*ᵥx=0 ↔
      ∀ edge ∈ s,placedHaarProjector hb edge k*ᵥx=x := by
  have h := complementary_projection_sum_kernel_iff
    (fun edge : s => placedHaarProjector hb edge.val k)
    (fun edge => placedHaarProjector_isHermitian hb edge.val k)
    (fun edge => placedHaarProjector_idempotent hb edge.val k) x
  exact h.trans ⟨fun hf edge hedge => hf ⟨edge,hedge⟩,
    fun hf edge => hf edge.val edge.property⟩

theorem placedHaarMoment_apply_ofLp {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) (k : ℕ)
    (x : EuclideanSpace ℂ (HKOT23.MomentIndex (2^b) k)) :
    (placedHaarMoment hb edge k x).ofLp=placedHaarProjector hb edge k*ᵥx.ofLp := by
  have he := (Matrix.toEuclideanCLM (n := HKOT23.MomentIndex (2^b) k) (𝕜 := ℂ)).apply_symm_apply
    (placedHaarMoment hb edge k)
  exact (congrArg (fun T => (T x).ofLp) he).symm







end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.BHH



theorem spectralSupport_posSemidef {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) : (spectralSupport A hA).PosSemidef := by
  classical
  have hd : (Matrix.diagonal (fun i => if hA.eigenvalues i=0 then (0:ℂ) else 1)).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    split_ifs <;> norm_num
  simpa only [spectralSupport,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using
    hd.mul_mul_conjTranspose_same hA.eigenvectorUnitary.val

theorem spectralSupport_idempotent {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    spectralSupport A hA*spectralSupport A hA=spectralSupport A hA := by
  classical
  let D := Matrix.diagonal (fun i => if hA.eigenvalues i=0 then (0:ℂ) else 1)
  have hd : D*D=D := by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> simp
  let F := Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
  exact (F.map_mul' D D).symm.trans (congrArg F hd)



end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace HKOT23.BHH

theorem projection_eq_of_range_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (P Q : E →L[ℂ] E) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (h : P.range=Q.range) : P=Q := by
  obtain ⟨_,hp⟩ := isStarProjection_iff_eq_starProjection_range.mp hP
  obtain ⟨_,hq⟩ := isStarProjection_iff_eq_starProjection_range.mp hQ
  rw [hp,hq]
  congr 1

theorem euclidean_matrix_range {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) :
    ((Matrix.toEuclideanCLM (𝕜 := ℂ)) A).range=
      (LinearMap.range A.mulVecLin).map (WithLp.linearEquiv 2 ℂ (I → ℂ)).symm.toLinearMap := by
  ext x
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨A*ᵥy.ofLp,⟨y.ofLp,rfl⟩,?_⟩
    exact hy
  · rintro ⟨y,⟨z,hz⟩,hy⟩
    refine ⟨WithLp.toLp 2 z,?_⟩
    change WithLp.toLp 2 (A*ᵥz)=x
    exact (congrArg (WithLp.toLp 2) hz).trans hy













end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {b : ℕ} (hb : 2 ≤ b) (k : ℕ)
    (s : Finset (Fin (b-1))) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ))
      (1-HKOT23.BHH.spectralSupport (HKOT23.BHH.restrictedMomentHamiltonian hb k s)
        (HKOT23.BHH.restrictedMomentHamiltonian_posSemidef hb k s).isHermitian)=
      HKOT23.BHH.edgeGroundProjection (fun edge => HKOT23.BHH.placedHaarMoment hb edge k) s := by
  let A := HKOT23.BHH.restrictedMomentHamiltonian hb k s
  have hA := (HKOT23.BHH.restrictedMomentHamiltonian_posSemidef hb k s).isHermitian
  have hS : IsStarProjection (1-HKOT23.BHH.spectralSupport A hA) := by
    apply isStarProjection_iff'.mpr
    constructor
    · simp only [mul_sub,sub_mul,one_mul,mul_one,HKOT23.BHH.spectralSupport_idempotent,
        sub_self,sub_zero]
    · exact (Matrix.isHermitian_one.sub (HKOT23.BHH.spectralSupport_posSemidef A hA).isHermitian).star_eq
  apply HKOT23.BHH.projection_eq_of_range_eq _ _ (hS.map (Matrix.toEuclideanCLM (𝕜 := ℂ)))
    (HKOT23.BHH.edgeGroundProjection_isStarProjection _ _)
  rw [HKOT23.BHH.euclidean_matrix_range,HKOT23.BHH.spectralComplement_range]
  change (LinearMap.ker A.mulVecLin).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap=
    ((HKOT23.BHH.edgeGroundSpace (fun edge => HKOT23.BHH.placedHaarMoment hb edge k) s).starProjection).range
  rw [Submodule.range_starProjection]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [HKOT23.BHH.mem_edgeGroundSpace]
    have hf := (HKOT23.BHH.restrictedMomentHamiltonian_kernel_iff hb k s y).mp hy
    intro edge hedge
    apply WithLp.ofLp_injective
    rw [HKOT23.BHH.placedHaarMoment_apply_ofLp]
    exact hf edge hedge
  · intro hx
    refine ⟨x.ofLp,?_,rfl⟩
    apply (HKOT23.BHH.restrictedMomentHamiltonian_kernel_iff hb k s x.ofLp).mpr
    intro edge hedge
    rw [HKOT23.BHH.mem_edgeGroundSpace] at hx
    have he := congrArg WithLp.ofLp (hx edge hedge)
    rwa [HKOT23.BHH.placedHaarMoment_apply_ofLp] at he
