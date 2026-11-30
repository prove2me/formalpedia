-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.BaseChange.exists_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:31:39.943248+00:00
-- url     : https://prove2.me/submissions/f1b7fae3-80c3-4523-ab48-50abd5ea68ed

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_51.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NatDegreeMinpolyEqOfClosed
import Definitions.hex_6d.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelOverDvrExtension
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.BaseChange
noncomputable section
open MvPolynomial
namespace GlobalTheory.CompanionTheory.Ar.Num.BaseChange
theorem _root_.solution {O O' σ : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [CommRing O']
    [IsDomain O'] [Algebra O O'] (hinj : Function.Injective (algebraMap O O'))
    (f : MvPolynomial σ O') :
    ∃ (r : ℕ) (e : Fin r → O') (g : Fin r → MvPolynomial σ O), LinearIndependent O e ∧
      f = ∑ i, C (e i) * MvPolynomial.map (algebraMap O O') (g i) := by
  classical
  let M : Submodule O O' := Submodule.span O (↑(f.support.image (fun m => coeff m f)) : Set O')
  haveI : Module.Finite O M := Module.Finite.span_of_finite O (Finset.finite_toSet _)
  haveI : FaithfulSMul O O' := (faithfulSMul_iff_algebraMap_injective O O').2 hinj
  haveI : Module.Free O M := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis O M
  have hm : ∀ m, coeff m f ∈ M := by
    intro m
    by_cases h : m ∈ f.support
    · exact Submodule.subset_span (by simpa using ⟨m, by simpa using h, rfl⟩)
    · rw [notMem_support_iff.1 h]
      exact M.zero_mem
  let cm : (σ →₀ ℕ) → M := fun m => ⟨coeff m f, hm m⟩
  let g : Fin (Module.finrank O M) → MvPolynomial σ O :=
    fun i => ∑ m ∈ f.support, monomial m (b.repr (cm m) i)
  have hg : ∀ m i, coeff m (g i) = b.repr (cm m) i := by
    intro m i
    by_cases h : m ∈ f.support
    · simp [g, coeff_sum, coeff_monomial, h]
    · have h0 : cm m = 0 := Subtype.ext (notMem_support_iff.1 h)
      simp [g, coeff_sum, coeff_monomial, h, h0]
  refine ⟨_, fun i => (b i : O'), g, ?_, ?_⟩
  · exact b.linearIndependent.map' M.subtype (Submodule.ker_subtype _)
  · ext m
    have h1 : (cm m : O') = ∑ i, b.repr (cm m) i • (b i : O') := by
      have h := congrArg (fun z : M => (z : O')) (b.sum_repr (cm m))
      simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] at h
      exact h.symm
    have h2 : coeff m f = (cm m : O') := rfl
    rw [h2, h1, coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_C_mul, coeff_map, hg, Algebra.smul_def, mul_comm]
end GlobalTheory.CompanionTheory.Ar.Num.BaseChange
