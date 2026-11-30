-- Prove2me | solution 1 for GroundTheory.PAdicHodge.le_natDegree_minpoly_of_linearDisjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:15:31.804852+00:00
-- url     : https://prove2.me/submissions/cf9b2141-0bc7-49fc-8b53-c76b3d9cede2

import Mathlib
import Definitions.hex_55.hex_a1.Def_GroundTheory_PAdicHodge_BCrisTensorKAlg
import Theorems.hex_80.hex_f1.Thm_GroundTheory_PAdicHodge_mem_lifts_of_dvd_map_of_splits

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
theorem _root_.solution (pb : PowerBasis K₀ L)
    (hM : ∀ y : C, j y ∈ F → y ∈ M)
    (hN : ((minpoly K₀ pb.gen).map (algebraMap K₀ N)).Splits)
    (hdisj : (M ⊓ N).LinearDisjoint L) :
    pb.dim ≤ (minpoly F (j (algebraMap L C pb.gen))).natDegree := by
  set α : C := algebraMap L C pb.gen with hα
  set x : E := j α with hx
  set n := pb.dim
  set P := minpoly K₀ pb.gen
  let f : L →ₐ[K₀] E := j.comp (IsScalarTower.toAlgHom K₀ L C)
  have hfx : f pb.gen = x := rfl
  have hxint : IsIntegral F x := by
    have h1 : IsIntegral K₀ x := hfx ▸ (pb.isIntegral_gen).map f
    exact h1.tower_top
  set m := minpoly F x
  have hm0 : m ≠ 0 := minpoly.ne_zero hxint
  have hP0 : P ≠ 0 := minpoly.ne_zero pb.isIntegral_gen

  have hPx : aeval x P = 0 := by
    rw [← hfx, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hdvdF : m ∣ P.map (algebraMap K₀ F) :=
    minpoly.dvd F x (by rw [Polynomial.aeval_map_algebraMap]; exact hPx)
  let i : N →+* E := j.toRingHom.comp (algebraMap N C)
  have hi : i.comp (algebraMap K₀ N) = algebraMap K₀ E := by
    ext a
    simp only [i, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes]
  have hFE : (algebraMap F E).comp (algebraMap K₀ F) = algebraMap K₀ E :=
    (IsScalarTower.algebraMap_eq K₀ F E).symm
  have hdvdE : m.map (algebraMap F E) ∣ (P.map (algebraMap K₀ N)).map i := by
    rw [Polynomial.map_map, hi, ← hFE, ← Polynomial.map_map]
    exact Polynomial.map_dvd _ hdvdF
  have hlift := mem_lifts_of_dvd_map_of_splits i hN (Polynomial.map_ne_zero hP0)
    ((minpoly.monic hxint).map _) hdvdE
  obtain ⟨D, hD⟩ := (Polynomial.mem_lifts _).1 hlift
  have hiinj : Function.Injective i := i.injective
  have hDdeg : D.natDegree = m.natDegree := by
    rw [← natDegree_map_eq_of_injective hiinj, hD,
      natDegree_map_eq_of_injective (algebraMap F E).injective]

  have hcoeff : ∀ k, ((D.coeff k : N) : C) ∈ M ⊓ N := by
    intro k
    refine ⟨hM _ ?_, (D.coeff k).2⟩
    have e : j ((D.coeff k : N) : C) = (D.map i).coeff k := by
      rw [coeff_map]; rfl
    rw [e, hD, coeff_map]
    exact (m.coeff k).2

  have hDα : (D.map (algebraMap N C)).eval α = 0 := by
    have h0 : j.toRingHom ((D.map (algebraMap N C)).eval α) = 0 := by
      rw [Polynomial.eval_map, Polynomial.hom_eval₂]
      change D.eval₂ i x = 0
      rw [← Polynomial.eval_map, hD, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
    exact (map_eq_zero_iff _ j.toRingHom.injective).1 h0
  by_contra hlt
  rw [not_le] at hlt
  have hDlt : (D.map (algebraMap N C)).natDegree < n := by
    rw [natDegree_map_eq_of_injective (algebraMap N C).injective, hDdeg]
    exact hlt
  have hsum := hDα
  rw [Polynomial.eval_eq_sum_range' hDlt,
    ← Fin.sum_univ_eq_sum_range (fun k => (D.map (algebraMap N C)).coeff k * α ^ k) n] at hsum
  have li := hdisj.linearIndependent_right' pb.basis.linearIndependent
  have hzero := Fintype.linearIndependent_iff.1 li (fun k => ⟨((D.coeff k : N) : C), hcoeff k⟩) (by
    rw [← hsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Function.comp_apply, PowerBasis.coe_basis, map_pow, Algebra.smul_def, coeff_map]
    rfl)
  have hD0 : D = 0 := by
    refine Polynomial.ext fun k => ?_
    rw [Polynomial.coeff_zero]
    by_cases hk : k < n
    · have h1 := congrArg Subtype.val (hzero ⟨k, hk⟩)
      simpa using h1
    · exact coeff_eq_zero_of_natDegree_lt (p := D) (n := k) (by rw [hDdeg]; omega)
  apply hm0
  have h2 := hD
  rw [hD0, Polynomial.map_zero] at h2
  exact (Polynomial.map_eq_zero_iff (algebraMap F E).injective).1 h2.symm
end GroundTheory.PAdicHodge
