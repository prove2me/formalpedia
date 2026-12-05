-- Prove2me | solution 1 for GlobalTheory.T.mem_closure_iff_map_mem_matrixHomLattice_completion
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:17:29.636365+00:00
-- url     : https://prove2.me/submissions/462b7f1d-08fb-45c2-9db7-cb46bb062891

import Mathlib
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemClosureIffMapMemMatrixHomLatticeCompletion
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLat
import Definitions.hex_ff.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemClosureIffMapMemMatrixHomLatticeCompletionStatement
import Theorems.hex_98.hex_a4.Thm_GlobalTheory_VolAt_ClosureLat_approx_of_mem_span
import Theorems.hex_e9.hex_31.Thm_GlobalTheory_VolAt_ClosureLat_exists_doubleIndex_box_subset_nhds_const_of_antitone
import Theorems.hex_21.hex_5d.Thm_GlobalTheory_VolAt_ClosureLat_exists_pow_smul_mem_homLat
import Theorems.hex_c7.hex_89.Thm_GlobalTheory_VolAt_ClosureLat_exists_pow_smul_of_mem_homLat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.VolAt
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Matrix
open ClosureLat
theorem mem_closure_iff_map_mem_homLat {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) {W Qq : Type}
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [IsFractionRing W Qq] (p : ℕ)
    (hp : Irreducible (p : W)) (ρ : E →+* Qq)
    (h2 : ∀ (y : W) (n : ℕ), ∃ (x : 𝓞 E) (z : W), ρ x = algebraMap W Qq (y + (p : W) ^ n * z))
    (φ : P.adicCompletion E ≃+* Qq) (hφ : ∀ x : E, φ (algebraMap E (P.adicCompletion E) x) = ρ x)
    (hop : ∀ n : ℕ, IsOpen {z : P.adicCompletion E | ∃ w : W, φ z = algebraMap W Qq ((p : W) ^ n * w)})
    (hnb : ∀ U ∈ nhds (0 : P.adicCompletion E), ∃ n : ℕ,
      {z : P.adicCompletion E | ∃ w : W, φ z = algebraMap W Qq ((p : W) ^ n * w)} ⊆ U)
    {k k' : ℕ} (Y : Submodule (𝓞 E) (Matrix (Fin k') (Fin k) E)) (a : Matrix (Fin k) (Fin k) Qq)
    (b : Matrix (Fin k') (Fin k') Qq) (ha : IsUnit a.det) (hb : IsUnit b.det)
    (hY : ∀ A ∈ Y, A.map ρ ∈ homLat W (colSpan W a) (colSpan W b))
    (hT : homLat W (colSpan W a) (colSpan W b) ≤ Submodule.span W
      ((fun A : Matrix (Fin k') (Fin k) E => A.map ρ) '' (Y : Set (Matrix (Fin k') (Fin k) E))))
    (y : Matrix (Fin k') (Fin k) (P.adicCompletion E)) :
    y ∈ (Y.toAddSubgroup.map ((algebraMap E (P.adicCompletion E)).toAddMonoidHom.mapMatrix)).topologicalClosure ↔
      y.map φ ∈ homLat W (colSpan W a) (colSpan W b) := by
  obtain ⟨N, hN⟩ := exists_pow_smul_mem_homLat (W := W) hp a b hb
  obtain ⟨m, hm⟩ := exists_pow_smul_of_mem_homLat (W := W) hp a b ha
  constructor
  · intro hy
    let S : AddSubgroup (Matrix (Fin k') (Fin k) (P.adicCompletion E)) :=
      (homLat W (colSpan W a) (colSpan W b)).toAddSubgroup.comap
        ((φ : P.adicCompletion E →+* Qq).toAddMonoidHom.mapMatrix)
    have hS : ∀ d, d ∈ S ↔ d.map φ ∈ homLat W (colSpan W a) (colSpan W b) := fun d => Iff.rfl
    let U : Set (Matrix (Fin k') (Fin k) (P.adicCompletion E)) :=
      ⋂ i, ⋂ j, (fun d : Matrix (Fin k') (Fin k) (P.adicCompletion E) => d i j) ⁻¹'
        {z : P.adicCompletion E | ∃ w : W, φ z = algebraMap W Qq ((p : W) ^ N * w)}
    have hU : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (hop N).preimage (continuous_id.matrix_elem i j)
    have h0 : (0 : Matrix (Fin k') (Fin k) (P.adicCompletion E)) ∈ U := by
      simp only [U, Set.mem_iInter]
      exact fun i j => ⟨0, by simp⟩
    have hUS : U ⊆ S := by
      intro d hd
      simp only [U, Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq] at hd
      choose w hw using hd
      refine (hS d).2 ?_
      have : d.map φ = algebraMap W Qq ((p : W) ^ N) • (Matrix.of w).map (algebraMap W Qq) := by
        ext i j
        simp [hw i j]
      rw [this]
      exact hN _
    have hopen : IsOpen (S : Set (Matrix (Fin k') (Fin k) (P.adicCompletion E))) :=
      AddSubgroup.isOpen_of_mem_nhds S (Filter.mem_of_superset (hU.mem_nhds h0) hUS)
    have hle : Y.toAddSubgroup.map ((algebraMap E (P.adicCompletion E)).toAddMonoidHom.mapMatrix) ≤ S := by
      rintro _ ⟨A, hA, rfl⟩
      rw [hS]
      have : (((algebraMap E (P.adicCompletion E)).toAddMonoidHom.mapMatrix A).map φ) = A.map ρ := by
        ext i j
        simp [hφ]
      rw [this]
      exact hY A hA
    exact (hS y).1 (AddSubgroup.topologicalClosure_minimal _ hle (AddSubgroup.isClosed_of_isOpen S hopen) hy)
  · intro hy
    rw [← SetLike.mem_coe, AddSubgroup.topologicalClosure_coe, mem_closure_iff_nhds]
    intro U hU
    have hV : (fun d : Matrix (Fin k') (Fin k) (P.adicCompletion E) => y + d) ⁻¹' U ∈
        nhds (0 : Matrix (Fin k') (Fin k) (P.adicCompletion E)) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU)
    have hanti : Antitone fun n : ℕ => {z : P.adicCompletion E | ∃ w : W, φ z = algebraMap W Qq ((p : W) ^ n * w)} := by
      intro n n' hnn z hz
      obtain ⟨w, hw⟩ := hz
      refine ⟨(p : W) ^ (n' - n) * w, ?_⟩
      rw [hw, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hnn]
    obtain ⟨n, hn⟩ := exists_doubleIndex_box_subset_nhds_const_of_antitone (ι := Fin k') (κ := Fin k) (0 : P.adicCompletion E)
      (fun n : ℕ => {z : P.adicCompletion E | ∃ w : W, φ z = algebraMap W Qq ((p : W) ^ n * w)}) hanti hnb _ hV
    obtain ⟨A, hAY, M, hM⟩ := approx_of_mem_span (ϖ := (p : W)) ρ h2 Y m (fun A hA => hm _ (hY A hA)) (hT hy) n
    refine ⟨(algebraMap E (P.adicCompletion E)).toAddMonoidHom.mapMatrix A, ?_, ⟨A, hAY, rfl⟩⟩
    have hd : (algebraMap E (P.adicCompletion E)).toAddMonoidHom.mapMatrix A - y ∈
        (fun d : Matrix (Fin k') (Fin k) (P.adicCompletion E) => y + d) ⁻¹' U := by
      refine hn fun i j => ⟨-M i j, ?_⟩
      have e1 := congrFun (congrFun hM i) j
      simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at e1
      have e2 : φ (((algebraMap E (P.adicCompletion E)).toAddMonoidHom.mapMatrix A - y) i j) =
          ρ (A i j) - φ (y i j) := by
        simp [hφ]
      refine e2.trans ?_
      simp only [map_mul, map_neg] at e1 ⊢
      linear_combination -e1
    simpa using hd
end GlobalTheory.VolAt
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Matrix GlobalTheory.VolAt
set_option maxHeartbeats 1000000
theorem solution : ∀ {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) {W Qq : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [IsFractionRing W Qq] (p : ℕ) (hp : Irreducible (p : W)) (ρ : E →+* Qq) (h2 : ∀ (y : W) (n : ℕ), ∃ (x : 𝓞 E) (z : W), ρ x = algebraMap W Qq (y + (p : W) ^ n * z)) (φ : P.adicCompletion E ≃+* Qq) (hφ : ∀ x : E, φ (algebraMap E (P.adicCompletion E) x) = ρ x) (hop : ∀ n : ℕ, IsOpen {z : P.adicCompletion E | ∃ w : W, φ z = algebraMap W Qq ((p : W) ^ n * w)}) (hnb : ∀ U ∈ nhds (0 : P.adicCompletion E), ∃ n : ℕ, {z : P.adicCompletion E | ∃ w : W, φ z = algebraMap W Qq ((p : W) ^ n * w)} ⊆ U) {k k' : ℕ} (Y : Submodule (𝓞 E) (Matrix (Fin k') (Fin k) E)) (a : Matrix (Fin k) (Fin k) Qq) (b : Matrix (Fin k') (Fin k') Qq) (ha : IsUnit a.det) (hb : IsUnit b.det) (hY : ∀ A ∈ Y, A.map ρ ∈ homLat W (colSpan W a) (colSpan W b)) (hT : homLat W (colSpan W a) (colSpan W b) ≤ Submodule.span W ((fun A : Matrix (Fin k') (Fin k) E => A.map ρ) '' (Y : Set (Matrix (Fin k') (Fin k) E)))) (y : Matrix (Fin k') (Fin k) (P.adicCompletion E)), y ∈ (Y.toAddSubgroup.map ((algebraMap E (P.adicCompletion E)).toAddMonoidHom.mapMatrix)).topologicalClosure ↔ y.map φ ∈ homLat W (colSpan W a) (colSpan W b) := by
  first | exact @GlobalTheory.VolAt.mem_closure_iff_map_mem_homLat | exact GlobalTheory.VolAt.mem_closure_iff_map_mem_homLat | (intros; apply GlobalTheory.VolAt.mem_closure_iff_map_mem_homLat <;> assumption)
