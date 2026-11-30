-- Prove2me | solution 1 for GlobalTheory.ArchUnitaryUnimod.exists_stab_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:16:18.686072+00:00
-- url     : https://prove2.me/submissions/af257242-4d76-4ca5-bbf4-284aff940290

import Mathlib
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_50.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ArchimedeanUnitaryGroupStabilisersUnimodular
import Theorems.hex_60.hex_31.Thm_GlobalTheory_ArchUnitaryUnimod_OrthSplit_exists_equiv
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_55.hex_1b.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_exists_equiv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open MeasureTheory NumberField IsDedekindDomain Matrix Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicUnimod
  GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure
open Formalism.UG (UJ cT cT_mul)
open scoped TensorProduct NNReal
noncomputable section
namespace GlobalTheory.ArchUnitaryUnimod
section Blocks
variable {A : Type} [CommRing A] {n m k : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype k] [DecidableEq k] {σ : A →+* A} {J : Matrix n n A}
  {B : Matrix n m A} {C : Matrix m n A} {X : Matrix n k A} {Y : Matrix k n A}
end Blocks
private theorem isTopologicalRing_tensorProduct {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R] :
    IsTopologicalRing (R ⊗[F] E) := by
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have : IsModuleTopology R (R ⊗[F] E) := ⟨rfl⟩
  exact IsModuleTopology.isTopologicalRing R (R ⊗[F] E)
private theorem orthSplit_submatrix_succ_of_zero_entries {A : Type} [CommRing A] {σ : A →+* A} {M : ℕ}
    {J P Q : Matrix (Fin (M + 1)) (Fin (M + 1)) A} (hQ : Q * P = 1)
    (h01 : ∀ j : Fin M, (cT σ P * J * P) 0 j.succ = 0) (h10 : ∀ j : Fin M, (cT σ P * J * P) j.succ 0 = 0) (hJ : IsUnit J) :
    OrthSplit σ J (P.submatrix id Fin.succ) (Q.submatrix Fin.succ id) (P.submatrix id fun _ : Fin 1 => 0)
      (Q.submatrix (fun _ : Fin 1 => 0) id) := by
  have hPQ : P * Q = 1 := by
    rw [← Matrix.inv_eq_left_inv hQ]
    exact Matrix.mul_nonsing_inv P (Matrix.isUnit_det_of_left_inverse hQ)
  have hs : ∀ {s t : Type} (U V : Matrix (Fin (M + 1)) (Fin (M + 1)) A) (e : s → Fin (M + 1)) (f : t → Fin (M + 1)),
      U.submatrix e id * V.submatrix id f = (U * V).submatrix e f := fun U V e f => by
    ext i j
    simp [Matrix.mul_apply]
  have hs1 : ∀ {s : Type} (U V : Matrix (Fin (M + 1)) (Fin (M + 1)) A) (e : s → Fin (M + 1)),
      U.submatrix e id * V = (U * V).submatrix e id := fun U V e => by
    ext i j
    simp [Matrix.mul_apply]
  have hcT : ∀ {s t : Type} (e : s → Fin (M + 1)) (f : t → Fin (M + 1)),
      cT σ (P.submatrix e f) = (cT σ P).submatrix f e := fun e f => by
    ext i j
    rfl
  unfold OrthSplit
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hJ⟩
  · rw [hs, hQ]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · rw [Matrix.submatrix_apply, Matrix.one_apply_ne (fun h => hij (Fin.succ_injective _ h)), Matrix.one_apply_ne hij]
  · ext i j
    have e := congrFun (congrFun hPQ i) j
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at e
    rw [← e, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, add_comm]
    rfl
  · rw [hs, hQ]
    ext i j
    rw [Matrix.submatrix_apply, Matrix.one_apply_ne (Fin.succ_ne_zero i), Matrix.zero_apply]
  · rw [hs, hQ]
    ext i j
    rw [Matrix.submatrix_apply, Matrix.one_apply_ne (Fin.succ_ne_zero j).symm, Matrix.zero_apply]
  · rw [hs, hQ]
    ext i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    simp
  · rw [hcT, hs1, hs]
    ext i j
    exact h10 i
  · rw [hcT, hs1, hs]
    ext i j
    exact h01 j
private theorem orthSplit_map {A A' : Type} [CommRing A] [CommRing A'] {n m k : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] {σ : A →+* A} {σ' : A' →+* A'} {π : A →+* A'}
    (hπ : ∀ x, π (σ x) = σ' (π x)) {J : Matrix n n A} {B : Matrix n m A} {C : Matrix m n A} {X : Matrix n k A}
    {Y : Matrix k n A} (h : OrthSplit σ J B C X Y) :
    OrthSplit σ' (J.map π) (B.map π) (C.map π) (X.map π) (Y.map π) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hJ⟩ := h
  have m0 : ∀ {p q : Type}, (0 : Matrix p q A).map π = 0 := Matrix.map_zero _ (map_zero π)
  have m1 : ∀ {p : Type} [DecidableEq p], (1 : Matrix p p A).map π = 1 := Matrix.map_one _ (map_zero π) (map_one π)
  have hc : ∀ {p q : Type} (Z : Matrix p q A), (cT σ Z).map π = cT σ' (Z.map π) := fun Z => by
    ext i j
    exact hπ (Z j i)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hJ.map π.mapMatrix⟩
  · rw [← Matrix.map_mul, h1, m1]
  · rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add π), h2, m1]
  · rw [← Matrix.map_mul, h3, m0]
  · rw [← Matrix.map_mul, h4, m0]
  · rw [← Matrix.map_mul, h5, m1]
  · rw [← hc, ← Matrix.map_mul, ← Matrix.map_mul, h6, m0]
  · rw [← hc, ← Matrix.map_mul, ← Matrix.map_mul, h7, m0]
private theorem cT_mul_mul_apply_eq_hform {A : Type} [CommRing A] {n : Type} [Fintype n] (s : A →+* A) (J P : Matrix n n A)
    (a c : n) : (cT s P * J * P) a c = Formalism.UG.hform s J (fun i => P i a) (fun j => P j c) := by
  simp only [Matrix.mul_apply, Formalism.UG.hform, Formalism.UG.cT, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
  exact Finset.sum_comm
section Points
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
end Points
end GlobalTheory.ArchUnitaryUnimod
end
end

set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicUnimod
  GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure
open Formalism.UG (UJ cT cT_mul)
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.ArchUnitaryUnimod
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
namespace GlobalTheory.ArchUnitaryUnimod
theorem _root_.solution (hss : ∀ x, σ (σ x) = x) {M : ℕ} {J : Matrix (Fin M) (Fin M) E} (hJ : IsHermND σ J)
    (x : Fin 1 → Fin M → E) (hx : hE σ J (x 0) (x 0) ≠ 0) :
    ∃ (M' : ℕ) (J' : Matrix (Fin M') (Fin M') E), IsHermND σ J' ∧ Nonempty (HA R σ J' ≃ₜ* Hstab R σ J x) := by
  classical
  have := isTopologicalRing_tensorProduct (F := F) (E := E) R
  have hss' : ∀ e, (σ : E →+* E) ((σ : E →+* E) e) = e := hss
  have hJJ : cT (σ : E →+* E) J = J := by
    ext i j
    exact hJ.1 i j
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := by
    rcases M with _ | M'
    · exfalso
      apply hx
      simp [hE, Formalism.UG.hform]
    · exact ⟨M', rfl⟩
  let φ : (Fin (M' + 1) → E) →ₗ[E] E :=
    { toFun := fun v => hE σ J (x 0) v
      map_add' := fun v w => by simp only [hE, Formalism.UG.hform, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [hE, Formalism.UG.hform, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring }
  have hφ : ∀ v, φ v = hE σ J (x 0) v := fun v => rfl
  have hsurj : LinearMap.range φ = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun c => ⟨(c / hE σ J (x 0) (x 0)) • x 0, ?_⟩
    rw [LinearMap.map_smul, hφ, smul_eq_mul, div_mul_cancel₀ _ hx]
  have hK : Module.finrank E (LinearMap.ker φ) = M' := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
    omega
  let b := Module.finBasisOfFinrankEq E (LinearMap.ker φ) hK
  let v : Fin (M' + 1) → (Fin (M' + 1) → E) := Fin.cons (x 0) fun j => (b j : Fin (M' + 1) → E)
  have hli : LinearIndependent E v := by
    refine linearIndependent_finCons.mpr ⟨?_, ?_⟩
    · exact b.linearIndependent.map' (LinearMap.ker φ).subtype (Submodule.ker_subtype _)
    · intro hmem
      have hle : Submodule.span E (Set.range fun j => (b j : Fin (M' + 1) → E)) ≤ LinearMap.ker φ :=
        Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (b j).2)
      exact hx (LinearMap.mem_ker.mp (hle hmem))
  let P : Matrix (Fin (M' + 1)) (Fin (M' + 1)) E := (Matrix.of v)ᵀ
  have hPu : IsUnit P := Matrix.linearIndependent_cols_iff_isUnit.mp (by simpa [P] using hli)
  have hQ : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hPu)
  have hP0 : (fun i => P i 0) = x 0 := by
    funext i
    simp [P, v]
  have hPs : ∀ j : Fin M', (fun i => P i j.succ) = (b j : Fin (M' + 1) → E) := fun j => by
    funext i
    simp [P, v]
  have h01 : ∀ j : Fin M', (cT (σ : E →+* E) P * J * P) 0 j.succ = 0 := fun j => by
    rw [cT_mul_mul_apply_eq_hform, hP0, hPs]
    exact LinearMap.mem_ker.mp (b j).2
  have h10 : ∀ j : Fin M', (cT (σ : E →+* E) P * J * P) j.succ 0 = 0 := fun j => by
    rw [cT_mul_mul_apply_eq_hform, ← GlobalTheory.AdelicUnimod.hform_symm (σ := (σ : E →+* E)) hss' hJJ, ← cT_mul_mul_apply_eq_hform, h01, map_zero]
  have hJu : IsUnit J := (Matrix.isUnit_iff_isUnit_det J).mpr (isUnit_iff_ne_zero.mpr hJ.2)
  have hπ : ∀ e : E, inclR (F := F) R ((σ : E →+* E) e) = sigR R σ (inclR (F := F) R e) := fun e => by
    simp [inclR, sigR]
  have hOSR := orthSplit_map hπ (orthSplit_submatrix_succ_of_zero_entries hQ h01 h10 hJu)
  have hP0' : ∀ k, P k 0 = x 0 k := fun k => congrFun hP0 k
  have hS : ∀ g : ↥(Formalism.UG.UJ (sigR R σ) (JR (F := F) R J)), (show HA R σ J from g) ∈ Hstab R σ J x ↔
      mat g * (P.submatrix id fun _ : Fin 1 => 0).map (inclR (F := F) R) =
        (P.submatrix id fun _ : Fin 1 => 0).map (inclR (F := F) R) := by
    intro g
    have e1 : ∀ a i, ((show HA R σ J from g) • ratTup (F := F) R x) a i =
        (mat g * (P.submatrix id fun _ : Fin 1 => 0).map (inclR (F := F) R)) i a := by
      intro a i
      rw [Fin.fin_one_eq_zero a]
      show ∑ k, (mat g) i k * inclR (F := F) R (x 0 k) = ∑ k, (mat g) i k * inclR (F := F) R (P k 0)
      simp only [hP0']
    have e2 : ∀ a i, ratTup (F := F) R x a i = (P.submatrix id fun _ : Fin 1 => 0).map (inclR (F := F) R) i a := by
      intro a i
      rw [Fin.fin_one_eq_zero a]
      show inclR (F := F) R (x 0 i) = inclR (F := F) R (P i 0)
      rw [hP0']
    rw [Hstab, MulAction.mem_stabilizer_iff]
    constructor
    · intro hg
      ext i a
      rw [← e1, ← e2, hg]
    · intro hg
      funext a i
      rw [e1, e2, hg]
  obtain ⟨φe⟩ := hOSR.exists_equiv (Hstab R σ J x) hS
  have hsub : cT (σ : E →+* E) (P.submatrix id Fin.succ) * J * P.submatrix id Fin.succ
      = (cT (σ : E →+* E) P * J * P).submatrix Fin.succ Fin.succ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Formalism.UG.cT, Matrix.transpose_apply, Matrix.map_apply, id]
  have hdetN : (cT (σ : E →+* E) P * J * P).det =
      (cT (σ : E →+* E) P * J * P) 0 0 * (cT (σ : E →+* E) (P.submatrix id Fin.succ) * J * P.submatrix id Fin.succ).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, hsub]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, h01, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
  have hdetP : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det P).mp hPu).ne_zero
  have hmd : (P.map (σ : E →+* E)).det = (σ : E →+* E) P.det := ((σ : E →+* E).map_det P).symm
  have hdetNne : (cT (σ : E →+* E) P * J * P).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, Formalism.UG.cT, Matrix.det_transpose, hmd]
    exact mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr hdetP) hJ.2) hdetP
  have hherm : ∀ i j, σ ((cT (σ : E →+* E) (P.submatrix id Fin.succ) * J * P.submatrix id Fin.succ) j i) =
      (cT (σ : E →+* E) (P.submatrix id Fin.succ) * J * P.submatrix id Fin.succ) i j := by
    intro i j
    show (σ : E →+* E) _ = _
    rw [hsub, Matrix.submatrix_apply, Matrix.submatrix_apply, cT_mul_mul_apply_eq_hform, cT_mul_mul_apply_eq_hform,
      GlobalTheory.AdelicUnimod.hform_symm (σ := (σ : E →+* E)) hss' hJJ]
  refine ⟨M', cT (σ : E →+* E) (P.submatrix id Fin.succ) * J * P.submatrix id Fin.succ,
    ⟨hherm, fun h0 => hdetNne (by rw [hdetN, h0, mul_zero])⟩, ?_⟩
  have hcm : ∀ {p q : Type} (Z : Matrix p q E), (cT (σ : E →+* E) Z).map (inclR (F := F) R) = cT (sigR R σ) (Z.map (inclR (F := F) R)) :=
    fun Z => by
      ext i j
      exact hπ (Z j i)
  have hJ'R : JR R (cT (σ : E →+* E) (P.submatrix id Fin.succ) * J * P.submatrix id Fin.succ) =
      cT (sigR R σ) ((P.submatrix id Fin.succ).map (inclR (F := F) R)) * J.map (inclR (F := F) R) *
        (P.submatrix id Fin.succ).map (inclR (F := F) R) := by
    rw [JR, Matrix.map_mul, Matrix.map_mul, hcm]
  change Nonempty (↥(Formalism.UG.UJ (sigR R σ) (JR R _)) ≃ₜ* _)
  rw [hJ'R]
  exact ⟨φe⟩
end GlobalTheory.ArchUnitaryUnimod
