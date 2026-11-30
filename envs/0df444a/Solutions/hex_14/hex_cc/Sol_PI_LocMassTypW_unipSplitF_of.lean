-- Prove2me | solution 1 for PI.LocMassTypW.unipSplitF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:31:48.951159+00:00
-- url     : https://prove2.me/submissions/4478f662-c65c-4c16-b92b-a3b9265f598b

import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
import Definitions.hex_04.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_TransitiveOverLocalRings
import Definitions.hex_5f.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SaturatedSplitLattice
import Definitions.hex_57.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WField
import Theorems.hex_fb.hex_d5.Thm_PI_LocMassTypW_witt_genF
import Theorems.hex_4f.hex_88.Thm_PI_LocMassTypW_leftInv_mul_uMat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_53.hex_ca.Thm_P2M_PI_LocMassTypW_SD_sat__ae3df7863da9
import Theorems.hex_6f.hex_a2.Thm_P2M_PI_LocMassTypW_SD_sat__ba17da1f202c
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_a5.hex_93.Thm_PI_LocMassTypW_saturated_split_lattice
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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



set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
open scoped TensorProduct
namespace PI.LocMassTypW
theorem _root_.solution (hG : GramU) (hS : SplitR) (hLs : LatStd) : UnipSplitF := by
  classical
  intro F E _ _ _ _ _ σ n J ψ v r P Λ T hStd hP hSD hUn hEta hL hPr x
  obtain ⟨e, π₁, π₂, _he, _hσe, h1, h2, hπe1, hπe2, hπsc, hσ2, hσ1, hO⟩ := hS σ J ψ v hStd hUn hEta
  let D : SD σ v := ⟨e, π₁, π₂, h1, h2, hπe1, hπe2, hπsc, hσ1, hσ2, hO⟩
  obtain ⟨Q, hQΛ, hQh⟩ := hLs σ J ψ v Λ hStd hSD hUn hEta hL
  set Qm : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) := (Q : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) with hQm
  set Qi : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) :=
    ((Q⁻¹ : GL (Fin n) (Fv F v ⊗[F] E)) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) with hQi
  have hQQi : Qm * Qi = 1 := Q.mul_inv
  have hQiQ : Qi * Qm = 1 := Q.inv_mul
  have memΛ : ∀ y, y ∈ latLoc (E := E) v Λ ↔ IntV v (Qi *ᵥ y) := by
    intro y
    rw [hQΛ]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [mulVec_mulVec, hQiQ, one_mulVec]
    · intro hy
      exact ⟨Qi *ᵥ y, hy, by rw [mulVec_mulVec, hQQi, one_mulVec]⟩
  have linQ : ∀ {m : ℕ} (c : Fin m → Fv F v ⊗[F] E) (W : Fin m → Fin n → Fv F v ⊗[F] E),
      Qi *ᵥ (∑ a, c a • W a) = ∑ a, c a • (Qi *ᵥ W a) := by
    intro m c W
    show Matrix.mulVecLin Qi (∑ a, c a • W a) = _
    rw [map_sum]
    simp only [map_smul, Matrix.mulVecLin_apply]
  have primT : ∀ W : Fin (r + 1) → Fin n → Fv F v ⊗[F] E, IsPrim v Λ W →
      ∀ c : Fin (r + 1) → Fv F v ⊗[F] E, IntV v (∑ a, c a • (Qi *ᵥ W a)) →
        ∀ a, c a ∈ OEv (E := E) v := by
    intro W hW c hc
    apply hW.2 c
    rw [memΛ, linQ]
    exact hc
  set U := uMat v x with hU
  set Y0 : Fin (r + 1) → Fin n → Fv F v ⊗[F] E := fun a => ratV (F := F) (Fv F v) (F0 P a) with hY0
  set Yu : Fin (r + 1) → Fin n → Fv F v ⊗[F] E := fun b => ∑ a, U a b • Y0 a with hYu
  set Z0 : Fin (r + 1) → Fin n → Fv F v ⊗[F] E := fun a => Qi *ᵥ Y0 a with hZ0
  set Z : Fin (r + 1) → Fin n → Fv F v ⊗[F] E := fun b => Qi *ᵥ Yu b with hZ
  have hZe : ∀ b i, Z b i = ∑ a, U a b * Z0 a i := by
    intro b i
    simp only [hZ, hYu, linQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hZ0]

  set Wl := locF v (ratTup (F := F) (Fv F v) (F0 P)) with hWl
  set Zl : Fin (r + 1) → Fin n → Fv F v ⊗[F] E := fun a => Qi *ᵥ Wl a with hZl
  have hZlZ0 : ∀ a i, Zl a i = sc (E := E) v (alp v r a) * Z0 a i := by
    intro a i
    simp only [hZl, hWl, locF, hZ0, hY0, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  have hZlI : ∀ a, IntV v (Zl a) := fun a => (memΛ _).1 (hPr.1 a)
  have pZl := primT Wl hPr
  let Ao : Matrix (Fin n) (Fin (r + 1)) (v.adicCompletionIntegers F) :=
    Matrix.of fun i a => ⟨D.π₁ (Zl a i), ((D.hO _).1 (hZlI a i)).1⟩
  let Bo : Matrix (Fin n) (Fin (r + 1)) (v.adicCompletionIntegers F) :=
    Matrix.of fun i a => ⟨D.π₂ (Zl a i), ((D.hO _).1 (hZlI a i)).2⟩
  obtain ⟨LA, hLA⟩ := saturated_split_lattice v n (r + 1) Ao (fun t ht => D.sat₁ Zl pZl t ht)
  obtain ⟨LB, hLB⟩ := saturated_split_lattice v n (r + 1) Bo (fun t ht => D.sat₂ Zl pZl t ht)
  set f := (v.adicCompletionIntegers F).subtype with hf
  have hAo : Ao.map f = fA D Z0 * Matrix.diagonal (alp v r) := by
    refine Matrix.ext fun i a => ?_
    rw [Matrix.mul_diagonal]
    show D.π₁ (Zl a i) = D.π₁ (Z0 a i) * alp v r a
    rw [hZlZ0, map_mul, (D.hsc _).1, mul_comm]
  have hBo : Bo.map f = fB D Z0 * Matrix.diagonal (alp v r) := by
    refine Matrix.ext fun i a => ?_
    rw [Matrix.mul_diagonal]
    show D.π₂ (Zl a i) = D.π₂ (Z0 a i) * alp v r a
    rw [hZlZ0, map_mul, (D.hsc _).2, mul_comm]
  have lift : ∀ (M0 : Matrix (Fin n) (Fin (r + 1)) (Fv F v))
      (Mo : Matrix (Fin n) (Fin (r + 1)) (v.adicCompletionIntegers F))
      (Lo : Matrix (Fin (r + 1)) (Fin n) (v.adicCompletionIntegers F)),
      Lo * Mo = 1 → Mo.map f = M0 * Matrix.diagonal (alp v r) →
      ∃ L : Matrix (Fin (r + 1)) (Fin n) (Fv F v), L * M0 = 1 := by
    intro M0 Mo Lo hLo hMo
    have h0 : (Lo.map f * M0) * Matrix.diagonal (alp v r) = 1 := by
      rw [Matrix.mul_assoc, ← hMo, ← Matrix.map_mul, hLo, Matrix.map_one f (map_zero f) (map_one f)]
    refine ⟨Matrix.diagonal (alp v r) * Lo.map f, ?_⟩
    rw [Matrix.mul_assoc]
    exact mul_eq_one_comm.mp h0
  have hA0 := lift _ _ _ hLA hAo
  have hB0 := lift _ _ _ hLB hBo
  have hAZ : fA D Z = fA D Z0 * U.map D.π₁ := by
    refine Matrix.ext fun i b => ?_
    simp only [fA, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, hZe, map_sum, map_mul]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hBZ : fB D Z = fB D Z0 * U.map D.π₂ := by
    refine Matrix.ext fun i b => ?_
    simp only [fB, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, hZe, map_sum, map_mul]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hA1 : ∃ L : Matrix (Fin (r + 1)) (Fin n) (Fv F v), L * fA D Z = 1 := by
    rw [hAZ]; exact leftInv_mul_uMat D.π₁ x _ hA0
  have hB1 : ∃ L : Matrix (Fin (r + 1)) (Fin n) (Fv F v), L * fB D Z = 1 := by
    rw [hBZ]; exact leftInv_mul_uMat D.π₂ x _ hB0
  have hstdR : ∀ y y' : Fin n → Fv F v ⊗[F] E, stdH σ (Qi *ᵥ y) (Qi *ᵥ y') = hR (Fv F v) σ J y y' := by
    intro y y'
    rw [stdH, ← hQh, mulVec_mulVec, mulVec_mulVec, hQQi, one_mulVec, one_mulVec]
  have hstd : ∀ a b, stdH σ (Z a) (Z b) = stdH σ (Z0 a) (Z0 b) := by
    intro a b
    rw [hZ, hZ0]
    simp only
    rw [hstdR, hstdR]
    exact hG σ J ψ v P T hStd hP x a b
  obtain ⟨k, hk⟩ := witt_genF (J := J) D Q hQh Z0 Z hA0 hB0 hA1 hB1 hstd
  refine ⟨k, fun b => ?_⟩
  have := hk b
  change (HA.mat (Fv F v) σ J k : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) *ᵥ (Qm *ᵥ (Qi *ᵥ Y0 b)) =
    Qm *ᵥ (Qi *ᵥ Yu b) at this
  rw [mulVec_mulVec (Y0 b) Qm Qi, mulVec_mulVec (Yu b) Qm Qi, hQQi, one_mulVec, one_mulVec] at this
  show (HA.mat (Fv F v) σ J k : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) *ᵥ Y0 b = Yu b
  exact this
end PI.LocMassTypW
