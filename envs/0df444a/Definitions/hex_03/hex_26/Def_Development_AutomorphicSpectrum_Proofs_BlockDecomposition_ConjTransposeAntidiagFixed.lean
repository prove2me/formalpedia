-- Prove2me | Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:08:25.62678+00:00
-- url     : https://prove2.me/theorems/0326607c-0074-5ce6-86c0-1a2a8590f48f
-- title:
--   Conj Transpose Antidiag Fixed
-- statement:
--   Definitions and structural lemmas for Conj Transpose Antidiag Fixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeAntidiagFixed.lean

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct Matrix
namespace GlobalTheory.CompanionTheory.SwapRoot
variable {L : Type} [Field L] {n : ℕ}
def cI (n a : ℕ) (h : 2 * (a + 2) ≤ n) (p : Fin 2) : Fin n := ⟨a + p, by omega⟩
def cJ (n a : ℕ) (h : 2 * (a + 2) ≤ n) (p : Fin 2) : Fin n := ⟨n - 2 - a + p, by omega⟩
def cM (L : Type) [Field L] (c : Fin 2 → Fin n) : Matrix (Fin n) (Fin 2) L := fun b p => if b = c p then 1 else 0
theorem cM_tr_mul (c c' : Fin 2 → Fin n) :
    (cM L c)ᵀ * cM L c' = fun p r => if c p = c' r then 1 else 0 := by
  ext p r
  simp [Matrix.mul_apply, cM, Matrix.transpose_apply, eq_comm]
def w2 (L : Type) [Field L] : Matrix (Fin 2) (Fin 2) L := !![0, 1; 1, 0]
theorem weyl_mul_weyl : w2 L * w2 L = 1 := by
  ext p r; fin_cases p <;> fin_cases r <;> simp [w2, Matrix.mul_apply, Fin.sum_univ_two]
theorem antiJ_mul_cI (a : ℕ) (h : 2 * (a + 2) ≤ n) :
    antiJ L n * cM L (cI n a h) = cM L (cJ n a h) * w2 L := by
  ext b p
  have hL : (antiJ L n * cM L (cI n a h)) b p = if (b : ℕ) + (cI n a h p : ℕ) + 1 = n then 1 else 0 := by
    simp [Matrix.mul_apply, cM, antiJ]
  rw [hL]
  fin_cases p <;> simp [Matrix.mul_apply, cM, w2, Fin.sum_univ_two, cI, cJ, Fin.ext_iff] <;>
    exact if_congr (by omega) rfl rfl
theorem antiJ_mul_cJ (a : ℕ) (h : 2 * (a + 2) ≤ n) :
    antiJ L n * cM L (cJ n a h) = cM L (cI n a h) * w2 L := by
  ext b p
  have hL : (antiJ L n * cM L (cJ n a h)) b p = if (b : ℕ) + (cJ n a h p : ℕ) + 1 = n then 1 else 0 := by
    simp [Matrix.mul_apply, cM, antiJ]
  rw [hL]
  fin_cases p <;> simp [Matrix.mul_apply, cM, w2, Fin.sum_univ_two, cI, cJ, Fin.ext_iff] <;>
    exact if_congr (by omega) rfl rfl
theorem cI_tr_cI (a : ℕ) (h : 2 * (a + 2) ≤ n) : (cM L (cI n a h))ᵀ * cM L (cI n a h) = 1 := by
  rw [cM_tr_mul]
  ext p r
  simp only [cI, Fin.ext_iff, Matrix.one_apply]
  fin_cases p <;> fin_cases r <;> simp
theorem cJ_tr_cJ (a : ℕ) (h : 2 * (a + 2) ≤ n) : (cM L (cJ n a h))ᵀ * cM L (cJ n a h) = 1 := by
  rw [cM_tr_mul]
  ext p r
  simp only [cJ, Fin.ext_iff, Matrix.one_apply]
  fin_cases p <;> fin_cases r <;> simp
theorem cI_tr_cJ (a : ℕ) (h : 2 * (a + 2) ≤ n) : (cM L (cI n a h))ᵀ * cM L (cJ n a h) = 0 := by
  rw [cM_tr_mul]
  ext p r
  have := p.2
  have := r.2
  simp only [cI, cJ, Fin.ext_iff, Matrix.zero_apply]
  rw [if_neg (by omega)]
theorem cJ_tr_cI (a : ℕ) (h : 2 * (a + 2) ≤ n) : (cM L (cJ n a h))ᵀ * cM L (cI n a h) = 0 := by
  rw [cM_tr_mul]
  ext p r
  have := p.2
  have := r.2
  simp only [cI, cJ, Fin.ext_iff, Matrix.zero_apply]
  rw [if_neg (by omega)]
def blockM (a : ℕ) (h : 2 * (a + 2) ≤ n) (X Y : Matrix (Fin 2) (Fin 2) L) : Matrix (Fin n) (Fin n) L :=
  1 + cM L (cI n a h) * (X - 1) * (cM L (cI n a h))ᵀ + cM L (cJ n a h) * (Y - 1) * (cM L (cJ n a h))ᵀ
theorem blockM_one (a : ℕ) (h : 2 * (a + 2) ≤ n) : blockM (L := L) a h 1 1 = 1 := by
  simp [blockM]
theorem units_mul_relation_rearrange_commRing {R : Type} [Ring R] (A B A' B' : R) (h1 : A * B' = 0) (h2 : B * A' = 0) :
    (1 + A + B) * (1 + A' + B') = 1 + (A + A' + A * A') + (B + B' + B * B') := by
  simp only [add_mul, mul_add, one_mul, mul_one, h1, h2]
  abel
theorem blockM_mul (a : ℕ) (h : 2 * (a + 2) ≤ n) (X Y X' Y' : Matrix (Fin 2) (Fin 2) L) :
    blockM a h X Y * blockM a h X' Y' = blockM a h (X * X') (Y * Y') := by
  have h1 : (cM L (cI n a h))ᵀ * cM L (cI n a h) = 1 := cI_tr_cI a h
  have h2 : (cM L (cJ n a h))ᵀ * cM L (cJ n a h) = 1 := cJ_tr_cJ a h
  have h3 : (cM L (cI n a h))ᵀ * cM L (cJ n a h) = 0 := cI_tr_cJ a h
  have h4 : (cM L (cJ n a h))ᵀ * cM L (cI n a h) = 0 := cJ_tr_cI a h
  simp only [blockM]
  generalize cM L (cI n a h) = C at *
  generalize cM L (cJ n a h) = D at *
  have e1 : ∀ P Q : Matrix (Fin 2) (Fin 2) L, (C * P * Cᵀ) * (C * Q * Cᵀ) = C * (P * Q) * Cᵀ := fun P Q => by
    calc _ = C * P * (Cᵀ * C) * Q * Cᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp only [Matrix.mul_assoc, Matrix.mul_one]
  have e2 : ∀ P Q : Matrix (Fin 2) (Fin 2) L, (D * P * Dᵀ) * (D * Q * Dᵀ) = D * (P * Q) * Dᵀ := fun P Q => by
    calc _ = D * P * (Dᵀ * D) * Q * Dᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2]; simp only [Matrix.mul_assoc, Matrix.mul_one]
  have e3 : ∀ P Q : Matrix (Fin 2) (Fin 2) L, (C * P * Cᵀ) * (D * Q * Dᵀ) = 0 := fun P Q => by
    calc _ = C * P * (Cᵀ * D) * Q * Dᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h3]; simp
  have e4 : ∀ P Q : Matrix (Fin 2) (Fin 2) L, (D * P * Dᵀ) * (C * Q * Cᵀ) = 0 := fun P Q => by
    calc _ = D * P * (Dᵀ * C) * Q * Cᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h4]; simp
  have f : ∀ (E : Matrix (Fin n) (Fin 2) L) (P Q : Matrix (Fin 2) (Fin 2) L), E * (P * Q - 1) * Eᵀ =
      E * (P - 1) * Eᵀ + E * (Q - 1) * Eᵀ + E * ((P - 1) * (Q - 1)) * Eᵀ := fun E P Q => by
    rw [← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.mul_add]
    congr 2
    noncomm_ring
  rw [units_mul_relation_rearrange_commRing _ _ _ _ (e3 _ _) (e4 _ _), e1, e2, f C X X', f D Y Y']
def partner (σ : L →+* L) (h : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L :=
  w2 L * cT σ ((h⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) * w2 L
theorem partner_one (σ : L →+* L) : partner σ 1 = 1 := by
  simp [partner, cT_one, weyl_mul_weyl]
theorem partner_mul (σ : L →+* L) (g h : GL (Fin 2) L) : partner σ (g * h) = partner σ g * partner σ h := by
  simp only [partner]
  rw [_root_.mul_inv_rev, Units.val_mul, cT_mul]
  generalize cT σ ((g⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) = P
  generalize cT σ ((h⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) = Q
  calc w2 L * (P * Q) * w2 L = w2 L * P * 1 * Q * w2 L := by simp [Matrix.mul_assoc]
    _ = _ := by rw [← weyl_mul_weyl (L := L)]; simp only [Matrix.mul_assoc]
def rootGL (σ : L →+* L) (a : ℕ) (h : 2 * (a + 2) ≤ n) : GL (Fin 2) L →* GL (Fin n) L :=
  MonoidHom.toHomUnits
    { toFun := fun g => blockM a h (g : Matrix (Fin 2) (Fin 2) L) (partner σ g)
      map_one' := by simp [partner_one, blockM_one]
      map_mul' := fun g g' => by simp [partner_mul, blockM_mul] }
theorem rootGL_val (σ : L →+* L) (a : ℕ) (h : 2 * (a + 2) ≤ n) (g : GL (Fin 2) L) :
    ((rootGL σ a h g : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) =
      blockM a h (g : Matrix (Fin 2) (Fin 2) L) (partner σ g) := rfl
theorem cT_blockM (σ : L →+* L) (a : ℕ) (h : 2 * (a + 2) ≤ n) (X Y : Matrix (Fin 2) (Fin 2) L) :
    cT σ (blockM a h X Y) = blockM a h (cT σ X) (cT σ Y) := by
  have hc : ∀ c : Fin 2 → Fin n, (cM L c).map σ = cM L c := fun c => by
    ext b p; simp only [cM, Matrix.map_apply]; split_ifs <;> simp
  have e : ∀ (c : Fin 2 → Fin n) (P : Matrix (Fin 2) (Fin 2) L),
      cT σ (cM L c * P * (cM L c)ᵀ) = cM L c * cT σ P * (cM L c)ᵀ := fun c P => by
    simp only [cT_mul]
    have h1 : cT σ (cM L c) = (cM L c)ᵀ := by simp [cT, hc]
    have h2 : cT σ (cM L c)ᵀ = cM L c := by
      simp only [cT, ← Matrix.transpose_map, hc, Matrix.transpose_transpose]
    rw [h1, h2, Matrix.mul_assoc]
  have hadd : ∀ P Q : Matrix (Fin n) (Fin n) L, cT σ (P + Q) = cT σ P + cT σ Q := fun P Q => by
    ext b p; simp [cT]
  have hsub : ∀ P Q : Matrix (Fin 2) (Fin 2) L, cT σ (P - Q) = cT σ P - cT σ Q := fun P Q => by
    ext b p; simp [cT]
  simp only [blockM, hadd, e, cT_one, hsub]
theorem blockM_unitary (σ : L →+* L) (a : ℕ) (h : 2 * (a + 2) ≤ n) (X Y : Matrix (Fin 2) (Fin 2) L)
    (h1 : cT σ X * w2 L * Y = w2 L) (h2 : cT σ Y * w2 L * X = w2 L) :
    cT σ (blockM a h X Y) * antiJ L n * blockM a h X Y = antiJ L n := by
  have hJC := antiJ_mul_cI (L := L) a h
  have hJD := antiJ_mul_cJ (L := L) a h
  have hCC := cI_tr_cI (L := L) a h
  have hDD := cJ_tr_cJ (L := L) a h
  have hCD := cI_tr_cJ (L := L) a h
  have hDC := cJ_tr_cI (L := L) a h
  have hJt : (antiJ L n)ᵀ = antiJ L n := by
    ext b d; simp only [antiJ, Matrix.transpose_apply]; exact if_congr (by omega) rfl rfl
  have hwt : (w2 L)ᵀ = w2 L := by
    ext p r; fin_cases p <;> fin_cases r <;> simp [w2]
  have hCJ : (cM L (cI n a h))ᵀ * antiJ L n = w2 L * (cM L (cJ n a h))ᵀ := by
    have := congrArg Matrix.transpose hJC
    simpa only [Matrix.transpose_mul, hJt, hwt] using this
  have hDJ : (cM L (cJ n a h))ᵀ * antiJ L n = w2 L * (cM L (cI n a h))ᵀ := by
    have := congrArg Matrix.transpose hJD
    simpa only [Matrix.transpose_mul, hJt, hwt] using this
  have hsub : ∀ P Q : Matrix (Fin 2) (Fin 2) L, cT σ (P - Q) = cT σ P - cT σ Q := fun P Q => by
    ext b p; simp [cT]
  rw [cT_blockM]
  simp only [blockM]
  generalize cM L (cI n a h) = C at *
  generalize cM L (cJ n a h) = D at *
  generalize antiJ L n = J at *
  generalize hA : cT σ X = A at *
  generalize hB : cT σ Y = B at *
  have s1 : (1 + C * (A - 1) * Cᵀ + D * (B - 1) * Dᵀ) * J =
      J + C * ((A - 1) * w2 L) * Dᵀ + D * ((B - 1) * w2 L) * Cᵀ := by
    simp only [Matrix.add_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc (C * (A - 1)), hCJ, Matrix.mul_assoc (D * (B - 1)), hDJ]
    simp only [Matrix.mul_assoc]
  have s2 : ∀ P Q U W : Matrix (Fin 2) (Fin 2) L, (J + C * P * Dᵀ + D * Q * Cᵀ) * (1 + C * U * Cᵀ + D * W * Dᵀ) =
      J + D * (w2 L * U + Q + Q * U) * Cᵀ + C * (w2 L * W + P + P * W) * Dᵀ := fun P Q U W => by
    have t1 : J * (C * U * Cᵀ) = D * (w2 L * U) * Cᵀ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJC, Matrix.mul_assoc D]
    have t2 : J * (D * W * Dᵀ) = C * (w2 L * W) * Dᵀ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJD, Matrix.mul_assoc C]
    have t3 : (C * P * Dᵀ) * (C * U * Cᵀ) = 0 := by
      calc _ = C * P * (Dᵀ * C) * U * Cᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hDC]; simp
    have t4 : (C * P * Dᵀ) * (D * W * Dᵀ) = C * (P * W) * Dᵀ := by
      calc _ = C * P * (Dᵀ * D) * W * Dᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hDD]; simp only [Matrix.mul_assoc, Matrix.mul_one]
    have t5 : (D * Q * Cᵀ) * (C * U * Cᵀ) = D * (Q * U) * Cᵀ := by
      calc _ = D * Q * (Cᵀ * C) * U * Cᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hCC]; simp only [Matrix.mul_assoc, Matrix.mul_one]
    have t6 : (D * Q * Cᵀ) * (D * W * Dᵀ) = 0 := by
      calc _ = D * Q * (Cᵀ * D) * W * Dᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hCD]; simp
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, t1, t2, t3, t4, t5, t6]
    abel
  rw [s1, s2]
  have z1 : w2 L * (Y - 1) + (A - 1) * w2 L + (A - 1) * w2 L * (Y - 1) = 0 := by
    have : w2 L * (Y - 1) + (A - 1) * w2 L + (A - 1) * w2 L * (Y - 1) = A * w2 L * Y - w2 L := by noncomm_ring
    rw [this, h1, sub_self]
  have z2 : w2 L * (X - 1) + (B - 1) * w2 L + (B - 1) * w2 L * (X - 1) = 0 := by
    have : w2 L * (X - 1) + (B - 1) * w2 L + (B - 1) * w2 L * (X - 1) = B * w2 L * X - w2 L := by noncomm_ring
    rw [this, h2, sub_self]
  rw [z1, z2]
  simp
theorem conj_transpose_antidiag_fixed (σ : L →+* L) : cT σ (w2 L) = w2 L := by
  ext p r; fin_cases p <;> fin_cases r <;> simp [w2, cT]
theorem cT_cT (σ : L →+* L) (hσ : ∀ x, σ (σ x) = x) (X : Matrix (Fin 2) (Fin 2) L) : cT σ (cT σ X) = X := by
  ext p r; simp [cT, hσ]
theorem rootGL_mem (σ : L →+* L) (hσ : ∀ x, σ (σ x) = x) (a : ℕ) (h : 2 * (a + 2) ≤ n) (g : GL (Fin 2) L) :
    rootGL σ a h g ∈ GU σ n := by
  show cT σ ((rootGL σ a h g : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) * antiJ L n * _ = antiJ L n
  rw [rootGL_val]
  have hw := weyl_mul_weyl (L := L)
  have hg1 : ((g⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) * (g : Matrix (Fin 2) (Fin 2) L) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hg2 : (g : Matrix (Fin 2) (Fin 2) L) * ((g⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  refine blockM_unitary σ a h _ _ ?_ ?_
  · simp only [partner]
    calc _ = cT σ (g : Matrix (Fin 2) (Fin 2) L) * (w2 L * w2 L) * cT σ ((g⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) * w2 L := by
          simp only [Matrix.mul_assoc]
      _ = cT σ (((g⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) * (g : Matrix (Fin 2) (Fin 2) L)) * w2 L := by
          rw [hw, cT_mul]; simp
      _ = _ := by rw [hg1, cT_one, Matrix.one_mul]
  · simp only [partner, cT_mul, conj_transpose_antidiag_fixed, cT_cT σ hσ]
    calc _ = w2 L * ((g⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) * (w2 L * w2 L) * (g : Matrix (Fin 2) (Fin 2) L) := by
          simp only [Matrix.mul_assoc]
      _ = w2 L * (((g⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) * (g : Matrix (Fin 2) (Fin 2) L)) := by
          rw [hw]; simp [Matrix.mul_assoc]
      _ = _ := by rw [hg1, Matrix.mul_one]
def rootHom (σ : L →+* L) (hσ : ∀ x, σ (σ x) = x) (a : ℕ) (h : 2 * (a + 2) ≤ n) : GL (Fin 2) L →* GU σ n :=
  (rootGL σ a h).codRestrict (GU σ n) (rootGL_mem σ hσ a h)
def nU (x : L) : GL (Fin 2) L where
  val := !![1, x; 0, 1]
  inv := !![1, -x; 0, 1]
  val_inv := by ext p r; fin_cases p <;> fin_cases r <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext p r; fin_cases p <;> fin_cases r <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
def wU (L : Type) [Field L] : GL (Fin 2) L where
  val := w2 L
  inv := w2 L
  val_inv := weyl_mul_weyl
  inv_val := weyl_mul_weyl
def uR (σ : L →+* L) (hσ : ∀ x, σ (σ x) = x) (a : ℕ) (h : 2 * (a + 2) ≤ n) (x : L) : GU σ n :=
  rootHom σ hσ a h (nU x)
def sR (σ : L →+* L) (hσ : ∀ x, σ (σ x) = x) (a : ℕ) (h : 2 * (a + 2) ≤ n) : GU σ n :=
  rootHom σ hσ a h (wU L)
variable [Valued L (WithZero (Multiplicative ℤ))]
def IsAdm (w : ℂ) (F : L → ℂ) : Prop :=
  IsLocallyConstant F ∧ ∃ (R : ℤ) (C : ℂ), ∀ x : L, x ≠ 0 → ordL x ≤ R → F x = C * w ^ (-ordL x)
def sphFn (w : ℂ) (x : L) : ℂ := if Valued.v x ≤ 1 then 1 else w ^ (-ordL x)
section Main
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ} {ϖ : L} {σ : L →+* L} {q : ℕ}
end Main
end GlobalTheory.CompanionTheory.SwapRoot
end


