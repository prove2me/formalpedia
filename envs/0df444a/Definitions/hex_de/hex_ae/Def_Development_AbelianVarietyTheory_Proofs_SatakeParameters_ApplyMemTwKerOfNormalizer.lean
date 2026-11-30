-- Prove2me | Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:56:18.207758+00:00
-- url     : https://prove2.me/theorems/deae696d-1c61-5b1c-b93a-c9dec90ebed9
-- title:
--   Apply Mem Tw Ker Of Normalizer
-- statement:
--   Definitions and structural lemmas for Apply Mem Tw Ker Of Normalizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ApplyMemTwKerOfNormalizer.lean

import Mathlib
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixRegular
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7e.hex_d3.Thm_GlobalTheory_IwahoriInj_mem_fixed
import Theorems.hex_ea.hex_a7.Thm_GlobalTheory_OppRad_un_val
import Theorems.hex_5a.hex_26.Thm_GlobalTheory_StepData_IntM_mul_maxM
import Theorems.hex_28.hex_75.Thm_GlobalTheory_StepData_MaxM_mul_intM
import Theorems.hex_a9.hex_19.Thm_GlobalTheory_StepData_mem_KO
import Theorems.hex_30.hex_b8.Thm_GlobalTheory_StepData_mem_KOne
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_7a.hex_89.Thm_P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
import Theorems.hex_ee.hex_6b.Thm_P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
import Theorems.hex_21.hex_6f.Thm_P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] GlobalTheory.OppRad.un_val
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
namespace GlobalTheory.DepthZeroJac
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.StepData GlobalTheory.IwahoriInj ValuativeRel Matrix
section Group
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
end Group
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
section Cong
variable {n : Type} [Fintype n] [DecidableEq n]
theorem conj_mem_KOne {w g : GL n k} (hw : w ∈ KO k n) (hg : g ∈ KOne k n) : w * g * w⁻¹ ∈ KOne k n := by
  refine mem_KOne.2 ?_
  have : (w * g * w⁻¹).val - 1 = w.val * (g.val - 1) * (w⁻¹).val := by
    simp [mul_sub, sub_mul]
  rw [this]
  exact ((mem_KO.1 hw).1.mul_maxM (mem_KOne.1 hg)).mul_intM (mem_KO.1 hw).2
end Cong
section Red
variable (k) in

abbrev incl (n : ℕ) : GL (Fin n) 𝒪[k] →* GL (Fin n) k := Matrix.GeneralLinearGroup.map (algebraMap 𝒪[k] k)
variable (k) in

abbrev red (n : ℕ) : GL (Fin n) 𝒪[k] →* GL (Fin n) 𝓀[k] :=
  Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪[k])
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
theorem incl_mem_KO (a : GL (Fin n) 𝒪[k]) : incl k n a ∈ KO k (Fin n) := ⟨a, rfl⟩
theorem incl_mem_KOne {a : GL (Fin n) 𝒪[k]} (h : red k n a = 1) : incl k n a ∈ KOne k (Fin n) := ⟨a, h, rfl⟩
theorem red_surjective (n : ℕ) : Function.Surjective (red k n) := by
  intro B
  choose A hA using fun i j => IsLocalRing.residue_surjective (B.val i j)
  have hm : (IsLocalRing.residue 𝒪[k]).mapMatrix (Matrix.of A) = B.val := Matrix.ext hA
  have hdet : IsUnit (Matrix.of A).det := by
    rw [← isUnit_map_iff (IsLocalRing.residue 𝒪[k]), RingHom.map_det, hm]
    exact (Matrix.isUnit_iff_isUnit_det _).1 B.isUnit
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hdet
  refine ⟨u, Units.ext ?_⟩
  show (IsLocalRing.residue 𝒪[k]).mapMatrix u.val = B.val
  rw [hu, hm]
variable {π : Representation ℂ (GL (Fin n) k) V}
theorem incl_apply_eq {w : V} (hw : w ∈ fixed π (KOne k (Fin n))) {a b : GL (Fin n) 𝒪[k]}
    (h : red k n a = red k n b) : π (incl k n a) w = π (incl k n b) w := by
  have h1 : incl k n (b⁻¹ * a) ∈ KOne k (Fin n) := incl_mem_KOne (by rw [map_mul, h, map_inv, inv_mul_cancel])
  have : incl k n a = incl k n b * incl k n (b⁻¹ * a) := by rw [← map_mul, mul_inv_cancel_left]
  rw [this, map_mul, Module.End.mul_apply, mem_fixed.1 hw _ h1]
theorem apply_mem_fixed {w : V} (hw : w ∈ fixed π (KOne k (Fin n))) {g : GL (Fin n) k} (hg : g ∈ KO k (Fin n)) :
    π g w ∈ fixed π (KOne k (Fin n)) := by
  refine mem_fixed.2 fun h hh => ?_
  have := mem_fixed.1 hw _ (conj_mem_KOne (inv_mem hg) hh)
  rw [← Module.End.mul_apply, ← map_mul]
  conv_rhs => rw [← this]
  rw [← Module.End.mul_apply, ← map_mul]
  congr 2
  group
def repF (π : Representation ℂ (GL (Fin n) k) V) :
    Representation ℂ (GL (Fin n) 𝓀[k]) (fixed π (KOne k (Fin n))) where
  toFun u := (π (incl k n (Function.surjInv (red_surjective n) u))).restrict
    fun _ hw => apply_mem_fixed hw (incl_mem_KO _)
  map_one' := LinearMap.ext fun w => Subtype.ext (by
    show π (incl k n _) w = w
    rw [incl_apply_eq w.2 (b := 1) (by rw [Function.surjInv_eq (red_surjective (k := k) n), map_one])]
    simp)
  map_mul' u v := LinearMap.ext fun w => Subtype.ext (by
    show π (incl k n _) w = π (incl k n _) (π (incl k n _) w)
    rw [incl_apply_eq w.2 (b := Function.surjInv (red_surjective n) u * Function.surjInv (red_surjective n) v)
      (by rw [map_mul, Function.surjInv_eq (red_surjective (k := k) n), Function.surjInv_eq (red_surjective (k := k) n),
        Function.surjInv_eq (red_surjective (k := k) n)]), map_mul, map_mul]
    rfl)
end Red
section Blocks
variable {n s : ℕ} {d : Fin s → ℕ} (e : (Σ a, Fin (d a)) ≃ Fin n) (T : Finset (Fin s))
def pr (A : Type) [Ring A] : Matrix (Fin n) (Fin n) A := diagonal fun i => if blk e i ∈ T then 1 else 0
def qr (A : Type) [Ring A] : Matrix (Fin n) (Fin n) A := diagonal fun i => if blk e i ∈ T then 0 else 1
variable {A : Type} [Ring A]
end Blocks
section Dia
variable {n s : ℕ} {d : Fin s → ℕ} (e : (Σ a, Fin (d a)) ≃ Fin n) {c : k} (hc : c ≠ 0)
def dia (C : Fin s → ℕ) : GL (Fin n) k :=
  ⟨diagonal fun i => c ^ C (blk e i), diagonal fun i => (c ^ C (blk e i))⁻¹,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; funext i; exact mul_inv_cancel₀ (pow_ne_zero _ hc),
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; funext i; exact inv_mul_cancel₀ (pow_ne_zero _ hc)⟩
variable {e hc}
end Dia
section Lift
variable {n : ℕ}
end Lift
section Conj
variable {n s : ℕ} {d : Fin s → ℕ}
variable (e : (Σ a, Fin (d a)) ≃ Fin n) in

abbrev Gp : Subgroup (GL (Fin n) k) := KOne k (Fin n) ⊔ (unipRad k e ⊓ KO k (Fin n))
def ind (T : Finset (Fin s)) (a : Fin s) : ℕ := if a ∈ T then 1 else 0
variable {e : (Σ a, Fin (d a)) ≃ Fin n} {T : Finset (Fin s)} {c : k} {hc : c ≠ 0}
variable (hc1 : Deep 1 c) (hc2 : Deep (-1) c⁻¹)
include hc1 hc2
end Conj
section Factor
variable {n s : ℕ} {d : Fin s → ℕ} {e : (Σ a, Fin (d a)) ≃ Fin n} {T : Finset (Fin s)}
end Factor
section Step
variable {n s : ℕ} {d : Fin s → ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (e : (Σ a, Fin (d a)) ≃ Fin n) (π : Representation ℂ (GL (Fin n) k) V) {c : k} (hc : c ≠ 0) in

def Claim (C : Fin s → ℕ) : Prop :=
  ∀ w ∈ fixed π (Gp e), π (dia e hc C) w ∈ twKer π (KOne k (Fin n)) 1 → w = 0
variable {e : (Σ a, Fin (d a)) ≃ Fin n} {π : Representation ℂ (GL (Fin n) k) V} {c : k} {hc : c ≠ 0}
  (hc1 : Deep 1 c) (hc2 : Deep (-1) c⁻¹)
include hc1 hc2
end Step
def expo (s M : ℕ) (a : Fin s) : ℕ := (M + 1) * (s - 1 - a)
section Walk
variable {n s : ℕ} {d : Fin s → ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {e : (Σ a, Fin (d a)) ≃ Fin n} {π : Representation ℂ (GL (Fin n) k) V} {c : k} {hc : c ≠ 0}
  (hc1 : Deep 1 c) (hc2 : Deep (-1) c⁻¹)
include hc1 hc2
end Walk
end GlobalTheory.DepthZeroJac


