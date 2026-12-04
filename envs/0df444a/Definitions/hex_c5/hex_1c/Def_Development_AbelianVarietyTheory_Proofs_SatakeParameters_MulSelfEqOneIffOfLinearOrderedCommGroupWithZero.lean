-- Prove2me | Definitions.hex_c5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSelfEqOneIffOfLinearOrderedCommGroupWithZero
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSelfEqOneIffOfLinearOrderedCommGroupWithZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:49:37.38384+00:00
-- url     : https://prove2.me/theorems/c51c6504-ddfd-54b5-8985-2bd13102008a
-- title:
--   Mul Self Eq One Iff Of Linear Ordered Comm Group With Zero
-- statement:
--   Definitions and structural lemmas for Mul Self Eq One Iff Of Linear Ordered Comm Group With Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MulSelfEqOneIffOfLinearOrderedCommGroupWithZero.lean

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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


set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix
namespace GlobalTheory.Hk3.Inh
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
abbrev W1 (L : Type) : Type := Matrix (Fin 1) (Fin 1) L
theorem mem_int {x : L} : x ∈ intL L ↔ Valued.v x ≤ 1 := Iff.rfl
def bb (σ : L →+* L) (δ : L) (x y : L) : L := (δ * (σ y * x) + σ (δ * (σ y * x))) / 2
def rho0 (σ : L →+* L) (δ : L) (ψ : AddChar L ℂ) (x : L) : Module.End ℂ (L → ℂ) where
  toFun φ := fun w => ψ (bb σ δ w x) * φ (w + x)
  map_add' φ φ' := by funext w; simp [mul_add]
  map_smul' c φ := by funext w; simp [mul_left_comm]
omit [Valued L (WithZero (Multiplicative ℤ))] in
theorem residual_rep_mul (σ : L →+* L) (δ : L) (ψ : AddChar L ℂ) (x y : L) (φ : L → ℂ) :
    rho0 σ δ ψ x (rho0 σ δ ψ y φ) = ψ (bb σ δ x y) • rho0 σ δ ψ (x + y) φ := by
  funext w
  show ψ (bb σ δ w x) * (ψ (bb σ δ (w + x) y) * φ (w + x + y)) = ψ (bb σ δ x y) * (ψ (bb σ δ w (x + y)) * φ (w + (x + y)))
  rw [← mul_assoc, ← mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, add_assoc]
  congr 2
  simp only [bb, map_add, map_mul]; ring
open Classical in

def vac0 (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] : L → ℂ := fun w => if w ∈ intL L then 1 else 0
def Mod (σ : L →+* L) (δ : L) (ψ : AddChar L ℂ) : Submodule ℂ (L → ℂ) := Submodule.span ℂ (Set.range fun x => rho0 σ δ ψ x (vac0 L))
theorem weil_rep_mem_module (σ : L →+* L) (δ : L) (ψ : AddChar L ℂ) (x : L) : ∀ φ ∈ Mod σ δ ψ, rho0 σ δ ψ x φ ∈ Mod σ δ ψ := by
  intro φ hφ
  induction hφ using Submodule.span_induction with
  | mem φ h =>
    obtain ⟨y, rfl⟩ := h
    rw [residual_rep_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
def sub0 (u : L) : Module.End ℂ (L → ℂ) where
  toFun φ := fun w => φ (u * w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
omit [Valued L (WithZero (Multiplicative ℤ))] in
theorem translate_weil_rep_comm (σ : L →+* L) (hσ : ∀ x, σ (σ x) = x) (δ : L) (ψ : AddChar L ℂ) {u : L} (hu : σ u * u = 1) (x : L) (φ : L → ℂ) :
    sub0 u (rho0 σ δ ψ x φ) = rho0 σ δ ψ (σ u * x) (sub0 u φ) := by
  funext w
  show ψ (bb σ δ (u * w) x) * φ (u * w + x) = ψ (bb σ δ w (σ u * x)) * φ (u * (w + σ u * x))
  have : u * (w + σ u * x) = u * w + x := by linear_combination x * hu
  rw [this]
  congr 2
  simp only [bb, map_mul, hσ]; ring
theorem v_of_norm {σ : L →+* L} (hv : ∀ x, Valued.v (σ x) = Valued.v x) {u : L} (hu : σ u * u = 1) : Valued.v u = 1 := by
  have h := congrArg Valued.v hu
  rw [map_mul, hv, map_one] at h
  exact (mul_self_eq_one_iff_of_linearOrderedCommGroupWithZero h)
where
  mul_self_eq_one_iff_of_linearOrderedCommGroupWithZero {a : WithZero (Multiplicative ℤ)} (h : a * a = 1) : a = 1 := by
    rcases lt_trichotomy a 1 with h1 | h1 | h1
    · exact absurd h (ne_of_lt (mul_lt_one_of_lt_of_le h1 h1.le))
    · exact h1
    · exact absurd h (ne_of_gt (one_lt_mul_of_lt_of_le h1 h1.le))
theorem translate_vacuum_unit {u : L} (hu : Valued.v u = 1) : sub0 u (vac0 L) = vac0 L := by
  funext w
  show vac0 L (u * w) = vac0 L w
  simp only [vac0, mem_int, map_mul, hu, one_mul]
section Main
variable {ϖ : L} {σ : L →+* L} {q : ℕ} {δ : L} {ψ : AddChar L ℂ}
abbrev U1 (σ : L →+* L) : Type := UJ σ ((1 : GL (Fin 1) L) : Matrix (Fin 1) (Fin 1) L)
def ent (g : U1 σ) : L := ((g : GL (Fin 1) L) : Matrix (Fin 1) (Fin 1) L) 0 0
omit [Valued L (WithZero (Multiplicative ℤ))] in
theorem ent_norm (g : U1 σ) : σ (ent g) * ent g = 1 := by
  have hg : cT σ ((g : GL (Fin 1) L) : Matrix (Fin 1) (Fin 1) L) * ((1 : GL (Fin 1) L) : Matrix (Fin 1) (Fin 1) L) *
    ((g : GL (Fin 1) L) : Matrix (Fin 1) (Fin 1) L) = ((1 : GL (Fin 1) L) : Matrix (Fin 1) (Fin 1) L) := g.2
  have := congrFun (congrFun hg 0) 0
  simpa [cT, Matrix.mul_apply, ent] using this
omit [Valued L (WithZero (Multiplicative ℤ))] in
theorem ent_mul (g g' : U1 σ) : ent (g * g') = ent g * ent g' := by
  simp [ent, Matrix.mul_apply]
omit [Valued L (WithZero (Multiplicative ℤ))] in
theorem uu_norm (hσ : ∀ x, σ (σ x) = x) (p : U1 σ × U1 σ) : σ (σ (ent p.2) * ent p.1) * (σ (ent p.2) * ent p.1) = 1 := by
  rw [map_mul, hσ]
  linear_combination (σ (ent p.1) * ent p.1) * ent_norm p.2 + ent_norm p.1
theorem translate_mem_weil_module (h : IsUnramInv ϖ σ q) {u : L} (hu : σ u * u = 1) : ∀ φ ∈ Mod σ δ ψ, sub0 u φ ∈ Mod σ δ ψ := by
  intro φ hφ
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨y, rfl⟩ := hφ
    rw [translate_weil_rep_comm σ h.1 δ ψ hu, translate_vacuum_unit (v_of_norm h.2.1 hu)]
    exact Submodule.subset_span ⟨_, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
variable (σ δ ψ) in

def rho (x : W1 L) : Module.End ℂ (Mod σ δ ψ) := (rho0 σ δ ψ (x 0 0)).restrict (weil_rep_mem_module σ δ ψ (x 0 0))
variable (δ ψ) in

def om (h : IsUnramInv ϖ σ q) : U1 σ × U1 σ →* Module.End ℂ (Mod σ δ ψ) where
  toFun p := (sub0 (σ (ent p.2) * ent p.1)).restrict (translate_mem_weil_module h (uu_norm h.1 p))
  map_one' := by
    ext φ w
    show (φ : L → ℂ) (σ (ent 1) * ent 1 * w) = (φ : L → ℂ) w
    simp [ent]
  map_mul' p p' := by
    ext φ w
    show (φ : L → ℂ) (σ (ent (p.2 * p'.2)) * ent (p.1 * p'.1) * w) =
      (φ : L → ℂ) (σ (ent p'.2) * ent p'.1 * (σ (ent p.2) * ent p.1 * w))
    rw [ent_mul, ent_mul, map_mul]; congr 1; ring
theorem weil_rep_zero (φ : L → ℂ) : rho0 σ δ ψ 0 φ = φ := by
  funext w
  show ψ (bb σ δ w 0) * φ (w + 0) = φ w
  simp [bb]
variable (σ δ ψ) in

def vac : Mod σ δ ψ := ⟨vac0 L, Submodule.subset_span ⟨0, weil_rep_zero _⟩⟩
end Main
section Laurent
abbrev K9 : Type := GaloisField 3 2
def frobL : LaurentSeries K9 →+* LaurentSeries K9 where
  toFun f := f.map (frobenius K9 3)
  map_one' := HahnSeries.map_one (frobenius K9 3).toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (frobenius K9 3).toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
end Laurent
end GlobalTheory.Hk3.Inh
end


