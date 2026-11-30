-- Prove2me | Definitions.hex_60.hex_64.Def_Development_AbelianVarietyTheory_BlockTheory_ClassSums_StabilizerKernelSums
-- name    : Development_AbelianVarietyTheory_BlockTheory_ClassSums_StabilizerKernelSums
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:53:05.503178+00:00
-- url     : https://prove2.me/theorems/6064f7cb-4f8a-5a68-b3e6-e7122fdd259e
-- title:
--   Stabilizer Kernel Sums
-- statement:
--   Definitions and structural lemmas for Stabilizer Kernel Sums, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ClassSums/StabilizerKernelSums.lean

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Ker
open scoped TensorProduct ComplexConjugate
namespace GlobalTheory.IndefiniteRowSideFullHecke.StabilizerKernelSums
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D}
theorem mt_mul (V : HSp D) (g h : GA D V) : mt V (g * h) = mt V g * mt V h := by
  simp only [Formalism.L2.Theta.mt, map_mul, Units.val_mul]
theorem mt_one (V : HSp D) : mt V 1 = 1 := by
  simp only [Formalism.L2.Theta.mt, map_one, Units.val_one]
theorem triv_iff (V : HSp D) (a : AE D) (g : GA D V) :
    (∀ i j, a * (mt V g - 1) i j = 0) ↔ a • (mt V g - 1) = 0 := by
  rw [← Matrix.ext_iff]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
theorem smul_sub_one_eq_zero_of_left_inv {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (a : R) (A B : Matrix n n R)
    (h : B * A = 1) (ha : a • (A - 1) = 0) : a • (B - 1) = 0 := by
  have e : B - 1 = -(B * (A - 1)) := by rw [mul_sub, h, mul_one, neg_sub]
  rw [e, smul_neg, ← mul_smul_comm, ha, mul_zero, neg_zero]
theorem triv_inv (V : HSp D) (a : AE D) (g : GA D V) (h : ∀ i j, a * (mt V g - 1) i j = 0) :
    ∀ i j, a * (mt V g⁻¹ - 1) i j = 0 :=
  (triv_iff V a g⁻¹).2 (smul_sub_one_eq_zero_of_left_inv a (mt V g) (mt V g⁻¹)
    ((mt_mul V g⁻¹ g).symm.trans ((congrArg (mt V) (inv_mul_cancel g)).trans (mt_one V))) ((triv_iff V a g).1 h))
def offGrp (V : HSp D) (I : Ideal (𝓞 D.host.F)) : Subgroup (GA D V) where
  carrier := {g | g ∈ GfC V ∧ TrivAt V I g}
  one_mem' := ⟨one_mem _, fun v _ ε _ i j => by simp [mt_one]⟩
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    refine ⟨mul_mem hg hh, fun v hv ε hε => ?_⟩
    have a := (triv_iff V _ g).1 (hg' v hv ε hε)
    have b := (triv_iff V _ h).1 (hh' v hv ε hε)
    refine (triv_iff V _ _).2 ?_
    have e : mt V (g * h) - 1 = (mt V g - 1) * mt V h + (mt V h - 1) := by
      rw [mt_mul, sub_mul, one_mul]; abel
    rw [e, smul_add, ← smul_mul_assoc, a, b, zero_mul, add_zero]
  inv_mem' := by
    intro g hg
    exact ⟨(GfC V).inv_mem hg.1, fun v hv ε hε => triv_inv V _ g (hg.2 v hv ε hε)⟩
def offStab (V : HSp D) (I : Ideal (𝓞 D.host.F)) (L : GlobalTheory.SW.Lt D.host.E V.rank) : Set (offGrp V I) :=
  {g | IsMov (fmt V (g : GA D V)) L L}
section Family
variable (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (μ : Measure (WO S T)) (𝓕 : Set (WO S T))
  {m : ℕ} (u : Fin m → WO S T → ℂ)
def pairSum (g₁ g₂ : GA D T) : ℂ := ∑ j, ipO μ 𝓕 (om (1, g₁) (u j)) (om (1, g₂) (u j))
def coef (g : GA D T) : ℂ := ∑ j, ipO μ 𝓕 (om (1, g) (u j)) (u j)
def thetaProd (g₁ g₂ : GA D T) (h : GA D S) : ℂ := ∑ j, om (h, g₁) (u j) 0 * conj (om (h, g₂) (u j) 0)
def KernelSum : Prop :=
  ∀ (ν : Measure (GA D S)) (𝓖 : Set (GA D S)), ν.IsHaarMeasure → IsFundamentalDomain (GQ S) 𝓖 ν →
    ν 𝓖 ≠ ⊤ ∧ ∀ g₁ g₂ : GA D T, IntegrableOn (thetaProd om u g₁ g₂) 𝓖 ν ∧
      HasSum (fun γ : GQ T => ((ν 𝓖).toReal : ℂ) * pairSum om μ 𝓕 u g₁ ((γ : GA D T) * g₂))
        (∫ h in 𝓖, thetaProd om u g₁ g₂ h ∂ν)
def MatrixCoefficientIntegrability : Prop :=
  ∀ ν : Measure (GA D T), ν.IsHaarMeasure → Integrable (fun g => ‖coef om μ 𝓕 u g‖) ν
def MassOff (I : Ideal (𝓞 D.host.F)) (L : GlobalTheory.SW.Lt D.host.E T.rank) : Prop :=
  coef om μ 𝓕 u 1 ≠ 0 → ∀ ν : Measure (offGrp T I), ν.IsHaarMeasure → ν (offStab T I L) = 1 →
    IntegrableOn (fun g : offGrp T I => ‖coef om μ 𝓕 u g / coef om μ 𝓕 u 1‖) (offStab T I L)ᶜ ν ∧
      ∫ g in (offStab T I L)ᶜ, ‖coef om μ 𝓕 u g / coef om μ 𝓕 u 1‖ ∂ν < 1
def CoefFactor (I : Ideal (𝓞 D.host.F)) : Prop :=
  ∀ a : GA D T, TrivOff T I a → ∀ g ∈ offGrp T I,
    coef om μ 𝓕 u (a * g) * coef om μ 𝓕 u 1 = coef om μ 𝓕 u a * coef om μ 𝓕 u g
end Family
def vecs (C : Ctx S T) (Lv : GlobalTheory.SW.Level C.X) (hn : T.rank ≤ S.rank) (B : C.Bas) (f' : WO S T → ℂ) {m : ℕ}
    (Q : Fin m → MvPolynomial (FVar D T.rank S.rank) ℂ) : Fin m → WO S T → ℂ :=
  fun j => C.fvec B (C.uVec Lv hn f') (Q j)
def InWeilActionSetting (P : ∀ {D : D7} {S T : HSp D} (C : Ctx S T) (_ : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ))
    (_ : GlobalTheory.SW.Level C.X) (_ : Measure (WO S T)) (_ : Set (WO S T)) {m : ℕ} (_ : Fin m → WO S T → ℂ), Prop) : Prop :=
  ∀ (D : D7) (S T : HSp D) (C : Ctx S T), 4 * (Module.finrank ℚ D.host.E * T.rank) + 4 ≤ S.rank →
    ∀ om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ), IsWeak C.ψ S T om →
    ∀ (Lv : GlobalTheory.SW.Level C.X) (hn : T.rank ≤ S.rank), IdemTwo Lv.w →
    ∀ B : C.Bas, C.IsB B → ∀ f' : WO S T → ℂ, C.IsBase Lv B f' →
    ∀ (m : ℕ) (Q : Fin m → MvPolynomial (FVar D T.rank S.rank) ℂ), C.IsFam Q →
    ∀ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsCovolOne (ratL T S) μ 𝓕 →
      P C om Lv μ 𝓕 (vecs C Lv hn B f' Q)
def KernelIdentity : Prop :=
  InWeilActionSetting fun C om _ μ 𝓕 _ u => (∀ j, C.IsTh (u j)) ∧ KernelSum om μ 𝓕 u
def CoefSize : Prop :=
  InWeilActionSetting fun C om Lv μ 𝓕 _ u => MatrixCoefficientIntegrability om μ 𝓕 u ∧ MassOff om μ 𝓕 u (C.under Lv) C.X.Λ
def CoefProduct : Prop :=
  InWeilActionSetting fun C om Lv μ 𝓕 _ u => CoefFactor om μ 𝓕 u (C.under Lv)
def Target : Prop := KernelIdentity ∧ CoefSize
end GlobalTheory.IndefiniteRowSideFullHecke.StabilizerKernelSums
end


