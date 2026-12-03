-- Prove2me | Definitions.hex_f9.hex_1c.Def_Formalism_LocalToGlobal_Columns_Adelic
-- name    : Formalism_LocalToGlobal_Columns_Adelic
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T05:31:41.338149+00:00
-- url     : https://prove2.me/theorems/f91cd147-beab-50f2-9998-e5d552d62b79
-- title:
--   Adelic
-- statement:
--   Definitions and structural lemmas for Adelic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/Adelic.lean

import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_a3.hex_64.Thm_Formalism_UG_Final_HermBridge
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section RedA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
abbrev iA (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] :
    E →+* E ⊗[F] Formalism.L2.Herm.Af F :=
  Formalism.UG.inclE (F := F) (Formalism.L2.Herm.Af F)
def IntAtA (P : Pl E) (a : E ⊗[F] Formalism.L2.Herm.Af F) : Prop :=
  ∃ s : 𝓞 E, s ∉ P.asIdeal ∧ iA F E (algebraMap (𝓞 E) E s) * a ∈ Formalism.L2.Herm.intAf F E
def redA (P : Pl E) (a : E ⊗[F] Formalism.L2.Herm.Af F) : kP P :=
  open Classical in
  if h : ∃ c : kP P, ∃ s : 𝓞 E, s ∉ P.asIdeal ∧ ∃ hm : iA F E (algebraMap (𝓞 E) E s) * a ∈ Formalism.L2.Herm.intAf F E,
      Ideal.Quotient.mk P.asIdeal s * c = resS F P ⟨_, hm⟩
  then h.choose else 0
def pullV {n : ℕ} (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (v : Fin n → E) : Fin n → E ⊗[F] Formalism.L2.Herm.Af F :=
  ((x⁻¹ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) : Matrix (Fin n) (Fin n) _) *ᵥ fun i => iA F E (v i)
end RedA
section Groups
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
def mirab (κ : Type) [CommRing κ] (n : ℕ) [NeZero n] : Subgroup (GL (Fin n) κ) where
  carrier := {g | ∀ j, (g : Matrix (Fin n) (Fin n) κ) (lastIdx n) j = if j = lastIdx n then 1 else 0}
  one_mem' := by
    intro j
    show (1 : Matrix (Fin n) (Fin n) κ) (lastIdx n) j = _
    rw [Matrix.one_apply]
    by_cases h : j = lastIdx n
    · simp [h]
    · simp [h, Ne.symm h]
  mul_mem' := by
    intro x y hx hy j
    show ((x : Matrix (Fin n) (Fin n) κ) * (y : Matrix (Fin n) (Fin n) κ)) (lastIdx n) j = _
    rw [Matrix.mul_apply, Finset.sum_eq_single (lastIdx n)]
    · rw [hx (lastIdx n), if_pos rfl, one_mul, hy j]
    · intro l _ hl
      rw [hx l, if_neg hl, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  inv_mem' := by
    intro x hx j
    have h1 : ((x * x⁻¹ : GL (Fin n) κ) : Matrix (Fin n) (Fin n) κ) (lastIdx n) j =
        (1 : Matrix (Fin n) (Fin n) κ) (lastIdx n) j := by rw [mul_inv_cancel]; rfl
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (lastIdx n)] at h1
    · rw [hx (lastIdx n), if_pos rfl, one_mul] at h1
      rw [h1, Matrix.one_apply]
      by_cases h : j = lastIdx n
      · simp [h]
      · simp [h, Ne.symm h]
    · intro l _ hl
      rw [hx l, if_neg hl, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ)
abbrev URat : Subgroup (GL (Fin n) E) := Formalism.L2.DIV.UR hc (1 : Matrix (Fin n) (Fin n) E)
abbrev UAd : Subgroup (GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := Formalism.L2.DIV.UA hc (1 : Matrix (Fin n) (Fin n) E)
theorem ad_gram_hStd : Formalism.UG.gram (hStd E n) = 1 := by
  ext i j
  show (∑ k, star (Pi.single i (1 : E) k) * Pi.single j (1 : E) k) = (1 : Matrix (Fin n) (Fin n) E) i j
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, star_one, one_mul, Pi.single_apply, Matrix.one_apply]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, star_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
def ratHom : URat hc n →* UF E n where
  toFun γ := ⟨Formalism.UG.glEquiv (γ : GL (Fin n) E), by
    have h := (Formalism.UG.Final.HermBridge E (Fin n) (hStd E n) (γ : GL (Fin n) E)).1
    rw [ad_gram_hStd] at h
    exact h γ.2⟩
  map_one' := by
    apply Subtype.ext
    show Formalism.UG.glEquiv (1 : GL (Fin n) E) = 1
    ext x i
    simp [Formalism.UG.glEquiv]
  map_mul' := by
    intro a b
    apply Subtype.ext
    show Formalism.UG.glEquiv ((a : GL (Fin n) E) * (b : GL (Fin n) E)) = Formalism.UG.glEquiv (a : GL (Fin n) E) * Formalism.UG.glEquiv (b : GL (Fin n) E)
    ext x i
    simp [Formalism.UG.glEquiv, Matrix.mulVec_mulVec]
end Groups
section Levels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ)
theorem ratHom_bijective : Function.Bijective (ratHom hc n) := by
  constructor
  · intro a b hab
    have h1 : Formalism.UG.glEquiv (a : GL (Fin n) E) = Formalism.UG.glEquiv (b : GL (Fin n) E) := congrArg Subtype.val hab
    have h2 : (a : GL (Fin n) E) = b := by
      simpa [Formalism.UG.glEquiv] using h1
    exact Subtype.ext h2
  · intro u
    let g : GL (Fin n) E := Matrix.GeneralLinearGroup.toLin.symm
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv E (Fin n → E)).symm (u : Sp E n ≃ₗ[E] Sp E n))
    have hg : Formalism.UG.glEquiv g = (u : Sp E n ≃ₗ[E] Sp E n) := by
      simp [g, Formalism.UG.glEquiv]
    have h := (Formalism.UG.Final.HermBridge E (Fin n) (hStd E n) g).2
    rw [ad_gram_hStd, hg] at h
    have hm : g ∈ URat hc n := h u.2
    exact ⟨⟨g, hm⟩, Subtype.ext hg⟩
def ratEquiv : URat hc n ≃* UF E n := MulEquiv.ofBijective (ratHom hc n) (ratHom_bijective hc n)
def ratIn : URat hc n →* UAd hc n where
  toFun γ := (Formalism.L2.DIV.ratEl γ : UAd hc n)
  map_one' := Subtype.ext (map_one (Formalism.UG.bc (n := Fin n) (iA F E)))
  map_mul' a b := Subtype.ext (map_mul (Formalism.UG.bc (n := Fin n) (iA F E)) (a : GL (Fin n) E) b)
variable [NeZero n] (ST SG : Finset (Pl E))
def mirAt (P : Pl E) : Subgroup (GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) :=
  ((mirab (kP P) n).comap (redAt (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) P)).map
    (St (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))).subtype
def J0 : Subgroup (GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) :=
  UAd hc n ⊓ St (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) ⊓ ⨅ P ∈ ST, mirAt (F := F) n P
theorem congruence_le_adelic_unitary : J0 hc n ST ≤ UAd hc n := by
  unfold J0
  exact le_trans inf_le_left inf_le_left
theorem congruence_subgroup_le_stabilizer : J0 hc n ST ≤ St (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := by
  unfold J0
  exact le_trans inf_le_left inf_le_right
def redG : J0 hc n ST →* GLG E n SG :=
  MonoidHom.pi fun w : SG =>
    (redAt (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) w.1).comp (Subgroup.inclusion (congruence_subgroup_le_stabilizer hc n ST))
def K1 : Subgroup (GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := (redG hc n ST SG).ker.map (J0 hc n ST).subtype
abbrev adPt : Type := UAd hc n ⧸ (K1 hc n ST SG).subgroupOf (UAd hc n)
def ToUnitaryAdelic : J0 hc n ST →* UAd hc n := Subgroup.inclusion (congruence_le_adelic_unitary hc n ST)
theorem mem_principal_congruence_of {m : J0 hc n ST} (hm : redG hc n ST SG m = 1) :
    ToUnitaryAdelic hc n ST m ∈ (K1 hc n ST SG).subgroupOf (UAd hc n) := by
  rw [Subgroup.mem_subgroupOf]
  unfold K1
  exact Subgroup.mem_map.2 ⟨m, (MonoidHom.mem_ker).2 hm, rfl⟩
theorem K1_conj (k : J0 hc n ST) {a : UAd hc n} (ha : a ∈ (K1 hc n ST SG).subgroupOf (UAd hc n)) :
    ToUnitaryAdelic hc n ST k * a * (ToUnitaryAdelic hc n ST k)⁻¹ ∈ (K1 hc n ST SG).subgroupOf (UAd hc n) := by
  rw [Subgroup.mem_subgroupOf] at ha ⊢
  unfold K1 at ha ⊢
  obtain ⟨y, hy, hya⟩ := Subgroup.mem_map.1 ha
  refine Subgroup.mem_map.2 ⟨k * y * k⁻¹, (redG hc n ST SG).normal_ker.conj_mem y hy k, ?_⟩
  have hya' : (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = (a : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := hya
  show (k : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) * (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) * (k : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))⁻¹ = (k : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) * (a : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) * (k : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))⁻¹
  rw [hya']
variable (H : Subgroup (GLG E n SG))
abbrev JH : Subgroup (J0 hc n ST) := H.comap (redG hc n ST SG)
def redH : JH hc n ST SG H →* H :=
  ((redG hc n ST SG).comp (JH hc n ST SG H).subtype).codRestrict H (fun x => x.2)
def AdG : Type := URat hc n × (JH hc n ST SG H ⧸ (redH hc n ST SG H).ker)
instance : Group (AdG hc n ST SG H) := inferInstanceAs (Group (URat hc n × (JH hc n ST SG H ⧸ (redH hc n ST SG H).ker)))
def adHom : AdG hc n ST SG H →* UF E n × H :=
  show URat hc n × (JH hc n ST SG H ⧸ (redH hc n ST SG H).ker) →* UF E n × H from MonoidHom.prodMap (ratHom hc n) (QuotientGroup.kerLift (redH hc n ST SG H))
def rawSm (γ : URat hc n) (k : J0 hc n ST) (x : UAd hc n) : UAd hc n :=
  ratIn hc n γ * x * (ToUnitaryAdelic hc n ST k)⁻¹
theorem rawSm_wd (γ : URat hc n) (k₁ k₂ : JH hc n ST SG H) (x₁ x₂ : UAd hc n)
    (hk : k₁⁻¹ * k₂ ∈ (redH hc n ST SG H).ker) (hx : x₁⁻¹ * x₂ ∈ (K1 hc n ST SG).subgroupOf (UAd hc n)) :
    (rawSm hc n ST γ k₁.1 x₁)⁻¹ * rawSm hc n ST γ k₂.1 x₂ ∈ (K1 hc n ST SG).subgroupOf (UAd hc n) := by
  have hm : redG hc n ST SG ((k₁⁻¹ * k₂ : JH hc n ST SG H) : J0 hc n ST) = 1 :=
    congrArg Subtype.val ((MonoidHom.mem_ker).1 hk)
  have hu := mem_principal_congruence_of hc n ST SG hm
  have hc' := K1_conj hc n ST SG k₁.1 (Subgroup.mul_mem _ hx (Subgroup.inv_mem _ hu))
  convert hc' using 1
  simp only [rawSm, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
  group
def adSmul (g : URat hc n × (JH hc n ST SG H ⧸ (redH hc n ST SG H).ker)) (q : adPt hc n ST SG) :
    adPt hc n ST SG :=
  Quotient.liftOn₂' g.2 q (fun k x => (rawSm hc n ST g.1 k.1 x : adPt hc n ST SG)) (by
    intro k₁ x₁ k₂ x₂ hk hx
    exact QuotientGroup.eq.2 (rawSm_wd hc n ST SG H g.1 k₁ k₂ x₁ x₂
      (QuotientGroup.leftRel_apply.1 hk) (QuotientGroup.leftRel_apply.1 hx)))
theorem adSmul_mk (γ : URat hc n) (k : JH hc n ST SG H) (x : UAd hc n) :
    adSmul hc n ST SG H (γ, (k : JH hc n ST SG H ⧸ (redH hc n ST SG H).ker)) (x : adPt hc n ST SG) =
      (rawSm hc n ST γ k.1 x : adPt hc n ST SG) := rfl
instance (priority := high) adAct : MulAction (AdG hc n ST SG H) (adPt hc n ST SG) where
  smul := adSmul hc n ST SG H
  one_smul q := by
    induction q using QuotientGroup.induction_on with
    | H x =>
      show adSmul hc n ST SG H (1, ((1 : JH hc n ST SG H) : JH hc n ST SG H ⧸ _)) (x : adPt hc n ST SG) = x
      rw [adSmul_mk]
      congr 1
      simp [rawSm]
  mul_smul g g' q := by
    obtain ⟨γ, k⟩ := g
    obtain ⟨γ', k'⟩ := g'
    induction k using QuotientGroup.induction_on with
    | H k =>
    induction k' using QuotientGroup.induction_on with
    | H k' =>
    induction q using QuotientGroup.induction_on with
    | H x =>
      show adSmul hc n ST SG H (γ * γ', ((k * k' : JH hc n ST SG H) : JH hc n ST SG H ⧸ _)) (x : adPt hc n ST SG) =
        adSmul hc n ST SG H (γ, (k : JH hc n ST SG H ⧸ _)) (adSmul hc n ST SG H (γ', (k' : JH hc n ST SG H ⧸ _)) x)
      rw [adSmul_mk, adSmul_mk, adSmul_mk]
      congr 1
      simp only [rawSm, map_mul, Subgroup.coe_mul, _root_.mul_inv_rev]
      group
end Levels
section DecoOf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {n : ℕ} [NeZero n] (ST SG : Finset (Pl E))
def decoRaw (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) : Deco E n ST SG where
  N := Formalism.UG.CS.globLat x (stdLat E n)
  f P v := open Classical in
    if v ∈ Formalism.HermitianLatticesTheory.localization₂ P.1.asIdeal (Formalism.UG.CS.globLat x (stdLat E n)) then redA P.1 (pullV x v (lastIdx n)) else 0
  be w v := open Classical in
    if v ∈ Formalism.HermitianLatticesTheory.localization₂ w.1.asIdeal (Formalism.UG.CS.globLat x (stdLat E n)) then fun i => redA w.1 (pullV x v i) else 0
def decoOf (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) : DecoSet E n ST SG :=
  open Classical in if h : (decoRaw ST SG x).Ok then ⟨_, h⟩ else DecoSet.base E n ST SG
end DecoOf
section DecoPt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
def decoPt (q : adPt hc n ST SG) : DecoSet E n ST SG :=
  decoOf ST SG ((Quotient.out q : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))
end DecoPt
section Iso
variable {K : Type} [Field K] [NumberField K] [StarRing K]
def pullGSD (S : GSD K) (G' D' : Type) [Group G'] [MulAction G' D'] (φ : G' →* S.G) (p : D' → S.D) : GSD K where
  G := G'
  D := D'
  V := S.V
  ιV := S.ιV
  bV := S.bV
  pair := S.pair
  ρ := S.ρ.comp φ
  Nab := S.Nab ∘ p
  Del := S.Del ∘ p
theorem repr_self_mem (S : GSD K) (i j : S.ιV) : S.bV.repr (S.bV j) i ∈ Formalism.DivisionValues.cmMax K := by
  rw [S.bV.repr_self, Finsupp.single_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _
def pullIso (S : GSD K) (G' D' : Type) [Group G'] [MulAction G' D'] (φ : G' →* S.G) (p : D' → S.D)
    (hφ : Function.Bijective φ) (hp : Function.Bijective p) (heq : ∀ (g : G') (d : D'), p (g • d) = φ g • p d) :
    GSD.Iso (pullGSD S G' D' φ p) S where
  eG := MulEquiv.ofBijective φ hφ
  eD := Equiv.ofBijective p hp
  eV := LinearEquiv.refl K S.V
  smul := heq
  rho _ _ := rfl
  pair _ _ := rfl
  nab _ := (Submodule.map_id _).symm
  del _ := (Submodule.map_id _).symm
  rat i j := repr_self_mem S i j
  rat_symm i j := repr_self_mem S i j
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
instance decoActH : MulAction (UF E n × H) (DecoSet E n ST SG) :=
  MulAction.compHom _ (MonoidHom.prodMap (MonoidHom.id (UF E n)) H.subtype)
structure OnDeco (S : GSD K) where
  eG : (UF E n × H) ≃* S.G
  eD : DecoSet E n ST SG ≃ S.D
  smul : ∀ (g : UF E n × H) (d : DecoSet E n ST SG), eD (g • d) = eG g • eD d
variable {hc n ST SG H}
def adGSD (hc : Formalism.BasicNotions.CMData F E) {S : GSD K} (o : OnDeco n ST SG H S) : GSD K :=
  pullGSD S (AdG hc n ST SG H) (adPt hc n ST SG) (o.eG.toMonoidHom.comp (adHom hc n ST SG H)) (o.eD ∘ decoPt hc n ST SG)
variable (hc n ST SG H)
def DecoOfOk : Prop := ∀ x ∈ UAd hc n, (decoRaw ST SG x).Ok
def DecoPtBij : Prop := Function.Bijective (decoPt hc n ST SG)
def DecoPtEqv : Prop :=
  ∀ (g : AdG hc n ST SG H) (q : adPt hc n ST SG), decoPt hc n ST SG (adSmul hc n ST SG H g q) = adHom hc n ST SG H g • decoPt hc n ST SG q
def RedHSurj : Prop := Function.Surjective (redH hc n ST SG H)
theorem adHom_bijective (hR : RedHSurj hc n ST SG H) : Function.Bijective (adHom hc n ST SG H) := by
  have h1 := ratHom_bijective hc n
  have h2 : Function.Bijective (QuotientGroup.kerLift (redH hc n ST SG H)) := by
    refine ⟨QuotientGroup.kerLift_injective _, fun h => ?_⟩
    obtain ⟨k, rfl⟩ := hR h
    exact ⟨(k : JH hc n ST SG H ⧸ (redH hc n ST SG H).ker), rfl⟩
  show Function.Bijective (Prod.map (ratHom hc n) (QuotientGroup.kerLift (redH hc n ST SG H)))
  exact ⟨h1.1.prodMap h2.1, h1.2.prodMap h2.2⟩
def adelicIso {S : GSD K} (o : OnDeco n ST SG H S) (hB : DecoPtBij hc n ST SG) (hE : DecoPtEqv hc n ST SG H)
    (hR : RedHSurj hc n ST SG H) : GSD.Iso (adGSD hc o) S :=
  pullIso S _ _ _ _ (o.eG.bijective.comp (adHom_bijective hc n ST SG H hR)) (o.eD.bijective.comp hB) (by
    intro g q
    show o.eD (decoPt hc n ST SG (adSmul hc n ST SG H g q)) = o.eG (adHom hc n ST SG H g) • o.eD (decoPt hc n ST SG q)
    rw [hE, o.smul])
end Iso
end Formalism.L2.Col


