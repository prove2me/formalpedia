-- Prove2me | Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T03:36:52.229683+00:00
-- url     : https://prove2.me/theorems/ad782764-6638-511d-b09f-09a38a8c6325
-- title:
--   Embeds Level Zero Depth Zero
-- statement:
--   Definitions and structural lemmas for Embeds Level Zero Depth Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/EmbedsLevelZeroDepthZero.lean

import Mathlib
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_74.hex_7c.Thm_GlobalTheory_FiniteGL_mem_unipRadical
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_29.hex_e0.Thm_GlobalTheory_Parabolic_isTwoBlock_twoBlocks
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_SmGL_coe_mem_unipRad
import Theorems.hex_5c.hex_c9.Thm_GlobalTheory_SmGL_mem_unipRad
import Theorems.hex_82.hex_fa.Thm_GlobalTheory_SmGL_parab_le_normalizer
import Theorems.hex_36.hex_58.Thm_GlobalTheory_SmGL_twist_twist
import Theorems.hex_8f.hex_4d.Thm_GlobalTheory_SplitWeil_Model_KOne_le_KO
import Theorems.hex_3d.hex_b4.Thm_GlobalTheory_StepData_KOne_le_KO
import Theorems.hex_a2.hex_7f.Thm_GlobalTheory_StepData_intM_of_mem_KO
import Theorems.hex_d2.hex_9a.Thm_GlobalTheory_StepData_isOpen_KOne
import Theorems.hex_a9.hex_19.Thm_GlobalTheory_StepData_mem_KO
import Theorems.hex_45.hex_b9.Thm_GlobalTheory_StepData_residue_eq_zero_iff_lt
import Theorems.hex_24.hex_7b.Thm_GlobalTheory_StepData_valuation_det_of_mem_KO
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
import Theorems.hex_8d.hex_4d.Thm_P2M_GlobalTheory_SmGL_val_emb__6050fcaf31c9
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
namespace GlobalTheory.LocGL
section General
variable {G M V : Type} [Group G] [Group M] [AddCommGroup V] [Module ℂ V]
def levelRep (ρ : Representation ℂ G V) {P J : Subgroup G} (hP : P ≤ Subgroup.normalizer (J : Set G)) (q : P →* M)
    (hq : Function.Surjective q) (hk : ∀ p, q p = 1 → (p : G) ∈ J) : Representation ℂ M (fixed ρ J) :=
  descend (onFixed ρ J P.subtype fun p => hP p.2) q hq fun p hp =>
    LinearMap.ext fun v => Subtype.ext (mem_fixed.1 v.2 _ (hk p hp))
theorem levelRep_apply (ρ : Representation ℂ G V) {P J : Subgroup G} (hP : P ≤ Subgroup.normalizer (J : Set G))
    (q : P →* M) (hq : Function.Surjective q) (hk : ∀ p, q p = 1 → (p : G) ∈ J) (p : P) (v : fixed ρ J) :
    (levelRep ρ hP q hq hk (q p) v : V) = ρ p v := by
  rw [levelRep, descend_apply]; rfl
end General
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
  [Fintype n] [DecidableEq n] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (n) in

def toKO : GL n 𝒪[k] ≃* KO k n :=
  MonoidHom.ofInjective fun _ _ h => Units.ext (Matrix.ext fun i j =>
    Subtype.ext (congrArg (fun g : GL n k => (g : Matrix n n k) i j) h))
variable (n) in

def redK : KO k n →* GL n 𝓀[k] :=
  (GeneralLinearGroup.map (IsLocalRing.residue 𝒪[k])).comp (toKO k n).symm.toMonoidHom
variable {k}
theorem redK_apply (g : KO k n) (i j : n) : (redK k n g : Matrix n n 𝓀[k]) i j =
    IsLocalRing.residue 𝒪[k] ⟨((g : GL n k) : Matrix n n k) i j, StepData.intM_of_mem_KO g.2 i j⟩ := by
  obtain ⟨u, rfl⟩ := (toKO k n).surjective g
  simp only [redK, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  rfl
theorem redK_eq_zero_iff (g : KO k n) (i j : n) :
    (redK k n g : Matrix n n 𝓀[k]) i j = 0 ↔ valuation k (((g : GL n k) : Matrix n n k) i j) < 1 := by
  rw [redK_apply, StepData.residue_eq_zero_iff_lt]
theorem redK_surjective : Function.Surjective (redK k n) := by
  intro x
  choose A hA using fun i j => IsLocalRing.residue_surjective (R := 𝒪[k]) ((x : Matrix n n 𝓀[k]) i j)
  have h1 : (IsLocalRing.residue 𝒪[k]).mapMatrix (Matrix.of A) = x := Matrix.ext hA
  have hd : IsUnit (Matrix.of A).det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, h1]
    exact (GeneralLinearGroup.det x).ne_zero
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hd
  refine ⟨toKO k n u, Units.ext ?_⟩
  simp only [redK, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  rw [← h1, ← hu]; rfl
theorem redK_eq_one_iff (g : KO k n) : redK k n g = 1 ↔ (g : GL n k) ∈ KOne k n := by
  obtain ⟨u, rfl⟩ := (toKO k n).surjective g
  simp only [redK, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  refine ⟨fun h => ⟨u, h, rfl⟩, ?_⟩
  rintro ⟨u', h, e⟩
  obtain rfl : u' = u := (toKO k n).injective (Subtype.ext e)
  exact h
def levelPre (H : Subgroup (GL n 𝓀[k])) : Subgroup (GL n k) := (H.comap (redK k n)).map (KO k n).subtype
theorem mem_levelPre {H : Subgroup (GL n 𝓀[k])} {g : GL n k} :
    g ∈ levelPre H ↔ ∃ h : g ∈ KO k n, redK k n ⟨g, h⟩ ∈ H :=
  ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩, fun ⟨h, hg⟩ => ⟨⟨g, h⟩, hg, rfl⟩⟩
theorem coe_mem_levelPre {H : Subgroup (GL n 𝓀[k])} (g : KO k n) : (g : GL n k) ∈ levelPre H ↔ redK k n g ∈ H :=
  mem_levelPre.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨g.2, h⟩⟩
theorem levelPre_le_KO (H : Subgroup (GL n 𝓀[k])) : levelPre H ≤ KO k n := fun _ h => (mem_levelPre.1 h).1
theorem KOne_le_levelPre (H : Subgroup (GL n 𝓀[k])) : KOne k n ≤ levelPre H := fun g h =>
  mem_levelPre.2 ⟨StepData.KOne_le_KO h, by rw [(redK_eq_one_iff ⟨g, _⟩).2 h]; exact one_mem H⟩
theorem levelPre_bot : levelPre (⊥ : Subgroup (GL n 𝓀[k])) = KOne k n :=
  le_antisymm (fun _ h => let ⟨_, h⟩ := mem_levelPre.1 h; (redK_eq_one_iff _).1 h) (KOne_le_levelPre _)
theorem levelPre_top : levelPre (⊤ : Subgroup (GL n 𝓀[k])) = KO k n :=
  le_antisymm (levelPre_le_KO _) fun _ h => mem_levelPre.2 ⟨h, trivial⟩
theorem levelPre_le_normalizer {H U : Subgroup (GL n 𝓀[k])} (h : H ≤ Subgroup.normalizer (U : Set (GL n 𝓀[k]))) :
    levelPre H ≤ Subgroup.normalizer (levelPre U : Set (GL n k)) := by
  have key : ∀ p ∈ levelPre H, ∀ u ∈ levelPre U, p * u * p⁻¹ ∈ levelPre U := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨u, hu, rfl⟩
    refine ⟨p * u * p⁻¹, ?_, rfl⟩
    show redK k n (p * u * p⁻¹) ∈ U
    rw [map_mul, map_mul, map_inv]
    exact (Subgroup.mem_normalizer_iff.1 (h hp) _).1 hu
  intro p hp
  refine Subgroup.mem_normalizer_iff.2 fun u => ⟨key p hp u, fun h => ?_⟩
  simpa [mul_assoc] using key _ (inv_mem hp) _ h
theorem KO_le_normalizer : KO k n ≤ Subgroup.normalizer (KOne k n : Set (GL n k)) := by
  rw [← levelPre_top, ← levelPre_bot]
  exact levelPre_le_normalizer (by rw [Subgroup.normalizer_eq_top])
def levelZero (π : Representation ℂ (GL n k) V) : Representation ℂ (GL n 𝓀[k]) (fixed π (KOne k n)) :=
  levelRep π KO_le_normalizer (redK k n) redK_surjective fun g => (redK_eq_one_iff g).1
@[simp] theorem levelZero_apply (π : Representation ℂ (GL n k) V) (g : KO k n) (v : fixed π (KOne k n)) :
    (levelZero π (redK k n g) v : V) = π g v := levelRep_apply _ _ _ _ _ g v
def levelZeroMap {π : Representation ℂ (GL n k) V} {σ : Representation ℂ (GL n k) W} (f : π.IntertwiningMap σ) :
    (levelZero π).IntertwiningMap (levelZero σ) where
  toLinearMap := f.toLinearMap.restrict fun v hv => mem_fixed.2 fun u hu => by
    rw [f.toLinearMap_apply, ← f.isIntertwining, mem_fixed.1 hv u hu]
  isIntertwining' x := by
    obtain ⟨g, rfl⟩ := redK_surjective x
    refine LinearMap.ext fun v => Subtype.ext ?_
    show f (levelZero π _ v : V) = (levelZero σ _ _ : W)
    rw [levelZero_apply, levelZero_apply, f.isIntertwining]; rfl
def inflateK (ρ : Representation ℂ (GL n 𝓀[k]) W) : Representation ℂ (KO k n) W := ρ.comp (redK k n)
variable (k)
def parahoric (e : (Σ a, m a) ≃ n) : Subgroup (GL n k) := levelPre (parab 𝓀[k] e)
def proRad (e : (Σ a, m a) ≃ n) : Subgroup (GL n k) := levelPre (unipRad 𝓀[k] e)
variable (m) in

def leviK : Subgroup (Levi k m) := Subgroup.pi Set.univ fun a => KO k (m a)
variable (m) in

def leviKOne : Subgroup (Levi k m) := Subgroup.pi Set.univ fun a => KOne k (m a)
def jMinus (e : (Σ a, m a) ≃ n) : Subgroup (GL n k) := unipRadLower k e ⊓ KOne k n
def jLevi (e : (Σ a, m a) ≃ n) : Subgroup (GL n k) := (leviKOne k m).map (leviEmb k e)
def jPlus (e : (Σ a, m a) ≃ n) : Subgroup (GL n k) := unipRad k e ⊓ KO k n
def parahoricProj (e : (Σ a, m a) ≃ n) : parahoric k e →* Levi 𝓀[k] m :=
  (leviProj 𝓀[k] e).comp (((redK k n).comp (Subgroup.inclusion (levelPre_le_KO _))).codRestrict _
    fun p => (mem_levelPre.1 p.2).2)
variable (m) in

def redLevi : leviK k m →* Levi 𝓀[k] m :=
  MonoidHom.pi fun a => (redK k (m a)).comp
    (((Pi.evalMonoidHom (fun a => GL (m a) k) a).comp (leviK k m).subtype).codRestrict _ fun g => g.2 a trivial)
variable {k}
theorem parahoric_le_normalizer (e : (Σ a, m a) ≃ n) :
    parahoric k e ≤ Subgroup.normalizer (proRad k e : Set (GL n k)) :=
  levelPre_le_normalizer (parab_le_normalizer _ e)
theorem parahoricProj_eq_one_iff (e : (Σ a, m a) ≃ n) (p : parahoric k e) :
    parahoricProj k e p = 1 ↔ (p : GL n k) ∈ proRad k e :=
  (coe_mem_unipRad _ _).symm.trans (coe_mem_levelPre (H := unipRad 𝓀[k] e) ⟨(p : GL n k), levelPre_le_KO _ p.2⟩).symm
theorem parahoricProj_surjective (e : (Σ a, m a) ≃ n) : Function.Surjective (parahoricProj k e) := by
  intro x
  obtain ⟨g, hg⟩ := redK_surjective (leviEmb 𝓀[k] e x)
  refine ⟨⟨g, (coe_mem_levelPre g).2 (hg ▸ leviEmb_mem_parab _ e x)⟩, ?_⟩
  exact (congrArg (leviProj 𝓀[k] e) (Subtype.ext hg)).trans (leviProj_leviEmb 𝓀[k] e x)
omit [Fintype α] [LinearOrder α] in

theorem redLevi_apply (g : leviK k m) (a : α) : redLevi k m g a = redK k (m a) ⟨g.1 a, g.2 a trivial⟩ := rfl
omit [Fintype α] [LinearOrder α] in

theorem redLevi_surjective : Function.Surjective (redLevi k m) := fun x => by
  choose g hg using fun a => redK_surjective (x a)
  exact ⟨⟨fun a => g a, fun a _ => (g a).2⟩, funext hg⟩
omit [Fintype α] [LinearOrder α] in

theorem redLevi_eq_one_iff (g : leviK k m) : redLevi k m g = 1 ↔ (g : Levi k m) ∈ leviKOne k m :=
  ⟨fun h a _ => (redK_eq_one_iff ⟨g.1 a, g.2 a trivial⟩).1 (congrFun h a),
    fun h => funext fun a => (redK_eq_one_iff ⟨g.1 a, g.2 a trivial⟩).2 (h a trivial)⟩
omit [Fintype α] [LinearOrder α] in

theorem leviK_le_normalizer : leviK k m ≤ Subgroup.normalizer (leviKOne k m : Set (Levi k m)) := fun g hg =>
  Subgroup.mem_normalizer_iff.2 fun u => forall₂_congr fun a _ =>
    Subgroup.mem_normalizer_iff.1 (KO_le_normalizer (hg a trivial)) (u a)
omit [LinearOrder α] in

theorem leviEmb_mem_KO (e : (Σ a, m a) ≃ n) {g : Levi k m} (hg : g ∈ leviK k m) : leviEmb k e g ∈ KO k n := by
  have key : ∀ {g : Levi k m}, g ∈ leviK k m → StepData.IntM (leviEmb k e g).val := by
    intro g hg i j
    obtain ⟨⟨a, i⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨b, j⟩, rfl⟩ := e.surjective j
    by_cases h : a = b
    · subst h
      rw [leviEmb_apply_same]
      exact StepData.intM_of_mem_KO (hg a trivial) i j
    · rw [leviEmb_apply_ne k e g h]; exact zero_mem _
  exact StepData.mem_KO.2 ⟨key hg, by rw [← map_inv]; exact key (inv_mem hg)⟩
omit [LinearOrder α] in

theorem redK_leviEmb (e : (Σ a, m a) ≃ n) (g : leviK k m) :
    redK k n ⟨leviEmb k e g, leviEmb_mem_KO e g.2⟩ = leviEmb 𝓀[k] e (redLevi k m g) := by
  ext i j
  obtain ⟨⟨a, i⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨b, j⟩, rfl⟩ := e.surjective j
  by_cases h : a = b
  · subst h
    rw [leviEmb_apply_same, redLevi_apply, redK_apply, redK_apply]
    simp only [leviEmb_apply_same]
  · rw [leviEmb_apply_ne _ e _ h, redK_eq_zero_iff, leviEmb_apply_ne _ e _ h]
    simp
theorem leviEmb_mem_parahoric (e : (Σ a, m a) ≃ n) (g : leviK k m) : leviEmb k e g ∈ parahoric k e :=
  mem_levelPre.2 ⟨leviEmb_mem_KO e g.2, redK_leviEmb e g ▸ leviEmb_mem_parab _ e _⟩
theorem parahoricProj_leviEmb (e : (Σ a, m a) ≃ n) (g : leviK k m) :
    parahoricProj k e ⟨leviEmb k e g, leviEmb_mem_parahoric e g⟩ = redLevi k m g := by
  rw [← leviProj_leviEmb 𝓀[k] e (redLevi k m g)]
  exact congrArg (leviProj 𝓀[k] e) (Subtype.ext (redK_leviEmb e g))
theorem KOne_le_proRad (e : (Σ a, m a) ≃ n) : KOne k n ≤ proRad k e := KOne_le_levelPre _
omit [LinearOrder α] in

theorem jLevi_le_KOne (e : (Σ a, m a) ≃ n) : jLevi k e ≤ KOne k n := by
  rintro _ ⟨g, hg, rfl⟩
  have h : g ∈ leviK k m := fun a _ => StepData.KOne_le_KO (hg a trivial)
  refine (redK_eq_one_iff ⟨_, leviEmb_mem_KO e h⟩).1 ?_
  rw [redK_leviEmb e ⟨g, h⟩, (redLevi_eq_one_iff _).2 hg, map_one]
theorem jLevi_le_proRad (e : (Σ a, m a) ≃ n) : jLevi k e ≤ proRad k e := (jLevi_le_KOne e).trans (KOne_le_proRad e)
def parahoricInv (e : (Σ a, m a) ≃ n) (π : Representation ℂ (GL n k) V) :
    Representation ℂ (Levi 𝓀[k] m) (fixed π (proRad k e)) :=
  levelRep π (parahoric_le_normalizer e) (parahoricProj k e) (parahoricProj_surjective e)
    fun p => (parahoricProj_eq_one_iff e p).1
@[simp] theorem parahoricInv_apply (e : (Σ a, m a) ≃ n) (π : Representation ℂ (GL n k) V) (p : parahoric k e)
    (v : fixed π (proRad k e)) : (parahoricInv e π (parahoricProj k e p) v : V) = π p v :=
  levelRep_apply _ _ _ _ _ p v
@[simp] theorem parahoricInv_redLevi (e : (Σ a, m a) ≃ n) (π : Representation ℂ (GL n k) V) (g : leviK k m)
    (v : fixed π (proRad k e)) : (parahoricInv e π (redLevi k m g) v : V) = π (leviEmb k e g) v := by
  rw [← parahoricProj_leviEmb e, parahoricInv_apply]
def leviLevelZero {α : Type} {m : α → Type} [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
    (τ : Representation ℂ (Levi k m) W) : Representation ℂ (Levi 𝓀[k] m) (fixed τ (leviKOne k m)) :=
  levelRep τ leviK_le_normalizer (redLevi k m) redLevi_surjective fun g => (redLevi_eq_one_iff g).1
omit [Fintype α] [LinearOrder α] in

@[simp] theorem leviLevelZero_apply (τ : Representation ℂ (Levi k m) W) (g : leviK k m) (v : fixed τ (leviKOne k m)) :
    (leviLevelZero τ (redLevi k m g) v : W) = τ g v := levelRep_apply _ _ _ _ _ g v
def toJacquet (e : (Σ a, m a) ≃ n) (π : Representation ℂ (GL n k) V) :
    (parahoricInv e π).IntertwiningMap (leviLevelZero (jacU e π)) where
  toLinearMap := (twKer π (unipRad k e) 1).mkQ.restrict fun v hv => mem_fixed.2 fun g hg =>
    congrArg Submodule.Quotient.mk (mem_fixed.1 hv _ (jLevi_le_proRad e ⟨g, hg, rfl⟩))
  isIntertwining' x := by
    obtain ⟨g, rfl⟩ := redLevi_surjective x
    refine LinearMap.ext fun v => Subtype.ext ?_
    refine Eq.trans ?_ (leviLevelZero_apply (jacU e π) g _).symm
    exact congrArg Submodule.Quotient.mk (parahoricInv_redLevi e π g v)
@[simp] theorem toJacquet_apply (e : (Σ a, m a) ≃ n) (π : Representation ℂ (GL n k) V) (v : fixed π (proRad k e)) :
    (toJacquet e π v : Jacquet π (unipRad k e)) = Submodule.Quotient.mk (v : V) := rfl
theorem detChar_of_mem_KO {ν : kˣ →* ℂˣ} (hν : IsUnram ν) {g : GL n k} (hg : g ∈ KO k n) : detChar n ν g = 1 :=
  hν _ (StepData.valuation_det_of_mem_KO hg)
section Two
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
def parahoricInv₂ (e : a ⊕ b ≃ n) (π : Representation ℂ (GL n k) V) :
    Representation ℂ (GL a 𝓀[k] × GL b 𝓀[k]) (fixed π (proRad k (two e))) :=
  (parahoricInv (two e) π).comp (leviTwo 𝓀[k] a b).toMonoidHom
variable (k a b) in

def redProd : (KO k a).prod (KO k b) →* GL a 𝓀[k] × GL b 𝓀[k] :=
  ((redK k a).prodMap (redK k b)).comp ((KO k a).prodEquiv (KO k b)).toMonoidHom
theorem redProd_surjective : Function.Surjective (redProd k a b) := fun x => by
  obtain ⟨g, hg⟩ := redK_surjective x.1
  obtain ⟨h, hh⟩ := redK_surjective x.2
  exact ⟨⟨(g, h), g.2, h.2⟩, Prod.ext hg hh⟩
def prodLevelZero (τ : Representation ℂ (GL a k × GL b k) W) :
    Representation ℂ (GL a 𝓀[k] × GL b 𝓀[k]) (fixed τ ((KOne k a).prod (KOne k b))) :=
  levelRep τ (P := (KO k a).prod (KO k b))
    (fun g hg => Subgroup.mem_normalizer_iff.2 fun u => and_congr
      (Subgroup.mem_normalizer_iff.1 (KO_le_normalizer hg.1) u.1)
      (Subgroup.mem_normalizer_iff.1 (KO_le_normalizer hg.2) u.2))
    (redProd k a b) redProd_surjective fun g hg =>
      ⟨(redK_eq_one_iff ⟨g.1.1, g.2.1⟩).1 (congrArg Prod.fst hg), (redK_eq_one_iff ⟨g.1.2, g.2.2⟩).1 (congrArg Prod.snd hg)⟩
@[simp] theorem prodLevelZero_apply (τ : Representation ℂ (GL a k × GL b k) W) (g : (KO k a).prod (KO k b))
    (v : fixed τ ((KOne k a).prod (KOne k b))) : (prodLevelZero τ (redProd k a b g) v : W) = τ g v :=
  levelRep_apply _ _ _ _ _ g v
@[simp] theorem parahoricInv₂_apply (e : a ⊕ b ≃ n) (π : Representation ℂ (GL n k) V) (g : (KO k a).prod (KO k b))
    (v : fixed π (proRad k (two e))) : (parahoricInv₂ e π (redProd k a b g) v : V) = π (emb₂ k e g) v := by
  have hg : leviTwo k a b g ∈ leviK k (Two a b) := by
    rintro (_ | _) -
    exacts [g.2.1, g.2.2]
  have h : leviTwo 𝓀[k] a b (redProd k a b g) = redLevi k _ ⟨_, hg⟩ := by
    funext x; cases x <;> rfl
  show (parahoricInv (two e) π (leviTwo 𝓀[k] a b (redProd k a b g)) v : V) = _
  rw [h, parahoricInv_redLevi]; rfl
def toJacquet₂ (e : a ⊕ b ≃ n) (π : Representation ℂ (GL n k) V) :
    (parahoricInv₂ e π).IntertwiningMap (prodLevelZero (jacU₂ e π)) where
  toLinearMap := (twKer π (unipRad k (two e)) 1).mkQ.restrict fun v hv => mem_fixed.2 fun g hg =>
    congrArg Submodule.Quotient.mk (mem_fixed.1 hv _ (jLevi_le_proRad (two e) ⟨leviTwo k a b g, by
      rintro (_ | _) -
      exacts [hg.1, hg.2], rfl⟩))
  isIntertwining' x := by
    obtain ⟨g, rfl⟩ := redProd_surjective x
    refine LinearMap.ext fun v => Subtype.ext ?_
    refine Eq.trans ?_ (prodLevelZero_apply (jacU₂ e π) g _).symm
    exact congrArg Submodule.Quotient.mk (parahoricInv₂_apply e π g v)
@[simp] theorem toJacquet₂_apply (e : a ⊕ b ≃ n) (π : Representation ℂ (GL n k) V) (v : fixed π (proRad k (two e))) :
    (toJacquet₂ e π v : Jacquet π (unipRad k (two e))) = Submodule.Quotient.mk (v : V) := rfl
end Two
section Finite
variable {R : Type} [Field R] {N h : ℕ} {d : Fin h → ℕ}
theorem unipRad_eq_of_le (e : (Σ a, m a) ≃ Fin N) {c : Fin N → ℕ} (hc : ∀ i j, c j ≤ c i ↔ blk e j ≤ blk e i) :
    unipRad R e = FiniteGL.unipRadical R c := by
  ext g
  rw [mem_unipRad, FiniteGL.mem_unipRadical, mem_parab_iff]
  simp only [hc, Matrix.sub_apply, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩ i j hij
    obtain ⟨⟨a, i⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨b, j⟩, rfl⟩ := e.surjective j
    simp only [blk_apply] at hij
    rcases hij.eq_or_lt with rfl | h
    · rw [h2]; simp [Matrix.one_apply]
    · rw [h1 a b i j h, Matrix.one_apply_ne fun e' => h.ne' (congrArg Sigma.fst (e.injective e'))]
  · intro hg
    refine ⟨fun a b i j h => ?_, fun a i j => ?_⟩
    · rw [hg _ _ (by simpa using h.le), Matrix.one_apply_ne fun e' => h.ne' (congrArg Sigma.fst (e.injective e'))]
    · rw [hg _ _ (by simp)]; simp [Matrix.one_apply]
theorem unipRad_eq_unipRadical (e : (Σ a, Fin (d a)) ≃ Fin N) :
    unipRad R e = FiniteGL.unipRadical R (Parabolic.blockOf e) := unipRad_eq_of_le e fun _ _ => Iff.rfl
theorem unipRad_two_eq {r t : ℕ} (hN : r + t = N) :
    unipRad R (two (stdSum hN)) = FiniteGL.unipRadical R (FiniteGL.twoBlocks N r) := by
  refine unipRad_eq_of_le _ fun i j => ?_
  obtain ⟨⟨_ | _, i⟩, rfl⟩ := (two (stdSum hN)).surjective i <;>
    obtain ⟨⟨_ | _, j⟩, rfl⟩ := (two (stdSum hN)).surjective j <;>
    simp only [blk_apply] <;> simp [FiniteGL.twoBlocks]
theorem coe_leviEquiv_symm (e : (Σ a, Fin (d a)) ≃ Fin N) (x : Levi R fun a => Fin (d a)) :
    ((Parabolic.leviEquiv e).symm x : GL (Fin N) R) = leviEmb R e x := by
  obtain ⟨g, rfl⟩ := (Parabolic.leviEquiv e).surjective x
  rw [MulEquiv.symm_apply_apply]
  ext i j
  obtain ⟨⟨a, i⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨b, j⟩, rfl⟩ := e.surjective j
  by_cases h : a = b
  · subst h; rw [leviEmb_apply_same]; rfl
  · rw [leviEmb_apply_ne R e _ h]
    exact g.2 _ _ (by simpa [Fin.val_inj] using h)
theorem coe_leviTwo_symm {r t : ℕ} (hN : r + t = N) {c : Fin N → ℕ} (hc : Parabolic.IsTwoBlock r c)
    (x : GL (Fin r) R × GL (Fin t) R) :
    ((Parabolic.leviTwo hN hc).symm x : GL (Fin N) R) = emb₂ R (stdSum hN) x :=
  Units.ext (val_emb₂ R (stdSum hN) x).symm
def finInd (e : (Σ a, Fin (d a)) ≃ Fin N) (σ : Representation ℂ (Levi R fun a => Fin (d a)) W) :=
  Parabolic.hcInd (Parabolic.blockOf e) (σ.comp (Parabolic.leviEquiv e).toMonoidHom)
def finRes (e : (Σ a, Fin (d a)) ≃ Fin N) (κ : Representation ℂ (GL (Fin N) R) V) :
    Representation ℂ (Levi R fun a => Fin (d a)) (fixed κ (FiniteGL.unipRadical R (Parabolic.blockOf e))) :=
  (Parabolic.hcRes (Parabolic.blockOf e) κ).comp (Parabolic.leviEquiv e).symm.toMonoidHom
def fixedLevelPre (π : Representation ℂ (GL n k) V) {U U' : Subgroup (GL n 𝓀[k])} (hU : U = U') :
    fixed π (levelPre U) ≃ₗ[ℂ] fixed (levelZero π) U' where
  toFun v := ⟨⟨v, mem_fixed.2 fun g hg => mem_fixed.1 v.2 g (KOne_le_levelPre U hg)⟩, mem_fixed.2 fun x hx => by
    obtain ⟨g, rfl⟩ := redK_surjective x
    exact Subtype.ext ((levelZero_apply π g _).trans (mem_fixed.1 v.2 _ ((coe_mem_levelPre g).2 (hU ▸ hx))))⟩
  invFun w := ⟨w.1, mem_fixed.2 fun g hg => by
    obtain ⟨h, hg⟩ := mem_levelPre.1 hg
    exact (levelZero_apply π ⟨g, h⟩ w.1).symm.trans (congrArg Subtype.val (mem_fixed.1 w.2 _ (hU ▸ hg)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
def parahoricInvEquiv (e : (Σ a, Fin (d a)) ≃ Fin N) (π : Representation ℂ (GL (Fin N) k) V) :
    (parahoricInv e π).Equiv (finRes e (levelZero π)) :=
  .mk (fixedLevelPre π (unipRad_eq_unipRadical e)) fun x => by
    obtain ⟨g, rfl⟩ := redLevi_surjective x
    refine LinearMap.ext fun v => Subtype.ext (Subtype.ext ?_)
    refine (parahoricInv_redLevi e π g v).trans ?_
    show _ = (levelZero π ((Parabolic.leviEquiv e).symm (redLevi k _ g) : GL (Fin N) 𝓀[k]) _ : V)
    rw [coe_leviEquiv_symm, ← redK_leviEmb, levelZero_apply]; rfl
def parahoricInv₂Equiv {r t : ℕ} (hN : r + t = N) (π : Representation ℂ (GL (Fin N) k) V) :
    (parahoricInv₂ (stdSum hN) π).Equiv
      (Parabolic.twoRes hN (Parabolic.isTwoBlock_twoBlocks N r) (levelZero π)) :=
  .mk (fixedLevelPre π (unipRad_two_eq hN)) fun x => by
    obtain ⟨g, hg⟩ := redLevi_surjective (leviTwo 𝓀[k] _ _ x)
    refine LinearMap.ext fun v => Subtype.ext (Subtype.ext ?_)
    show (parahoricInv (two (stdSum hN)) π (leviTwo 𝓀[k] _ _ x) v : V) =
      (levelZero π ((Parabolic.leviTwo hN (Parabolic.isTwoBlock_twoBlocks N r)).symm x : GL (Fin N) 𝓀[k]) _ : V)
    rw [coe_leviTwo_symm, emb₂, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← hg, ← redK_leviEmb, levelZero_apply,
      parahoricInv_redLevi]; rfl
end Finite
variable (k) in

abbrev unitIncl : 𝒪[k]ˣ →* kˣ := Units.map (algebraMap 𝒪[k] k).toMonoidHom
variable (k) in

abbrev unitRes : 𝒪[k]ˣ →* 𝓀[k]ˣ := Units.map (IsLocalRing.residue 𝒪[k]).toMonoidHom
def IsTameLift (χ' : kˣ →* ℂˣ) (χ : 𝓀[k]ˣ →* ℂˣ) : Prop := ∀ u : 𝒪[k]ˣ, χ' (unitIncl k u) = χ (unitRes k u)
theorem IsTameLift.detChar_eq {χ' : kˣ →* ℂˣ} {χ : 𝓀[k]ˣ →* ℂˣ} (h : IsTameLift χ' χ) (g : KO k n) :
    detChar n χ' g = detChar n χ (redK k n g) := by
  obtain ⟨u, rfl⟩ := (toKO k n).surjective g
  simp only [redK, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, detChar_apply]
  convert h (GeneralLinearGroup.det u) using 2
  · exact Units.ext ((algebraMap 𝒪[k] k).map_det u.val).symm
  · exact Units.ext ((IsLocalRing.residue 𝒪[k]).map_det u.val).symm
variable (k n) in

def zkHom : kˣ × KO k n →* GL n k :=
  (GeneralLinearGroup.scalar n).noncommCoprod (KO k n).subtype fun z g => GeneralLinearGroup.scalar_commute z (g : GL n k)
variable (k n) in

def ZK : Subgroup (GL n k) := (zkHom k n).range
theorem mem_ZK {g : GL n k} : g ∈ ZK k n ↔ ∃ z : kˣ, ∃ x ∈ KO k n, GeneralLinearGroup.scalar n z * x = g :=
  ⟨fun ⟨y, h⟩ => ⟨y.1, y.2, y.2.2, h⟩, fun ⟨z, x, hx, h⟩ => ⟨(z, ⟨x, hx⟩), h⟩⟩
theorem KO_le_ZK : KO k n ≤ ZK k n := fun g hg => mem_ZK.2 ⟨1, g, hg, by simp⟩
theorem scalar_mem_ZK (z : kˣ) : GeneralLinearGroup.scalar n z ∈ ZK k n := mem_ZK.2 ⟨z, 1, one_mem _, mul_one _⟩
def ExtendsCentral (ω : kˣ →* ℂˣ) (ρ : Representation ℂ (GL n 𝓀[k]) W) : Prop :=
  ∀ (z : kˣ) (h : GeneralLinearGroup.scalar n z ∈ KO k n) (w : W), ρ (redK k n ⟨_, h⟩) w = (ω z : ℂ) • w
theorem scalar_mem_KO (u : 𝒪[k]ˣ) : GeneralLinearGroup.scalar n (unitIncl k u) ∈ KO k n :=
  ⟨GeneralLinearGroup.scalar n u, by
    ext i j
    show algebraMap 𝒪[k] k (Matrix.scalar n (u : 𝒪[k]) i j) = Matrix.scalar n ((u : 𝒪[k]) : k) i j
    by_cases h : i = j
    · simp only [h, Matrix.scalar_apply, diagonal_apply_eq]; rfl
    · simp [h]⟩
def extZK (ρ : Representation ℂ (GL n 𝓀[k]) W) (ω : kˣ →* ℂˣ) (h : ExtendsCentral ω ρ) :
    Representation ℂ (ZK k n) W :=
  descend (twist ((inflateK ρ).comp (MonoidHom.snd _ _)) (ω.comp (MonoidHom.fst _ _))) (zkHom k n).rangeRestrict
    (zkHom k n).rangeRestrict_surjective fun ⟨z, g⟩ hg => by
      have h1 : GeneralLinearGroup.scalar n z * g = 1 := congrArg Subtype.val hg
      have h2 : GeneralLinearGroup.scalar n z⁻¹ = g := by rw [map_inv]; exact inv_eq_of_mul_eq_one_right h1
      obtain ⟨g, hg'⟩ := g
      subst h2
      ext w
      show (ω z : ℂ) • ρ (redK k n ⟨_, hg'⟩) w = w
      rw [h, smul_smul]; simp
theorem extZK_apply (ρ : Representation ℂ (GL n 𝓀[k]) W) (ω : kˣ →* ℂˣ) (h : ExtendsCentral ω ρ) (z : kˣ) (g : KO k n)
    (x : ZK k n) (hx : GeneralLinearGroup.scalar n z * g = x) (w : W) :
    extZK ρ ω h x w = (ω z : ℂ) • ρ (redK k n g) w := by
  obtain rfl : (zkHom k n).rangeRestrict (z, g) = x := Subtype.ext hx
  exact LinearMap.congr_fun (descend_apply _ (zkHom k n).rangeRestrict _ _ (z, g)) w
@[simp] theorem extZK_KO (ρ : Representation ℂ (GL n 𝓀[k]) W) (ω : kˣ →* ℂˣ) (h : ExtendsCentral ω ρ) (g : KO k n)
    (w : W) : extZK ρ ω h ⟨g, KO_le_ZK g.2⟩ w = ρ (redK k n g) w := by
  rw [extZK_apply ρ ω h 1 g _ (by simp)]; simp
@[simp] theorem extZK_scalar (ρ : Representation ℂ (GL n 𝓀[k]) W) (ω : kˣ →* ℂˣ) (h : ExtendsCentral ω ρ) (z : kˣ)
    (w : W) : extZK ρ ω h ⟨_, scalar_mem_ZK z⟩ w = (ω z : ℂ) • w := by
  rw [extZK_apply ρ ω h z 1 _ (by simp)]; simp
def DepthZeroSp (ρ : Representation ℂ (GL n 𝓀[k]) W) (ω : kˣ →* ℂˣ) (h : ExtendsCentral ω ρ) : Type :=
  cIndSpace (ZK k n) (extZK ρ ω h)
instance (ρ : Representation ℂ (GL n 𝓀[k]) W) (ω : kˣ →* ℂˣ) (h : ExtendsCentral ω ρ) :
    AddCommGroup (DepthZeroSp ρ ω h) := inferInstanceAs (AddCommGroup (cIndSpace (ZK k n) (extZK ρ ω h)))
instance (ρ : Representation ℂ (GL n 𝓀[k]) W) (ω : kˣ →* ℂˣ) (h : ExtendsCentral ω ρ) :
    Module ℂ (DepthZeroSp ρ ω h) := inferInstanceAs (Module ℂ (cIndSpace (ZK k n) (extZK ρ ω h)))
def depthZero (ρ : Representation ℂ (GL n 𝓀[k]) W) (ω : kˣ →* ℂˣ) (h : ExtendsCentral ω ρ) :
    Representation ℂ (GL n k) (DepthZeroSp ρ ω h) :=
  cInd (ZK k n) (extZK ρ ω h)
@[simp] theorem depthZero_apply (ρ : Representation ℂ (GL n 𝓀[k]) W) (ω : kˣ →* ℂˣ) (h : ExtendsCentral ω ρ)
    (g x : GL n k) (f : DepthZeroSp ρ ω h) : (depthZero ρ ω h g f).1.1.1 x = f.1.1.1 (x * g) := rfl
open Classical in

def canonFun (ρ : Representation ℂ (GL n 𝓀[k]) W) (ω : kˣ →* ℂˣ) (h : ExtendsCentral ω ρ) (w : W) (g : GL n k) : W :=
  if hg : g ∈ ZK k n then extZK ρ ω h ⟨g, hg⟩ w else 0
theorem canonFun_mul (ρ : Representation ℂ (GL n 𝓀[k]) W) (ω : kˣ →* ℂˣ) (h : ExtendsCentral ω ρ) (w : W)
    (g : GL n k) (x : ZK k n) : canonFun ρ ω h w (g * x) = canonFun ρ ω h (extZK ρ ω h x w) g := by
  unfold canonFun
  by_cases hg : g ∈ ZK k n
  · rw [dif_pos hg, dif_pos (mul_mem hg x.2), ← Module.End.mul_apply, ← map_mul]; rfl
  · rw [dif_neg hg, dif_neg fun h' => hg ((Subgroup.mul_mem_cancel_right _ x.2).1 h')]
def canon (ρ : Representation ℂ (GL n 𝓀[k]) W) (ω : kˣ →* ℂˣ) (h : ExtendsCentral ω ρ) :
    (extZK ρ ω h).IntertwiningMap ((depthZero ρ ω h).comp (ZK k n).subtype) where
  toFun w := ⟨⟨⟨canonFun ρ ω h w, fun x g => by
      unfold canonFun
      by_cases hg : g ∈ ZK k n
      · rw [dif_pos hg, dif_pos (mul_mem x.2 hg), ← Module.End.mul_apply, ← map_mul]; rfl
      · rw [dif_neg hg, dif_neg fun h' => hg ((Subgroup.mul_mem_cancel_left _ x.2).1 h'), map_zero]⟩,
    mem_smoothPart_of_nhds (Filter.mem_of_superset (StepData.isOpen_KOne.mem_nhds (one_mem _)) fun u hu => by
      refine Subtype.ext (funext fun g => ?_)
      have h1 := StepData.KOne_le_KO hu
      refine (canonFun_mul ρ ω h w g ⟨u, KO_le_ZK h1⟩).trans ?_
      rw [extZK_KO ρ ω h ⟨u, h1⟩, (redK_eq_one_iff ⟨u, h1⟩).2 hu, map_one]; rfl)⟩,
    {1}, isCompact_singleton, fun g hg => ⟨g, by_contra fun h' => hg (dif_neg h'), 1, rfl, (mul_one g).symm⟩⟩
  map_add' v w := Subtype.ext (Subtype.ext (Subtype.ext (funext fun g => by
    show canonFun ρ ω h (v + w) g = canonFun ρ ω h v g + canonFun ρ ω h w g
    unfold canonFun; split_ifs <;> simp)))
  map_smul' c w := Subtype.ext (Subtype.ext (Subtype.ext (funext fun g => by
    show canonFun ρ ω h (c • w) g = c • canonFun ρ ω h w g
    unfold canonFun; split_ifs <;> simp)))
  isIntertwining' x := LinearMap.ext fun w => Subtype.ext (Subtype.ext (Subtype.ext (funext fun g =>
    (canonFun_mul ρ ω h w g x).symm)))
def conjK (ρ : Representation ℂ (GL n 𝓀[k]) W) (g : GL n k) :
    Representation ℂ ↥(KO k n ⊓ (KO k n).comap (MulAut.conj g⁻¹).toMonoidHom) W :=
  (inflateK ρ).comp (((MulAut.conj g⁻¹).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun x => x.2.2)
def resK (ρ : Representation ℂ (GL n 𝓀[k]) W) (g : GL n k) :
    Representation ℂ ↥(KO k n ⊓ (KO k n).comap (MulAut.conj g⁻¹).toMonoidHom) W :=
  (inflateK ρ).comp (Subgroup.inclusion inf_le_left)
def InertEquiv (π : Representation ℂ (GL n k) V) (σ : Representation ℂ (GL n k) W) : Prop :=
  ∃ ν : kˣ →* ℂˣ, IsUnram ν ∧ Nonempty (σ.Equiv (twist π (detChar n ν)))
theorem isUnram_mul {ν μ : kˣ →* ℂˣ} (h : IsUnram ν) (h' : IsUnram μ) : IsUnram (ν * μ) := fun x hx => by
  rw [MonoidHom.mul_apply, h x hx, h' x hx, one_mul]
theorem isUnram_inv {ν : kˣ →* ℂˣ} (h : IsUnram ν) : IsUnram ν⁻¹ := fun x hx => by
  rw [MonoidHom.inv_apply, h x hx, inv_one]
theorem InertEquiv.symm {π : Representation ℂ (GL n k) V} {σ : Representation ℂ (GL n k) W} (h : InertEquiv π σ) :
    InertEquiv σ π := by
  obtain ⟨ν, hν, ⟨e⟩⟩ := h
  refine ⟨ν⁻¹, isUnram_inv hν, ⟨?_⟩⟩
  have e' := twistEquiv e (detChar n ν⁻¹)
  rw [twist_twist, show detChar n ν⁻¹ * detChar n ν = 1 from MonoidHom.ext fun g => by simp, twist_one] at e'
  exact e'.symm
theorem InertEquiv.trans {X : Type} [AddCommGroup X] [Module ℂ X] {π : Representation ℂ (GL n k) V}
    {σ : Representation ℂ (GL n k) W} {τ : Representation ℂ (GL n k) X} (h : InertEquiv π σ) (h' : InertEquiv σ τ) :
    InertEquiv π τ := by
  obtain ⟨ν, hν, ⟨e⟩⟩ := h
  obtain ⟨μ, hμ, ⟨f⟩⟩ := h'
  have e' := twistEquiv e (detChar n μ)
  rw [twist_twist] at e'
  exact ⟨μ * ν, isUnram_mul hμ hν, ⟨f.trans e'⟩⟩
def levelZeroTwist (π : Representation ℂ (GL n k) V) {ν : kˣ →* ℂˣ} (hν : IsUnram ν) :
    (levelZero (twist π (detChar n ν))).Equiv (levelZero π) :=
  .mk (LinearEquiv.ofEq _ _ (Submodule.ext fun v => by
      simp only [mem_fixed]
      exact forall₂_congr fun u hu => by rw [twist_apply, detChar_of_mem_KO hν (StepData.KOne_le_KO hu)]; simp))
    fun x => by
      obtain ⟨g, rfl⟩ := redK_surjective x
      refine LinearMap.ext fun v => Subtype.ext ((levelZero_apply _ g v).trans ((levelZero_apply π g _).trans ?_).symm)
      rw [twist_apply, detChar_of_mem_KO hν g.2]; simp
example {χ' : kˣ →* ℂˣ} {χ : 𝓀[k]ˣ →* ℂˣ} (h : IsTameLift χ' χ) :
    ExtendsCentral (χ' ^ Fintype.card n) (detRep n χ) := fun z hz w => by
  show ofChar _ _ _ = _
  have : GeneralLinearGroup.det (GeneralLinearGroup.scalar n z) = z ^ Fintype.card n := by
    ext; simp [GeneralLinearGroup.scalar]
  rw [ofChar_apply, ← h.detChar_eq, detChar_apply, this]
  simp
end GlobalTheory.LocGL


