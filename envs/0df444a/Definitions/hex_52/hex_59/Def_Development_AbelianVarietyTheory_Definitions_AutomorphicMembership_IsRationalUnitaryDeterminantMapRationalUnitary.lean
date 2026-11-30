-- Prove2me | Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:01:05.673784+00:00
-- url     : https://prove2.me/theorems/5259d117-1154-593c-9c9a-65412f7867d9
-- title:
--   Is Rational Unitary Determinant Map Rational Unitary
-- statement:
--   Definitions and structural lemmas for Is Rational Unitary Determinant Map Rational Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsRationalUnitaryDeterminantMapRationalUnitary.lean

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_87.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdUnifMulUnitIdl
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Theorems.hex_54.hex_88.Thm_Formalism_BasicNotions_bridge_star_holds
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e3.hex_b2.Thm_GlobalTheory_Mem_Chr_IdlFact_finite_valAt_ne_one
import Theorems.hex_49.hex_04.Thm_GlobalTheory_Mem_Chr_conjPl_iff_mem
import Theorems.hex_61.hex_8b.Thm_GlobalTheory_Mem_Chr_existsUnique_conjPl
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
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
namespace GlobalTheory.Mem.Col2
variable {R : Ranks} (H : Formalism.BasicNotions.Host R) (SQ : Finset (HeightOneSpectrum (𝓞 H.E)))
def AtQ (v : HeightOneSpectrum (𝓞 H.E)) : Prop := v ∈ SQ ∨ ∃ w ∈ SQ, IsConjPl H w v
def congQ : Set (Ideles H.E) :=
  {a | a ∈ unitIdl H.E ∧ (∀ k v, OverP H (H.g k) v → Valued.v ((a : AdeleRing (𝓞 H.E) H.E).2 v - 1) < 1) ∧
    ∀ v, AtQ H SQ v → Valued.v ((a : AdeleRing (𝓞 H.E) H.E).2 v - 1) < 1}
def KDq : Subgroup (Ideles H.E) :=
  Subgroup.closure (congQ H SQ ∪ {a | ∃ v k, a = locF H.F v k})
abbrev DtQ : Type := Ideles H.E ⧸ KDq H SQ
open Classical in

def tildeQ (χ : HChar H.E) : DtQ H SQ →* ℂˣ :=
  if h : KDq H SQ ≤ (χ.1.comp (finPartI H.E)).ker then QuotientGroup.lift (KDq H SQ) (χ.1.comp (finPartI H.E)) h else 1
def muTilQ (mu : Fin R.m → HChar H.E) (j : ℕ) : DtQ H SQ →* ℂˣ :=
  if h : 1 ≤ j ∧ j ≤ R.m then tildeQ H SQ (mu ⟨j - 1, by omega⟩) else 1
def UOQ : Subgroup (DtQ H SQ) := (unitIdl H.E).map (QuotientGroup.mk' (KDq H SQ))
def IsUnitaryPointsMapFinerDeterminants (f : (letI := H.cmStar; unitary H.E) →* DtQ H SQ) : Prop :=
  letI := H.cmStar
  ∀ (k : H.Eˣ) (z : unitary H.E), (z : H.E) * H.conj (k : H.E) = k → QuotientGroup.mk (diagUnits H.E k) = f z
open Classical in

def e1Q : (letI := H.cmStar; unitary H.E) →* DtQ H SQ := if h : ∃ f, IsUnitaryPointsMapFinerDeterminants H SQ f then h.choose else 1
def relDetQ (N : ℕ) (M M' : Submodule (𝓞 H.E) (Fin N → H.E)) : DtQ H SQ ⧸ UOQ H SQ :=
  QuotientGroup.mk (QuotientGroup.mk (∏ᶠ w : HeightOneSpectrum (𝓞 H.E),
    localIdele H.E w (atFin w (unif w)) ^ (ordSub w (detSub M') - ordSub w (detSub M)).toNat))
theorem congQ_subset_congG : congQ H SQ ⊆ congG H := fun _ h => ⟨h.1, h.2.1⟩
theorem mem_KDq_of_congQ {a : Ideles H.E} (h : a ∈ congQ H SQ) : a ∈ KDq H SQ :=
  Subgroup.subset_closure (Or.inl h)
theorem locF_mem_KDq (v : HeightOneSpectrum (𝓞 H.F)) (k : (H.F)ˣ) : locF H.F v k ∈ KDq H SQ :=
  Subgroup.subset_closure (Or.inr ⟨v, k, rfl⟩)
theorem KDq_le_KD : KDq H SQ ≤ KD H :=
  Subgroup.closure_mono (Set.union_subset_union_left _ (congQ_subset_congG H SQ))
theorem KD_le_sup : KD H ≤ KDq H SQ ⊔ unitIdl H.E := by
  refine (Subgroup.closure_le _).2 ?_
  rintro a (ha | ⟨v, k, rfl⟩)
  · exact Subgroup.mem_sup_right ha.1
  · exact Subgroup.mem_sup_left (locF_mem_KDq H SQ v k)
theorem KDq_sup_unitIdl : KDq H SQ ⊔ unitIdl H.E = KD H ⊔ unitIdl H.E :=
  le_antisymm (sup_le_sup_right (KDq_le_KD H SQ) _) (sup_le (KD_le_sup H SQ) le_sup_right)
theorem finite_level : {v : HeightOneSpectrum (𝓞 H.E) | (∃ k, OverP H (H.g k) v) ∨ AtQ H SQ v}.Finite := by
  have h1 : ∀ k, {v : HeightOneSpectrum (𝓞 H.E) | OverP H (H.g k) v}.Finite := fun k => by
    have h0 : Ideal.span {((H.g k : ℕ) : 𝓞 H.E)} ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact Nat.cast_ne_zero.2 (H.g_prime k).ne_zero
    refine (Ideal.finite_factors h0).subset fun v hv => ?_
    exact Ideal.dvd_span_singleton.2 hv
  have h2 : ∀ w, {v : HeightOneSpectrum (𝓞 H.E) | IsConjPl H w v}.Finite := fun w =>
    Set.Subsingleton.finite fun v hv v' hv' => (existsUnique_conjPl H.conj.toRingEquiv w).unique
      ((conjPl_iff_mem _ _ _).2 hv) ((conjPl_iff_mem _ _ _).2 hv')
  refine (((Set.finite_iUnion h1).union SQ.finite_toSet).union (SQ.finite_toSet.biUnion fun w _ => h2 w)).subset ?_
  rintro v (⟨k, hk⟩ | hv | ⟨w, hw, hc⟩)
  · exact Or.inl (Or.inl (Set.mem_iUnion.2 ⟨k, hk⟩))
  · exact Or.inl (Or.inr hv)
  · exact Or.inr (Set.mem_biUnion hw hc)
theorem mem_congQ_of_eq_one {a : Ideles H.E} (hu : a ∈ unitIdl H.E)
    (h : ∀ v, (∃ k, OverP H (H.g k) v) ∨ AtQ H SQ v → (a : AdeleRing (𝓞 H.E) H.E).2 v = 1) : a ∈ congQ H SQ :=
  ⟨hu, fun k v hv => by rw [h v (Or.inl ⟨k, hv⟩), sub_self, map_zero]; exact zero_lt_one,
    fun v hv => by rw [h v (Or.inr hv), sub_self, map_zero]; exact zero_lt_one⟩
section Components
variable {L : Type} [Field L] [NumberField L]
def compAt (w : HeightOneSpectrum (𝓞 L)) : Ideles L →* w.adicCompletion L where
  toFun a := (a : AdeleRing (𝓞 L) L).2 w
  map_one' := rfl
  map_mul' _ _ := rfl
theorem compAt_localIdele_self (v : HeightOneSpectrum (𝓞 L)) (x : (v.adicCompletion L)ˣ) :
    compAt v (localIdele L v x) = x := by
  classical
  have := Function.update_self (β := fun w : HeightOneSpectrum (𝓞 L) => w.adicCompletion L) v
    (x : v.adicCompletion L) (fun _ => 1)
  convert this
  rfl
theorem compAt_localIdele_ne {v w : HeightOneSpectrum (𝓞 L)} (hw : w ≠ v) (x : (v.adicCompletion L)ˣ) :
    compAt w (localIdele L v x) = 1 := by
  classical
  have := Function.update_of_ne (β := fun w : HeightOneSpectrum (𝓞 L) => w.adicCompletion L) hw
    (x : v.adicCompletion L) (fun _ => 1)
  convert this
  rfl
variable (F : Type) [Field F] [NumberField F] [Algebra F L]
open Classical in

theorem compAt_locF (w : HeightOneSpectrum (𝓞 L)) (v : HeightOneSpectrum (𝓞 F)) (k : Fˣ) :
    compAt w (locF F v k) = if w.under (𝓞 F) = v then compAt w (diagUnits L (upF F k)) else 1 := by
  unfold locF
  rw [map_prod]
  split_ifs with h
  · rw [Finset.prod_eq_single_of_mem w (show w ∈ aboveF F v from (finite_aboveF F v).mem_toFinset.2 h)
      (fun Q _ hQ => compAt_localIdele_ne hQ.symm _), compAt_localIdele_self]
    rfl
  · refine Finset.prod_eq_one fun Q hQ => compAt_localIdele_ne ?_ _
    rintro rfl
    exact h ((finite_aboveF F v).mem_toFinset.1 hQ)
theorem exists_diag_upF_eq (k : Fˣ) {T : Set (HeightOneSpectrum (𝓞 L))} (hT : T.Finite) :
    ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (u : Ideles L), u ∈ unitIdl L ∧ (∀ w ∈ T, compAt w u = 1) ∧
      diagUnits L (upF F k) = (∏ v ∈ S, locF F v k) * u := by
  classical
  set d := diagUnits L (upF F k) with hd
  have hfin := hT.union (IdlFact.finite_valAt_ne_one d)
  set S := hfin.toFinset.image fun w => w.under (𝓞 F) with hS
  set P := ∏ v ∈ S, locF (L := L) F v k with hP
  have hc : ∀ w, compAt w P = if w.under (𝓞 F) ∈ S then compAt w d else 1 := fun w => by
    rw [hP, map_prod, Finset.prod_congr rfl fun v _ => compAt_locF F w v k, Finset.prod_ite_eq]
  have h1 : ∀ w, w.under (𝓞 F) ∈ S → compAt w (P⁻¹ * d) = 1 := fun w hw => by
    have e : compAt w d = compAt w P := by rw [hc, if_pos hw]
    rw [map_mul, e, ← map_mul, inv_mul_cancel, map_one]
  have hmem : ∀ w, w ∈ T ∪ {v | IdlFact.valAt v d ≠ 1} → w.under (𝓞 F) ∈ S := fun w hw =>
    Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hw)
  refine ⟨S, P⁻¹ * d, fun w => ?_, fun w hw => h1 w (hmem w (Or.inl hw)), (mul_inv_cancel_left _ _).symm⟩
  show Valued.v (compAt w (P⁻¹ * d)) = 1
  by_cases hw : w.under (𝓞 F) ∈ S
  · rw [h1 w hw, map_one]
  · have e : compAt w (P⁻¹ * d) = compAt w d := by
      have e' : compAt w P = 1 := by rw [hc, if_neg hw]
      rw [← one_mul (compAt w _), ← e', ← map_mul, mul_inv_cancel_left]
    rw [e]
    by_contra hne
    exact hw (hmem w (Or.inr hne))
end Components
theorem diag_upF_mem_KDq (k : (H.F)ˣ) : diagUnits H.E (upF H.F k) ∈ KDq H SQ := by
  obtain ⟨S, u, hu, h1, e⟩ := exists_diag_upF_eq (L := H.E) H.F k (finite_level H SQ)
  rw [e]
  exact mul_mem (prod_mem fun v _ => locF_mem_KDq H SQ v k) (mem_KDq_of_congQ H SQ (mem_congQ_of_eq_one H SQ hu h1))
def toDtT : DtQ H SQ →* DtT H :=
  QuotientGroup.map (KDq H SQ) (KD H) (MonoidHom.id _) (KDq_le_KD H SQ)
@[simp] theorem toDtT_mk (a : Ideles H.E) : toDtT H SQ (QuotientGroup.mk a) = QuotientGroup.mk a := rfl
theorem toDtT_surjective : Function.Surjective (toDtT H SQ) := fun x => by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨QuotientGroup.mk a, rfl⟩
theorem mk_mem_UOQ {a : Ideles H.E} : (QuotientGroup.mk a : DtQ H SQ) ∈ UOQ H SQ ↔ a ∈ KDq H SQ ⊔ unitIdl H.E := by
  rw [← QuotientGroup.comap_map_mk']
  rfl
theorem comap_UOT : (UOT H).comap (toDtT H SQ) = UOQ H SQ := by
  ext x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  rw [mk_mem_UOQ, KDq_sup_unitIdl, ← QuotientGroup.comap_map_mk']
  rfl
def toDtTMod : DtQ H SQ ⧸ UOQ H SQ →* DtT H ⧸ UOT H :=
  QuotientGroup.map (UOQ H SQ) (UOT H) (toDtT H SQ) (comap_UOT H SQ).ge
@[simp] theorem toDtTMod_mk (x : DtQ H SQ) :
    toDtTMod H SQ (QuotientGroup.mk x) = QuotientGroup.mk (toDtT H SQ x) := rfl
theorem toDtTMod_bijective : Function.Bijective (toDtTMod H SQ) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    rw [toDtTMod_mk, QuotientGroup.eq_one_iff, ← Subgroup.mem_comap, comap_UOT] at hx
    exact (QuotientGroup.eq_one_iff _).2 hx
  · obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨a, rfl⟩ := toDtT_surjective H SQ b
    exact ⟨QuotientGroup.mk a, rfl⟩
def modEquiv : DtQ H SQ ⧸ UOQ H SQ ≃* DtT H ⧸ UOT H := MulEquiv.ofBijective _ (toDtTMod_bijective H SQ)
theorem tildeQ_mk {χ : HChar H.E} (h : KDq H SQ ≤ (χ.1.comp (finPartI H.E)).ker) (a : Ideles H.E) :
    tildeQ H SQ χ (QuotientGroup.mk a) = χ.1 (finPartI H.E a) := by
  unfold tildeQ
  rw [dif_pos h]
  rfl
@[simp] theorem tildeQ_one : tildeQ H SQ 1 = 1 := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  rw [tildeQ_mk H SQ (χ := 1) fun _ _ => rfl]
  rfl
theorem exists_eq_div_conj : letI := H.cmStar
    ∀ z : unitary H.E, ∃ k : (H.E)ˣ, (z : H.E) * H.conj (k : H.E) = k := by
  letI := H.cmStar
  intro z
  have hcm : IsCMField H.E := H.isCMField_hostE
  have hc : ∀ x, IsCMField.complexConj H.E x = H.conj x := fun x => bridge_star_holds R H x
  have hz : (z : H.E) * H.conj (z : H.E) = 1 := by
    rw [← bridge_star_holds R H]
    exact z.2.2
  by_cases h : 1 + (z : H.E) = 0
  · obtain ⟨x, hx⟩ : ∃ x : H.E, H.conj x ≠ x := by
      by_contra hall
      refine IsCMField.complexConj_ne_one H.E (AlgEquiv.ext fun x => ?_)
      rw [hc]
      exact not_not.1 fun h' => hall ⟨x, h'⟩
    have hcc : H.conj (H.conj x) = x := by
      rw [← hc, ← hc]
      exact IsCMField.complexConj_apply_apply H.E x
    refine ⟨Units.mk0 (H.conj x - x) (sub_ne_zero.2 hx), ?_⟩
    rw [Units.val_mk0, map_sub, hcc]
    linear_combination (x - H.conj x) * h
  · refine ⟨Units.mk0 _ h, ?_⟩
    rw [Units.val_mk0, map_add, map_one]
    linear_combination hz
theorem mk_diag_eq {z : H.E} {k k' : (H.E)ˣ} (h : z * H.conj (k : H.E) = k) (h' : z * H.conj (k' : H.E) = k') :
    (QuotientGroup.mk (diagUnits H.E k) : DtQ H SQ) = QuotientGroup.mk (diagUnits H.E k') := by
  have hcm : IsCMField H.E := H.isCMField_hostE
  have hc : ∀ x, IsCMField.complexConj H.E x = H.conj x := fun x => bridge_star_holds R H x
  have hk : H.conj (k : H.E) ≠ 0 := (map_ne_zero _).2 k.ne_zero
  have hk0 : (k : H.E) ≠ 0 := k.ne_zero
  have hfix : IsCMField.complexConj H.E ((k⁻¹ * k' : (H.E)ˣ) : H.E) = ((k⁻¹ * k' : (H.E)ˣ) : H.E) := by
    rw [hc, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
    field_simp
    linear_combination H.conj (k : H.E) * h' - H.conj (k' : H.E) * h
  have hF : ((k⁻¹ * k' : (H.E)ˣ) : H.E) ∈ H.F := (IsCMField.complexConj_eq_self_iff H.E _).1 hfix
  have h0 : (⟨_, hF⟩ : H.F) ≠ 0 := fun e => (k⁻¹ * k').ne_zero (congrArg Subtype.val e)
  have e : upF (L := H.E) H.F (Units.mk0 _ h0) = k⁻¹ * k' := Units.ext rfl
  rw [QuotientGroup.eq, ← map_inv, ← map_mul, ← e]
  exact diag_upF_mem_KDq H SQ _
theorem exists_isUnitaryPointsMapFinerDeterminants : ∃ f, IsUnitaryPointsMapFinerDeterminants H SQ f := by
  letI := H.cmStar
  choose κ hκ using exists_eq_div_conj H
  refine ⟨MonoidHom.mk' (fun z => QuotientGroup.mk (diagUnits H.E (κ z))) fun z z' => ?_,
    fun k z hk => mk_diag_eq H SQ hk (hκ z)⟩
  rw [← QuotientGroup.mk_mul, ← map_mul]
  refine mk_diag_eq H SQ (hκ (z * z')) ?_
  rw [Units.val_mul, map_mul, Submonoid.coe_mul]
  linear_combination ((z' : H.E) * H.conj (κ z' : H.E)) * hκ z + (κ z : H.E) * hκ z'
theorem isUnitaryPointsMap_unitaryRationalPointsFiner : IsUnitaryPointsMapFinerDeterminants H SQ (e1Q H SQ) := by
  unfold e1Q
  rw [dif_pos (exists_isUnitaryPointsMapFinerDeterminants H SQ)]
  exact (exists_isUnitaryPointsMapFinerDeterminants H SQ).choose_spec
example (v : HeightOneSpectrum (𝓞 H.E)) (hv : v ∈ SQ) (x : (v.adicCompletion H.E)ˣ)
    (hx : Valued.v ((x : v.adicCompletion H.E) - 1) = 1) : localIdele H.E v x ∉ congQ H SQ := fun h => by
  have h1 : Valued.v (compAt v (localIdele H.E v x) - 1) < 1 := h.2.2 v (Or.inl hv)
  rw [compAt_localIdele_self, hx] at h1
  exact lt_irrefl _ h1
example (χ : HChar H.E) (h : KDq H SQ ≤ (χ.1.comp (finPartI H.E)).ker) : letI := H.cmStar
    ∀ (k : (H.E)ˣ) (z : unitary H.E), (z : H.E) * H.conj (k : H.E) = k →
      tildeQ H SQ χ (e1Q H SQ z) = χ.1 (finPartI H.E (diagUnits H.E k)) := by
  intro k z hk
  rw [← isUnitaryPointsMap_unitaryRationalPointsFiner H SQ k z hk, tildeQ_mk H SQ h]
example (mu : Fin R.m → HChar H.E) : muTilQ H SQ mu 0 = 1 := by
  unfold muTilQ
  rw [dif_neg (by omega)]
end GlobalTheory.Mem.Col2


