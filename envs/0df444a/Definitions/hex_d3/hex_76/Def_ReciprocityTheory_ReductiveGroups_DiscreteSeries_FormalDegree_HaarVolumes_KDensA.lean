-- Prove2me | Definitions.hex_d3.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensA
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensA
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T15:26:57.776147+00:00
-- url     : https://prove2.me/theorems/d376caa3-a76b-55cf-9009-10748efcc839
-- title:
--   KDens A
-- statement:
--   Definitions and structural lemmas for KDens A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/KDensA.lean

import Definitions.hex_40.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_DensOn
import Definitions.hex_8a.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_UnGrpHaarProbExists
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bd.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_continuous_toM
import Theorems.hex_ca.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_unGrp_compactSpace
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
open Finset Matrix MeasureTheory Topology
namespace ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
def kdC (ε : Fin n → Bool) : Bool → ℕ
  | true => pOf ε
  | false => qOf ε
lemma kdC_card (ε : Fin n → Bool) (s : Bool) : (univ.filter fun a => ε a = s).card = kdC ε s := by
  cases s <;> rfl
def kdE (ε : Fin n → Bool) (s : Bool) : Fin (kdC ε s) ↪o Fin n :=
  (univ.filter fun a => ε a = s).orderEmbOfFin (kdC_card ε s)
lemma ε_kdE (ε : Fin n → Bool) (s : Bool) (i : Fin (kdC ε s)) : ε (kdE ε s i) = s := by
  have h := (univ.filter fun a => ε a = s).orderEmbOfFin_mem (kdC_card ε s) i
  exact (Finset.mem_filter.1 h).2
lemma kdE_surj (ε : Fin n → Bool) (a : Fin n) : ∃ i, kdE ε (ε a) i = a := by
  have ha : a ∈ (univ.filter fun b => ε b = ε a) := by simp
  have := Finset.range_orderEmbOfFin (univ.filter fun b => ε b = ε a) (kdC_card ε (ε a))
  have hr : a ∈ Set.range ((univ.filter fun b => ε b = ε a).orderEmbOfFin (kdC_card ε (ε a))) := by
    rw [this]; exact ha
  exact hr
def kdSig (ε : Fin n → Bool) : (Σ s : Bool, Fin (kdC ε s)) ≃ Fin n :=
  Equiv.ofBijective (fun x => kdE ε x.1 x.2) (by
    constructor
    · rintro ⟨s, i⟩ ⟨s', j⟩ h
      have hs : s = s' := by
        have h1 := ε_kdE ε s i
        have h2 := ε_kdE ε s' j
        simp only at h
        rw [h] at h1
        rw [← h1, h2]
      subst hs
      simp only at h
      rw [(kdE ε s).injective h]
    · intro a
      obtain ⟨i, hi⟩ := kdE_surj ε a
      exact ⟨⟨ε a, i⟩, hi⟩)
lemma kdSig_apply (ε : Fin n → Bool) (s : Bool) (i : Fin (kdC ε s)) : kdSig ε ⟨s, i⟩ = kdE ε s i := rfl
def kdD (ε : Fin n → Bool) :
    (∀ s : Bool, Matrix (Fin (kdC ε s)) (Fin (kdC ε s)) ℂ) →+* Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ (kdSig ε)).toRingEquiv.toRingHom.comp
    (Matrix.blockDiagonal'RingHom (fun s => Fin (kdC ε s)) ℂ)
lemma kdD_apply (ε : Fin n → Bool) (v : ∀ s : Bool, Matrix (Fin (kdC ε s)) (Fin (kdC ε s)) ℂ)
    (x y : Σ s : Bool, Fin (kdC ε s)) :
    kdD ε v (kdSig ε x) (kdSig ε y) = blockDiagonal' v x y := by
  simp [kdD, Matrix.reindex_apply]
lemma continuous_kdD (ε : Fin n → Bool) : Continuous (kdD ε) := by
  show Continuous fun v : (∀ s : Bool, Matrix (Fin (kdC ε s)) (Fin (kdC ε s)) ℂ) =>
    Matrix.reindex (kdSig ε) (kdSig ε) (blockDiagonal' v)
  exact (continuous_id.matrix_blockDiagonal').matrix_reindex _ _
lemma kdD_injective (ε : Fin n → Bool) : Function.Injective (kdD ε) := by
  intro v w h
  funext s
  ext i j
  have := congrFun (congrFun h (kdSig ε ⟨s, i⟩)) (kdSig ε ⟨s, j⟩)
  rwa [kdD_apply, kdD_apply, blockDiagonal'_apply_eq, blockDiagonal'_apply_eq] at this
lemma kd_commJ_iff (ε : Fin n → Bool) (M : Matrix (Fin n) (Fin n) ℂ) :
    M * Jm ε = Jm ε * M ↔ ∀ a b, ε a ≠ ε b → M a b = 0 := by
  unfold Jm
  constructor
  · intro h a b hab
    have h1 := congrFun (congrFun h a) b
    rw [mul_diagonal, diagonal_mul] at h1
    have hne : (if ε b = true then (1 : ℂ) else -1) - (if ε a = true then 1 else -1) ≠ 0 := by
      revert hab
      cases ε a <;> cases ε b <;> norm_num
    have h2 : M a b * ((if ε b = true then (1 : ℂ) else -1) - (if ε a = true then 1 else -1)) = 0 := by
      rw [mul_sub, h1, mul_comm, sub_self]
    exact (mul_eq_zero.1 h2).resolve_right hne
  · intro h
    ext a b
    rw [mul_diagonal, diagonal_mul]
    by_cases hab : ε a = ε b
    · rw [hab, mul_comm]
    · rw [h a b hab, zero_mul, mul_zero]
lemma kdD_commJ (ε : Fin n → Bool) (v : ∀ s : Bool, Matrix (Fin (kdC ε s)) (Fin (kdC ε s)) ℂ) :
    kdD ε v * Jm ε = Jm ε * kdD ε v := by
  rw [kd_commJ_iff]
  intro a b hab
  obtain ⟨⟨s, i⟩, rfl⟩ := (kdSig ε).surjective a
  obtain ⟨⟨s', j⟩, rfl⟩ := (kdSig ε).surjective b
  rw [kdD_apply]
  refine blockDiagonal'_apply_ne _ _ _ ?_
  rw [kdSig_apply, kdSig_apply, ε_kdE ε s i, ε_kdE ε s' j] at hab
  exact hab
def kdR (ε : Fin n → Bool) (X : Matrix (Fin n) (Fin n) ℂ) (s : Bool) :
    Matrix (Fin (kdC ε s)) (Fin (kdC ε s)) ℂ :=
  Matrix.of fun i j => X (kdE ε s i) (kdE ε s j)
lemma eq_kdD {ε : Fin n → Bool} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X * Jm ε = Jm ε * X) :
    X = kdD ε (kdR ε X) := by
  ext a b
  obtain ⟨⟨s, i⟩, rfl⟩ := (kdSig ε).surjective a
  obtain ⟨⟨s', j⟩, rfl⟩ := (kdSig ε).surjective b
  rw [kdD_apply]
  by_cases h : s = s'
  · subst h
    rw [blockDiagonal'_apply_eq]; rfl
  · rw [blockDiagonal'_apply_ne _ _ _ h]
    exact (kd_commJ_iff ε X).1 hX _ _ (by rw [kdSig_apply, kdSig_apply, ε_kdE ε s i, ε_kdE ε s' j]; exact h)
lemma kdD_conjTranspose (ε : Fin n → Bool) (v : ∀ s : Bool, Matrix (Fin (kdC ε s)) (Fin (kdC ε s)) ℂ) :
    (kdD ε v)ᴴ = kdD ε (fun s => (v s)ᴴ) := by
  ext a b
  obtain ⟨⟨s, i⟩, rfl⟩ := (kdSig ε).surjective a
  obtain ⟨⟨s', j⟩, rfl⟩ := (kdSig ε).surjective b
  rw [conjTranspose_apply, kdD_apply, kdD_apply]
  by_cases h : s = s'
  · subst h
    rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq, conjTranspose_apply]
  · rw [blockDiagonal'_apply_ne _ _ _ h, blockDiagonal'_apply_ne _ _ _ (Ne.symm h), star_zero]
lemma kdD_Kset (ε : Fin n → Bool) (v : ∀ s : Bool, Matrix (Fin (kdC ε s)) (Fin (kdC ε s)) ℂ)
    (hv : ∀ s, v s * (v s)ᴴ = 1) : kdD ε v ∈ Kset ε := by
  refine ⟨?_, kdD_commJ ε v⟩
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, kdD_conjTranspose, ← map_mul]
  have : (v * fun s => (v s)ᴴ) = 1 := funext hv
  rw [this, map_one]
lemma kd_Jm_true (k : ℕ) : Jm (fun _ : Fin k => true) = 1 := by simp [Jm]
lemma kd_un_unitary {N : ℕ} (u : UNgrp N) : toM u * (toM u)ᴴ = 1 := by
  have h : (toM u)ᴴ * Jm (fun _ : Fin N => true) * toM u = Jm (fun _ : Fin N => true) := u.2
  rw [kd_Jm_true, Matrix.mul_one] at h
  exact mul_eq_one_comm.1 h
def kdMkU {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (h : A * Aᴴ = 1) : UNgrp N :=
  ⟨⟨A, Aᴴ, h, mul_eq_one_comm.1 h⟩, by
    show Aᴴ * Jm (fun _ : Fin N => true) * A = Jm (fun _ : Fin N => true)
    rw [kd_Jm_true, Matrix.mul_one]; exact mul_eq_one_comm.1 h⟩
lemma kd_toM_inj {ε : Fin n → Bool} {g h : UJ ε} (e : toM g = toM h) : g = h := Subtype.ext (Units.ext e)
lemma kd_KG_ext {ε : Fin n → Bool} {g h : KG ε} (e : toMK g = toMK h) : g = h :=
  Subtype.ext (kd_toM_inj e)
def kdMkK (ε : Fin n → Bool) {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ Kset ε) : KG ε :=
  ⟨⟨⟨g, star g, Unitary.mul_star_self_of_mem hg.1, Unitary.star_mul_self_of_mem hg.1⟩, by
      show gᴴ * Jm ε * g = Jm ε
      have h1 : gᴴ * g = 1 := by
        rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem hg.1
      rw [Matrix.mul_assoc, ← hg.2, ← Matrix.mul_assoc, h1, Matrix.one_mul]⟩, hg⟩
def kdPair (ε : Fin n → Bool) (A : Matrix (Fin (pOf ε)) (Fin (pOf ε)) ℂ)
    (B : Matrix (Fin (qOf ε)) (Fin (qOf ε)) ℂ) : ∀ s : Bool, Matrix (Fin (kdC ε s)) (Fin (kdC ε s)) ℂ
  | true => A
  | false => B
lemma kdPair_mul (ε : Fin n → Bool) (A A' : Matrix (Fin (pOf ε)) (Fin (pOf ε)) ℂ)
    (B B' : Matrix (Fin (qOf ε)) (Fin (qOf ε)) ℂ) :
    kdPair ε (A * A') (B * B') = kdPair ε A B * kdPair ε A' B' := by
  funext s; cases s <;> rfl
lemma kdPair_one (ε : Fin n → Bool) : kdPair ε 1 1 = 1 := by
  funext s; cases s <;> rfl
lemma kdPsi_mem (ε : Fin n → Bool) (x : UNgrp (pOf ε) × UNgrp (qOf ε)) :
    kdD ε (kdPair ε (toM x.1) (toM x.2)) ∈ Kset ε :=
  kdD_Kset ε _ (by intro s; cases s; exacts [kd_un_unitary x.2, kd_un_unitary x.1])
def kdPsi (ε : Fin n → Bool) : UNgrp (pOf ε) × UNgrp (qOf ε) →* KG ε where
  toFun x := kdMkK ε (kdPsi_mem ε x)
  map_one' := by
    apply kd_KG_ext
    show kdD ε (kdPair ε 1 1) = 1
    rw [kdPair_one, map_one]
  map_mul' x y := by
    apply kd_KG_ext
    show kdD ε (kdPair ε (toM x.1 * toM y.1) (toM x.2 * toM y.2)) =
      kdD ε (kdPair ε (toM x.1) (toM x.2)) * kdD ε (kdPair ε (toM y.1) (toM y.2))
    rw [kdPair_mul, map_mul]
lemma toMK_kdPsi (ε : Fin n → Bool) (x : UNgrp (pOf ε) × UNgrp (qOf ε)) :
    toMK (kdPsi ε x) = kdD ε (kdPair ε (toM x.1) (toM x.2)) := rfl
lemma continuous_kdPsi (ε : Fin n → Bool) : Continuous (kdPsi ε) := by
  have hP : Continuous fun x : UNgrp (pOf ε) × UNgrp (qOf ε) => kdPair ε (toM x.1) (toM x.2) := by
    refine continuous_pi fun s => ?_
    cases s
    · exact (continuous_toM _).comp continuous_snd
    · exact (continuous_toM _).comp continuous_fst
  have hM : Continuous fun x : UNgrp (pOf ε) × UNgrp (qOf ε) => kdD ε (kdPair ε (toM x.1) (toM x.2)) :=
    (continuous_kdD ε).comp hP
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  exact Units.continuous_iff.mpr ⟨hM, continuous_star.comp hM⟩
lemma kdPsi_injective (ε : Fin n → Bool) : Function.Injective (kdPsi ε) := by
  intro x y h
  have h1 : kdPair ε (toM x.1) (toM x.2) = kdPair ε (toM y.1) (toM y.2) :=
    kdD_injective ε (by rw [← toMK_kdPsi, ← toMK_kdPsi, h])
  exact Prod.ext (kd_toM_inj (congrFun h1 true)) (kd_toM_inj (congrFun h1 false))
lemma kdPsi_surjective (ε : Fin n → Bool) : Function.Surjective (kdPsi ε) := by
  intro k
  have hk : toMK k ∈ Kset ε := k.2
  set X := toMK k with hXdef
  have hX : X = kdD ε (kdR ε X) := eq_kdD hk.2
  have hu : X * Xᴴ = 1 := by
    have := hk.1
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at this
    exact this
  have hv : (kdR ε X * fun s => (kdR ε X s)ᴴ) = 1 := by
    apply kdD_injective ε
    rw [map_mul, ← kdD_conjTranspose, ← hX, hu, map_one]
  refine ⟨(kdMkU (kdR ε X true) (congrFun hv true), kdMkU (kdR ε X false) (congrFun hv false)), ?_⟩
  apply kd_KG_ext
  rw [toMK_kdPsi]
  conv_rhs => rw [← hXdef, hX]
  congr 1
  funext s; cases s <;> rfl
def kdHomeo (ε : Fin n → Bool) : (UNgrp (pOf ε) × UNgrp (qOf ε)) ≃ₜ KG ε :=
  have := unGrp_compactSpace (pOf ε)
  have := unGrp_compactSpace (qOf ε)
  (continuous_kdPsi ε).homeoOfEquivCompactToT2 (f := Equiv.ofBijective (kdPsi ε)
    ⟨kdPsi_injective ε, kdPsi_surjective ε⟩)
end ReciprocityTheory.ChartRestriction.DS


