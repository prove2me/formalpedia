-- Prove2me | Definitions.hex_0a.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMapEntriesHaarUnitriangularEqSmulPi
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMapEntriesHaarUnitriangularEqSmulPi
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:16:59.489451+00:00
-- url     : https://prove2.me/theorems/0a89357f-2628-558c-b0b5-06c42b7bf4a8
-- title:
--   Exists Map Entries Haar Unitriangular Eq Smul Pi
-- statement:
--   Definitions and structural lemmas for Exists Map Entries Haar Unitriangular Eq Smul Pi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMapEntriesHaarUnitriangularEqSmulPi.lean

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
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
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal
noncomputable section
namespace GlobalTheory.UnipCoord
abbrev Pos (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
variable {R : Type} [CommRing R] {n : ℕ}
def mat (x : Pos n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => if h : i < j then x ⟨(i, j), h⟩ else if i = j then 1 else 0
theorem mat_lt (x : Pos n → R) {i j : Fin n} (h : i < j) : mat x i j = x ⟨(i, j), h⟩ := by
  simp [mat, h]
theorem mat_self (x : Pos n → R) (i : Fin n) : mat x i i = 1 := by
  simp [mat]
theorem mat_gt (x : Pos n → R) {i j : Fin n} (h : j < i) : mat x i j = 0 := by
  simp [mat, not_lt.2 h.le, h.ne']
theorem det_mat (x : Pos n → R) : (mat x).det = 1 := by
  have hu : (mat x).IsUpperTriangular := fun i j h => mat_gt x h
  rw [Matrix.det_of_isUpperTriangular hu]
  simp [mat_self]
def unit (x : Pos n → R) : GL (Fin n) R :=
  ⟨mat x, (mat x).adjugate, by rw [Matrix.mul_adjugate, det_mat, one_smul],
    by rw [Matrix.adjugate_mul, det_mat, one_smul]⟩
theorem unit_mem (x : Pos n → R) : unit x ∈ GlobalTheory.SmGL.unipB R (Fin n) :=
  (GlobalTheory.SmGL.mem_unipB R).2 ⟨fun i j h => mat_gt x h, fun i => mat_self x i⟩
def ofCoords (x : Pos n → R) : GlobalTheory.SmGL.unipB R (Fin n) := ⟨unit x, unit_mem x⟩
def coords (u : GlobalTheory.SmGL.unipB R (Fin n)) : Pos n → R :=
  fun p => ((u : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) p.1.1 p.1.2
theorem val_ofCoords (x : Pos n → R) :
    (((ofCoords x : GlobalTheory.SmGL.unipB R (Fin n)) : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = mat x := rfl
theorem coords_ofCoords (x : Pos n → R) : coords (ofCoords x) = x := by
  funext p
  simp only [coords, val_ofCoords, mat_lt x p.2]
theorem mat_coords (u : GlobalTheory.SmGL.unipB R (Fin n)) :
    mat (coords u) = ((u : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by
  obtain ⟨h1, h2⟩ := (GlobalTheory.SmGL.mem_unipB R).1 u.2
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [mat_lt _ h]; rfl
  · rw [mat_self, h2]
  · rw [mat_gt _ h, h1 i j h]
theorem ofCoords_coords (u : GlobalTheory.SmGL.unipB R (Fin n)) : ofCoords (coords u) = u :=
  Subtype.ext (Units.ext (mat_coords u))
def equiv : GlobalTheory.SmGL.unipB R (Fin n) ≃ (Pos n → R) where
  toFun := coords
  invFun := ofCoords
  left_inv := ofCoords_coords
  right_inv := coords_ofCoords
end GlobalTheory.UnipCoord
namespace GlobalTheory.UnipCoord
variable {R : Type} [CommRing R] {n : ℕ} [TopologicalSpace R] [IsTopologicalRing R]
theorem continuous_mat : Continuous (mat : (Pos n → R) → Matrix (Fin n) (Fin n) R) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases h : i < j
  · simp only [mat, dif_pos h]; exact continuous_apply _
  · simp only [mat, dif_neg h]; exact continuous_const
theorem continuous_coords : Continuous (coords : GlobalTheory.SmGL.unipB R (Fin n) → Pos n → R) :=
  continuous_pi fun p => (continuous_apply _).comp ((continuous_apply _).comp
    ((Units.continuous_val (M := Matrix (Fin n) (Fin n) R)).comp continuous_subtype_val))
theorem continuous_ofCoords : Continuous (ofCoords : (Pos n → R) → GlobalTheory.SmGL.unipB R (Fin n)) := by
  have h : Continuous (fun x : Pos n → R => unit x) :=
    Units.continuous_iff.2 ⟨continuous_mat, continuous_mat.matrix_adjugate⟩
  exact h.subtype_mk _
def homeo : GlobalTheory.SmGL.unipB R (Fin n) ≃ₜ (Pos n → R) where
  toEquiv := equiv
  continuous_toFun := continuous_coords
  continuous_invFun := continuous_ofCoords
end GlobalTheory.UnipCoord
namespace GlobalTheory.UnipCoord
theorem measurePreserving_shear {R : Type} [AddGroup R] [MeasurableSpace R] [MeasurableAdd₂ R]
    {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] (μ : Measure R) [SigmaFinite μ]
    [μ.IsAddLeftInvariant] (G : ({i // ¬ p i} → R) → ({i // p i} → R)) (hG : Measurable G) :
    MeasurePreserving (fun (y : ι → R) (i : ι) => if h : p i then G (fun j => y j) ⟨i, h⟩ + y i else y i)
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => R) p
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) p
  have hsk : MeasurePreserving (fun z : ({i // ¬ p i} → R) × ({i // p i} → R) => (z.1, G z.1 + z.2))
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ))
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) :=
    (MeasurePreserving.id _).skew_product (g := fun b a => G b + a)
      ((hG.comp measurable_fst).add measurable_snd)
      (Filter.Eventually.of_forall fun b => map_add_left_eq_self _ _)
  have hψ : MeasurePreserving (fun z : ({i // p i} → R) × ({i // ¬ p i} → R) => (G z.2 + z.1, z.2))
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ))
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) :=
    (Measure.measurePreserving_swap.comp hsk).comp Measure.measurePreserving_swap
  have hc := (he.symm e).comp (hψ.comp he)
  convert hc using 1
  funext y i
  by_cases h : p i <;> simp [e, MeasurableEquiv.piEquivPiSubtypeProd, h]
end GlobalTheory.UnipCoord
namespace GlobalTheory.UnipCoord
variable {R : Type} [CommRing R] {n : ℕ}
def rowG (x : Pos n → R) (ρ : ℕ) :
    ({q : Pos n // ¬ (q.1.1 : ℕ) = ρ} → R) → ({q : Pos n // (q.1.1 : ℕ) = ρ} → R) :=
  fun b q => x q.1 + ∑ k : Fin n, if h : q.1.1.1 < k ∧ k < q.1.1.2 then
    x ⟨(q.1.1.1, k), h.1⟩ * b ⟨⟨(k, q.1.1.2), h.2⟩, by
      show ¬ (k : ℕ) = ρ
      have h1 := Fin.lt_def.1 h.1
      have h2 := q.2
      omega⟩ else 0
theorem mat_mul_apply_row (x y : Pos n → R) (a b : Fin n) (hab : a < b) :
    (mat x * mat y) a b = y ⟨(a, b), hab⟩ + x ⟨(a, b), hab⟩ +
      ∑ k : Fin n, if h : a < k ∧ k < b then x ⟨(a, k), h.1⟩ * y ⟨(k, b), h.2⟩ else 0 := by
  have key : ∀ k : Fin n, mat x a k * mat y k b = (if k = a then y ⟨(a, b), hab⟩ else 0) +
      (if k = b then x ⟨(a, b), hab⟩ else 0) +
      (if h : a < k ∧ k < b then x ⟨(a, k), h.1⟩ * y ⟨(k, b), h.2⟩ else 0) := by
    intro k
    rcases lt_trichotomy k a with h1 | rfl | h1
    · have : ¬ (a < k ∧ k < b) := fun h => (lt_asymm h1 h.1)
      simp [mat_gt x h1, h1.ne, (h1.trans hab).ne, this]
    · simp [mat_self, mat_lt y hab, hab.ne, lt_irrefl]
    · rcases lt_trichotomy k b with h2 | rfl | h2
      · simp [mat_lt x h1, mat_lt y h2, h1.ne', h2.ne, h1, h2]
      · simp [mat_lt x h1, mat_self, h1.ne', lt_irrefl]
      · have : ¬ (a < k ∧ k < b) := fun h => (lt_asymm h2 h.2)
        simp [mat_gt y h2, h1.ne', h2.ne', this]
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun k _ => key k, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp
theorem mat_mul_apply_other (x y : Pos n → R) (a b : Fin n) (hx : ∀ p : Pos n, p.1.1 = a → x p = 0) :
    (mat x * mat y) a b = mat y a b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · rw [mat_self, one_mul]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [mat_gt x h, zero_mul]
    · rw [mat_lt x h, hx _ rfl, zero_mul]
  · simp
theorem coords_mul_row (x y : Pos n → R) (ρ : ℕ) (hx : ∀ p : Pos n, ¬ (p.1.1 : ℕ) = ρ → x p = 0) :
    coords (ofCoords x * ofCoords y) = fun q =>
      if h : (q.1.1 : ℕ) = ρ then rowG x ρ (fun j => y j) ⟨q, h⟩ + y q else y q := by
  funext q
  obtain ⟨⟨a, b⟩, hab⟩ := q
  change (mat x * mat y) a b = _
  by_cases h : (a : ℕ) = ρ
  · rw [dif_pos h, mat_mul_apply_row x y a b hab]
    simp only [rowG]
    ring
  · rw [dif_neg h, mat_mul_apply_other x y a b (fun p hp => hx p (by rw [hp]; exact h)), mat_lt y hab]
end GlobalTheory.UnipCoord
namespace GlobalTheory.UnipCoord
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [MeasurableSpace R] [BorelSpace R]
  [SecondCountableTopology R] {n : ℕ} [MeasurableSpace (GL (Fin n) R)] [BorelSpace (GL (Fin n) R)]
theorem measurable_rowG (x : Pos n → R) (ρ : ℕ) : Measurable (rowG x ρ) := by
  refine measurable_pi_lambda _ fun q => ?_
  refine Measurable.const_add (Finset.measurable_sum _ fun k _ => ?_) _
  by_cases h : q.1.1.1 < k ∧ k < q.1.1.2
  · simp only [dif_pos h]
    exact (measurable_pi_apply _).const_mul _
  · simp only [dif_neg h]
    exact measurable_const
def coordMeasure (μR : Measure R) : Measure (GlobalTheory.SmGL.unipB R (Fin n)) :=
  Measure.map ofCoords (Measure.pi fun _ : Pos n => μR)
theorem measurable_ofCoords : Measurable (ofCoords : (Pos n → R) → GlobalTheory.SmGL.unipB R (Fin n)) :=
  continuous_ofCoords.measurable
theorem map_mul_row (μR : Measure R) [SigmaFinite μR] [μR.IsAddLeftInvariant] (x : Pos n → R) (ρ : ℕ)
    (hx : ∀ p : Pos n, ¬ (p.1.1 : ℕ) = ρ → x p = 0) :
    Measure.map (ofCoords x * ·) (coordMeasure (n := n) μR) = coordMeasure μR := by
  have hsh := measurePreserving_shear (fun q : Pos n => (q.1.1 : ℕ) = ρ) μR (rowG x ρ) (measurable_rowG x ρ)
  have hc : (fun y => ofCoords x * ofCoords y) = ofCoords ∘ fun (y : Pos n → R) (q : Pos n) =>
      if h : (q.1.1 : ℕ) = ρ then rowG x ρ (fun j => y j) ⟨q, h⟩ + y q else y q := by
    funext y
    rw [Function.comp_apply, ← coords_mul_row x y ρ hx, ofCoords_coords]
  rw [coordMeasure, Measure.map_map (measurable_const_mul _) measurable_ofCoords]
  change Measure.map (fun y => ofCoords x * ofCoords y) _ = _
  rw [hc, ← Measure.map_map measurable_ofCoords hsh.measurable, hsh.map_eq]
end GlobalTheory.UnipCoord
namespace GlobalTheory.UnipCoord
variable {R : Type} [CommRing R] {n : ℕ}
theorem ofCoords_eq_mul (x : Pos n → R) (ρ : ℕ) (hx : ∀ p : Pos n, (p.1.1 : ℕ) < ρ → x p = 0) :
    ofCoords x = ofCoords (fun p => if (p.1.1 : ℕ) = ρ then 0 else x p) *
      ofCoords (fun p => if (p.1.1 : ℕ) = ρ then x p else 0) := by
  apply Subtype.ext; apply Units.ext
  simp only [Subgroup.coe_mul, Units.val_mul, val_ofCoords]
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · by_cases hi : (i : ℕ) = ρ
    · rw [mat_mul_apply_other _ _ i j (fun p hp => by simp [hp, hi]), mat_lt _ hij, mat_lt _ hij]
      simp [hi]
    · rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · rw [mat_self, mul_one, mat_lt _ hij, mat_lt _ hij]; simp [hi]
      · intro k _ hk
        rcases lt_trichotomy k j with hkj | rfl | hkj
        · rw [mat_lt _ hkj]
          by_cases hk' : (k : ℕ) = ρ
          · rcases lt_trichotomy i k with hik | rfl | hik
            · rw [mat_lt _ hik]
              have : (i : ℕ) < ρ := hk' ▸ Fin.lt_def.1 hik
              rw [if_neg hi, hx ⟨(i, k), hik⟩ this, zero_mul]
            · exact absurd hk' hi
            · rw [mat_gt _ hik, zero_mul]
          · simp [hk']
        · exact absurd rfl hk
        · rw [mat_gt _ hkj, mul_zero]
      · simp
  · rw [mat_self, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [mat_self, mat_self, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [mat_gt _ h, zero_mul]
      · rw [mat_gt _ h, mul_zero]
    · simp
  · rw [mat_gt _ hij, Matrix.mul_apply]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    rcases lt_or_ge k i with h | h
    · rw [mat_gt _ h, zero_mul]
    · rw [mat_gt _ (lt_of_lt_of_le hij h), mul_zero]
variable [TopologicalSpace R] [IsTopologicalRing R] [MeasurableSpace R] [BorelSpace R]
  [SecondCountableTopology R] [MeasurableSpace (GL (Fin n) R)] [BorelSpace (GL (Fin n) R)]
theorem map_mul_ofCoords (μR : Measure R) [SigmaFinite μR] [μR.IsAddLeftInvariant] :
    ∀ m : ℕ, ∀ x : Pos n → R, (∀ p : Pos n, (p.1.1 : ℕ) + m < n → x p = 0) →
      Measure.map (ofCoords x * ·) (coordMeasure (n := n) μR) = coordMeasure μR := by
  intro m
  induction m with
  | zero =>
    intro x hx
    exact map_mul_row μR x 0 fun p _ => hx p (by simpa using p.1.1.2)
  | succ m ih =>
    intro x hx
    have hsplit := ofCoords_eq_mul x (n - (m + 1)) fun p hp => hx p (by omega)
    have ha := ih (fun p => if (p.1.1 : ℕ) = n - (m + 1) then 0 else x p) fun p hp => by
      by_cases h : (p.1.1 : ℕ) = n - (m + 1)
      · simp [h]
      · simp only [h, if_false]; exact hx p (by omega)
    have hw := map_mul_row μR (fun p => if (p.1.1 : ℕ) = n - (m + 1) then x p else 0) (n - (m + 1))
      fun p hp => by simp [hp]
    rw [hsplit]
    conv_lhs => rw [show (fun y => ofCoords (fun p => if (p.1.1 : ℕ) = n - (m + 1) then 0 else x p) *
        ofCoords (fun p => if (p.1.1 : ℕ) = n - (m + 1) then x p else 0) * y) =
      (ofCoords (fun p => if (p.1.1 : ℕ) = n - (m + 1) then 0 else x p) * ·) ∘
        (ofCoords (fun p => if (p.1.1 : ℕ) = n - (m + 1) then x p else 0) * ·) from
      funext fun y => mul_assoc _ _ _]
    rw [← Measure.map_map (measurable_const_mul _) (measurable_const_mul _), hw, ha]
instance (μR : Measure R) [SigmaFinite μR] [μR.IsAddLeftInvariant] :
    (coordMeasure (n := n) μR).IsMulLeftInvariant := by
  refine ⟨fun u => ?_⟩
  rw [← ofCoords_coords u]
  exact map_mul_ofCoords μR n _ fun p hp => by omega
instance [T2Space R] (μR : Measure R) [IsFiniteMeasureOnCompacts μR] [SigmaFinite μR] :
    IsFiniteMeasureOnCompacts (coordMeasure (n := n) μR) := by
  refine ⟨fun K hK => ?_⟩
  rw [coordMeasure, Measure.map_apply measurable_ofCoords hK.measurableSet]
  have : ofCoords ⁻¹' K = coords '' K := Set.ext fun y => ⟨fun hy => ⟨ofCoords y, hy, coords_ofCoords y⟩,
    fun ⟨u, hu, he⟩ => by rw [Set.mem_preimage, ← he, ofCoords_coords]; exact hu⟩
  rw [this]
  exact (hK.image continuous_coords).measure_lt_top
instance (μR : Measure R) [μR.IsOpenPosMeasure] [SigmaFinite μR] :
    (coordMeasure (n := n) μR).IsOpenPosMeasure :=
  continuous_ofCoords.isOpenPosMeasure_map fun u => ⟨coords u, ofCoords_coords u⟩
end GlobalTheory.UnipCoord


