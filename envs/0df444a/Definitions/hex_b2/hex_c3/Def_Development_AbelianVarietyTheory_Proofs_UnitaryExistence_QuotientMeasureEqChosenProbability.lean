-- Prove2me | Definitions.hex_b2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_QuotientMeasureEqChosenProbability
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_QuotientMeasureEqChosenProbability
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:32:50.894913+00:00
-- url     : https://prove2.me/theorems/b2c3b561-24e4-5fbc-8086-b8a150a22188
-- title:
--   Quotient Measure Eq Chosen Probability
-- statement:
--   Definitions and structural lemmas for Quotient Measure Eq Chosen Probability, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/QuotientMeasureEqChosenProbability.lean

import Mathlib
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_38.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_AdelicQuotientMeasure
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_15.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_InfAdeleTensorBijective
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open MeasureTheory NumberField GlobalTheory.IndefiniteRowSideFullHecke.AdelicQuotientClasses
open scoped ENNReal NNReal Pointwise Classical
namespace GlobalTheory.AutQuotCompare
section First
variable {H : Type} [Group H] (Γ : Subgroup H)
abbrev ClassSpace : Type := Quotient (QuotientGroup.rightRel Γ)
abbrev classOf (g : H) : ClassSpace Γ := Quotient.mk _ g
variable [MeasurableSpace H] (P P' : Measure H × Set H → Prop)
def chosenPair : Measure H × Set H := if h : ∃ p, P p then h.choose else Classical.epsilon P'
def chosenQuot : Measure (ClassSpace Γ) :=
  ((chosenPair P P').1.restrict (chosenPair P P').2).map (classOf Γ)
def chosenProb : Measure (ClassSpace Γ) :=
  if chosenQuot Γ P P' Set.univ ≠ 0 ∧ chosenQuot Γ P P' Set.univ ≠ ⊤ then
    (chosenQuot Γ P P' Set.univ)⁻¹ • chosenQuot Γ P P' else Measure.dirac (classOf Γ 1)
theorem measurable_classOf : Measurable (classOf Γ) := fun _ hs => hs
end First
section Haar
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
end Haar
section Adelic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (G : Matrix (Fin n) (Fin n) E)
variable {G}
end Adelic
section Transport
variable {H H' : Type} [Group H] [Group H'] [TopologicalSpace H] [TopologicalSpace H']
  {Γ : Subgroup H} {Γ' : Subgroup H'} (e : H ≃ₜ* H') (he : ∀ g, e g ∈ Γ' ↔ g ∈ Γ)
include he in
theorem classOf_eq_iff (a b : H) : classOf Γ a = classOf Γ b ↔ cls Γ' (e a) = cls Γ' (e b) := by
  refine (cls_eq_iff Γ a b).trans (Iff.trans ?_ (cls_eq_iff Γ' _ _).symm)
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨e γ, (he γ).2 hγ, map_mul e _ _⟩
  · rintro ⟨γ, hγ, h⟩
    refine ⟨e.symm γ, (he _).1 (by simpa using hγ), e.injective ?_⟩
    rw [map_mul, h]; simp
def quotEquiv : ClassSpace Γ ≃ LQuot Γ' :=
  Quotient.congr e.toEquiv fun a b =>
    Quotient.eq.symm.trans ((classOf_eq_iff e he a b).trans Quotient.eq)
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace H'] [BorelSpace H']
def quotMeasurableEquiv : ClassSpace Γ ≃ᵐ LQuot Γ' where
  toEquiv := quotEquiv e he
  measurable_toFun := fun _ hs => ((measurable_cls Γ').comp e.continuous.measurable) hs
  measurable_invFun := fun _ hs => ((measurable_classOf Γ).comp e.symm.continuous.measurable) hs
end Transport
section Main
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {G : Matrix (Fin n) (Fin n) E}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H}
def IsHaarPair (Γ : Subgroup H) (p : Measure H × Set H) : Prop :=
  p.1.IsHaarMeasure ∧ IsFundamentalDomain Γ p.2 p.1
example (K : Subgroup (UFin G)) :
    (∀ g, ContinuousMulEquiv.refl (UAd G) g ∈ ratPts G ↔ g ∈ ratPts G) ∧
      ∀ p : Measure (UAd G) × Set (UAd G), IsVolDatum G K p.1 p.2 → IsHaarPair (ratPts G) p :=
  ⟨fun _ => Iff.rfl, fun _ h => ⟨h.1.2.2.1, h.2⟩⟩
end Main
section Split
open scoped Matrix
theorem mem_UJ_iff {R : Type} [CommRing R] (s : R →+* R) {n : ℕ} (J : Matrix (Fin n) (Fin n) R) (g : GL (Fin n) R) :
    g ∈ Formalism.UG.UJ s J ↔ g ∈ unitaryOf s Jᵀ := by
  change ((g : Matrix (Fin n) (Fin n) R).map s)ᵀ * J * (g : Matrix (Fin n) (Fin n) R) = J ↔
    (g : Matrix (Fin n) (Fin n) R)ᵀ * Jᵀ * (g : Matrix (Fin n) (Fin n) R).map s = Jᵀ
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]
variable {R S ι : Type} [CommRing R] [CommRing S] (Φ : R ≃+* (ι → ℂ) × S) {n : ℕ}
def compAt (w : ι) : R →+* ℂ := (Pi.evalRingHom _ w).comp ((RingHom.fst _ _).comp Φ.toRingHom)
def compLast : R →+* S := (RingHom.snd _ _).comp Φ.toRingHom
def glue (A : ι → Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin n) S) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => Φ.symm (fun w => A w i j, B i j)
theorem glue_at (A : ι → Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin n) S) (w : ι) :
    (glue Φ A B).map (compAt Φ w) = A w := by
  ext i j; simp [glue, compAt]
theorem glue_last (A : ι → Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin n) S) :
    (glue Φ A B).map (compLast Φ) = B := by
  ext i j; simp [glue, compLast]
theorem comp_ext {M N : Matrix (Fin n) (Fin n) R} (h : ∀ w, M.map (compAt Φ w) = N.map (compAt Φ w))
    (h' : M.map (compLast Φ) = N.map (compLast Φ)) : M = N := by
  ext i j
  exact Φ.injective (Prod.ext (funext fun w => congrFun (congrFun (h w) i) j) (congrFun (congrFun h' i) j))
def glueGL (a : ι → GL (Fin n) ℂ) (b : GL (Fin n) S) : GL (Fin n) R where
  val := glue Φ (fun w => (a w).val) b.val
  inv := glue Φ (fun w => (a w).inv) b.inv
  val_inv := comp_ext Φ (fun w => by rw [Matrix.map_mul, glue_at, glue_at, (a w).val_inv]; simp)
    (by rw [Matrix.map_mul, glue_last, glue_last, b.val_inv]; simp)
  inv_val := comp_ext Φ (fun w => by rw [Matrix.map_mul, glue_at, glue_at, (a w).inv_val]; simp)
    (by rw [Matrix.map_mul, glue_last, glue_last, b.inv_val]; simp)
theorem continuous_map {R R' : Type} [CommRing R] [CommRing R'] [TopologicalSpace R] [TopologicalSpace R']
    {φ : R →+* R'} (h : Continuous φ) : Continuous (Matrix.GeneralLinearGroup.map (n := Fin n) φ) :=
  Units.continuous_iff.2 ⟨Units.continuous_val.matrix_map h, Units.continuous_coe_inv.matrix_map h⟩
variable [TopologicalSpace R] [TopologicalSpace S] (hc : Continuous Φ) (hc' : Continuous Φ.symm)
  {s : R →+* R} {s' : S →+* S} (hs : ∀ w z, compAt Φ w (s z) = starRingEnd ℂ (compAt Φ w z))
  (hs' : ∀ z, compLast Φ (s z) = s' (compLast Φ z)) {J : Matrix (Fin n) (Fin n) R}
  {A : ι → Matrix (Fin n) (Fin n) ℂ} {B : Matrix (Fin n) (Fin n) S}
  (hA : ∀ w, Jᵀ.map (compAt Φ w) = A w) (hB : Jᵀ.map (compLast Φ) = B)
def splitEquiv : Formalism.UG.UJ s J ≃ₜ* (∀ w, unitaryOf (starRingEnd ℂ) (A w)) × unitaryOf s' B where
  toFun g :=
    (fun w => ⟨Matrix.GeneralLinearGroup.map (compAt Φ w) g.1,
      hA w ▸ (unitaryMap s _ _ (hs w) Jᵀ ⟨g.1, (mem_UJ_iff s J _).1 g.2⟩).2⟩,
    ⟨Matrix.GeneralLinearGroup.map (compLast Φ) g.1,
      hB ▸ (unitaryMap s _ _ hs' Jᵀ ⟨g.1, (mem_UJ_iff s J _).1 g.2⟩).2⟩)
  invFun y := ⟨glueGL Φ (fun w => (y.1 w).1) y.2.1, (mem_UJ_iff s J _).2 (by
    refine comp_ext Φ (fun w => ?_) ?_
    · have e : ∀ M : Matrix (Fin n) (Fin n) R,
          (M.map s).map (compAt Φ w) = (M.map (compAt Φ w)).map (starRingEnd ℂ) := fun M => by
        ext i j; exact hs w _
      rw [Matrix.map_mul, Matrix.map_mul, e, Matrix.transpose_map, hA]
      change ((glue Φ _ _).map _)ᵀ * _ * ((glue Φ _ _).map _).map _ = _
      rw [glue_at]
      exact (y.1 w).2
    · have e : ∀ M : Matrix (Fin n) (Fin n) R,
          (M.map s).map (compLast Φ) = (M.map (compLast Φ)).map s' := fun M => by
        ext i j; exact hs' _
      rw [Matrix.map_mul, Matrix.map_mul, e, Matrix.transpose_map, hB]
      change ((glue Φ _ _).map _)ᵀ * _ * ((glue Φ _ _).map _).map _ = _
      rw [glue_last]
      exact y.2.2)⟩
  left_inv g := Subtype.ext (Units.ext (comp_ext Φ (fun w => glue_at Φ _ _ w) (glue_last Φ _ _)))
  right_inv y := Prod.ext (funext fun w => Subtype.ext (Units.ext (glue_at Φ _ _ w)))
    (Subtype.ext (Units.ext (glue_last Φ _ _)))
  map_mul' g h := Prod.ext (funext fun w => Subtype.ext (map_mul _ g.1 h.1)) (Subtype.ext (map_mul _ g.1 h.1))
  continuous_toFun := by
    refine Continuous.prodMk (continuous_pi fun w => Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact (continuous_map ((continuous_apply w).comp (continuous_fst.comp hc))).comp continuous_subtype_val
    · exact (continuous_map (continuous_snd.comp hc)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
    · refine continuous_matrix fun i j => hc'.comp (Continuous.prodMk (continuous_pi fun w => ?_) ?_)
      · exact (Units.continuous_val.comp (continuous_subtype_val.comp
          ((continuous_apply w).comp continuous_fst))).matrix_elem i j
      · exact (Units.continuous_val.comp (continuous_subtype_val.comp continuous_snd)).matrix_elem i j
    · refine continuous_matrix fun i j => hc'.comp (Continuous.prodMk (continuous_pi fun w => ?_) ?_)
      · exact (Units.continuous_coe_inv.comp (continuous_subtype_val.comp
          ((continuous_apply w).comp continuous_fst))).matrix_elem i j
      · exact (Units.continuous_coe_inv.comp (continuous_subtype_val.comp continuous_snd)).matrix_elem i j
end Split
section Adeles
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
end Adeles
section Groups
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end Groups
section Record
open scoped Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} [IsCMField D.host.E] (V : HSp D)
omit [IsCMField D.host.E]
def PairFirst (p : Measure (GA D V) × Set (GA D V)) : Prop := IsVolPair D V p.1 p.2
def PairSecond (p : Measure (GA D V) × Set (GA D V)) : Prop :=
  ∃ P Q : D.what₂.Tau → ℕ, IsVolMeasG D V P Q p.1 ∧ IsFundamentalDomain (GQ V) p.2 p.1
end Record
end GlobalTheory.AutQuotCompare


