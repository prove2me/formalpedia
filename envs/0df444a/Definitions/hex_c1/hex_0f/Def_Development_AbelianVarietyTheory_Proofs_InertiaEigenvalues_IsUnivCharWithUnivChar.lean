-- Prove2me | Definitions.hex_c1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnivCharWithUnivChar
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnivCharWithUnivChar
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T01:48:46.00792+00:00
-- url     : https://prove2.me/theorems/c10f2801-5cee-5b98-92ff-70183c881550
-- title:
--   Is Univ Char With Univ Char
-- statement:
--   Definitions and structural lemmas for Is Univ Char With Univ Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnivCharWithUnivChar.lean

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_1b.hex_29.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisExportOfMatrixDetBounds
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniversalAnticyclotomicCharacterLaws
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_GalChar_pair_eq
import Theorems.hex_98.hex_20.Thm_GlobalTheory_GalChar_universal_anticyclotomic_character_laws
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_16.hex_98.Thm_GlobalTheory_TwistDet_over_trans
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.TwistDet
namespace GlobalTheory.UnivChar
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
section Chosen
def IsUnivChar (Y : NExp D.R D.host D.what₂ D.LL0 N X) : Prop :=
  ∀ i Q M, Y.delU i Q M = GalChar.delU D.host X.cc (X.l i) Q M
def withUnivChar (Y : NExp D.R D.host D.what₂ D.LL0 N X) : NExp D.R D.host D.what₂ D.LL0 N X :=
  { Y with
    delU := fun i Q M => GalChar.delU D.host X.cc (X.l i) Q M
    delU_unr := fun i => (GalChar.universal_anticyclotomic_character_laws D.host X.cc (X.l i)).1
    delU_l := fun i => (GalChar.universal_anticyclotomic_character_laws D.host X.cc (X.l i)).2.1
    delU_anti := fun i => (GalChar.universal_anticyclotomic_character_laws D.host X.cc (X.l i)).2.2.1
    delU_open := fun i => (GalChar.universal_anticyclotomic_character_laws D.host X.cc (X.l i)).2.2.2.1
    delU_res := fun i => (GalChar.universal_anticyclotomic_character_laws D.host X.cc (X.l i)).2.2.2.2.1
    delU_conj := fun i => (GalChar.universal_anticyclotomic_character_laws D.host X.cc (X.l i)).2.2.2.2.2.1 }
end Chosen
section Family
variable (X) in

abbrev Fam (i : X.Tw) (M : ℕ) : Type := PlE D.host → (GE N →* Multiplicative (ZMod (X.l i ^ M)))
def admitted (H : Subgroup (GE N)) (S : Finset (PlE D.host)) (P : PlE D.host) : Prop :=
  P ∉ S ∧ IsSplitPl D.host P ∧ DecV N P ≤ H
def IsCharOfFam (Y : NExp D.R D.host D.what₂ D.LL0 N X) (H : X.Tw → ℕ → Subgroup (GE N))
    (S : X.Tw → ℕ → Finset (PlE D.host)) (d : ∀ i M, Fam X i M) : Prop :=
  ∀ i M Q, ConjCl (D := D) Q → ∀ (P : PlE D.host) (hP : P ∈ Q),
    (∃ v, Over P v ∧ admitted (H i M) (S i M) v ∧ ∃ s : ℤˣ, ∀ σ, Multiplicative.toAdd (Y.delU i Q M σ) ⟨P, hP⟩ =
      ((s : ℤ) : ZMod (X.l i ^ M)) * Multiplicative.toAdd (d i M v σ)) ∨
    ((∀ v, Over P v → ¬ admitted (H i M) (S i M) v) ∧ ∀ σ, Multiplicative.toAdd (Y.delU i Q M σ) ⟨P, hP⟩ = 0)
variable {i : X.Tw} {M : ℕ} (H : Subgroup (GE N)) (S : Finset (PlE D.host)) (d : Fam X i M)
open Classical in

def setChar (T : Set (PlE D.host)) : GE N →* Multiplicative (ZMod (X.l i ^ M)) :=
  if h : ∃ v, v ∈ T ∧ admitted H S v then d h.choose else 1
open Classical in

def famCoord (Q : Finset (PlE D.host)) (P : PlE D.host) : GE N →* Multiplicative (ZMod (X.l i ^ M)) :=
  if GalChar.pair D.host P ⊆ ↑Q then setChar H S d (GalChar.pair D.host P) else 1
def famDel (Q : Finset (PlE D.host)) : GE N →* Multiplicative (DelQM D.host (X.l i) Q M) :=
  delAll X i M fun P : ↥Q => famCoord H S d Q P.1
theorem famDel_apply (Q : Finset (PlE D.host)) (σ : GE N) (P : ↥Q) :
    Multiplicative.toAdd (famDel H S d Q σ) P = Multiplicative.toAdd (famCoord H S d Q P.1 σ) := rfl
theorem famDel_eq_one_iff (Q : Finset (PlE D.host)) (σ : GE N) :
    famDel H S d Q σ = 1 ↔ ∀ P ∈ Q, famCoord H S d Q P σ = 1 :=
  ⟨fun h P hP => Multiplicative.toAdd.injective (congrFun (congrArg Multiplicative.toAdd h) ⟨P, hP⟩),
    fun h => Multiplicative.toAdd.injective (funext fun P => congrArg Multiplicative.toAdd (h P.1 P.2))⟩
theorem famCoord_of_closed {Q : Finset (PlE D.host)} (hQ : ConjCl (D := D) Q) {P : PlE D.host} (hP : P ∈ Q) :
    famCoord H S d Q P = setChar H S d (GalChar.pair D.host P) := by
  refine if_pos ?_
  rintro v (rfl | hv)
  · exact hP
  · exact hQ P hP v hv
theorem famCoord_conj (Q : Finset (PlE D.host)) {P P' : PlE D.host} (h : IsConjPl D.host P P') :
    famCoord H S d Q P' = famCoord H S d Q P := by
  unfold famCoord
  rw [GalChar.pair_eq h]
theorem setChar_pair (P : PlE D.host) :
    (∃ v, Over P v ∧ admitted H S v ∧ setChar H S d (GalChar.pair D.host P) = d v) ∨
    ((∀ v, Over P v → ¬ admitted H S v) ∧ setChar H S d (GalChar.pair D.host P) = 1) := by
  by_cases h : ∃ v, v ∈ GalChar.pair D.host P ∧ admitted H S v
  · exact Or.inl ⟨h.choose, h.choose_spec.1, h.choose_spec.2, dif_pos h⟩
  · exact Or.inr ⟨fun v hv ha => h ⟨v, hv, ha⟩, dif_neg h⟩
variable {H S d}
theorem famCoord_laws (h : AdmFam X i M H S d) (Q : Finset (PlE D.host)) (P : PlE D.host) :
    IsOpen ((famCoord H S d Q P).ker : Set (GE N)) ∧ AntiHom X.cc (famCoord H S d Q P) ∧
    TrivAbove (famCoord H S d Q P) (X.l i) ∧
    (∀ v, v ∉ Q → ∀ A : ValuationSubring N.Om, IsPlaceOver A v → ∀ σ ∈ Ine (F := D.host.E) A,
      famCoord H S d Q P σ = 1) := by
  have triv : ∀ c : GE N →* Multiplicative (ZMod (X.l i ^ M)), c = 1 →
      IsOpen (c.ker : Set (GE N)) ∧ AntiHom X.cc c ∧ TrivAbove c (X.l i) ∧
      (∀ v, v ∉ Q → ∀ A : ValuationSubring N.Om, IsPlaceOver A v → ∀ σ ∈ Ine (F := D.host.E) A, c σ = 1) := by
    rintro _ rfl
    exact ⟨by rw [MonoidHom.ker_one]; exact isOpen_univ, fun _ _ _ => inv_one.symm, fun _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ => rfl⟩
  by_cases hs : GalChar.pair D.host P ⊆ ↑Q
  · have e : famCoord H S d Q P = setChar H S d (GalChar.pair D.host P) := if_pos hs
    rcases setChar_pair H S d P with ⟨v, hv, ha, e'⟩ | ⟨-, e'⟩
    · obtain ⟨h1, h2, h3, h4, -⟩ := h.2.2.2 v ha.1 ha.2.1 ha.2.2
      rw [e, e']
      exact ⟨h1, h2, h3, fun w hw => h4 w fun ho => hw (hs (over_trans hv ho))⟩
    · exact triv _ (e.trans e')
  · exact triv _ (if_neg hs)
end Family
section Record
variable {H : X.Tw → ℕ → Subgroup (GE N)} {S : X.Tw → ℕ → Finset (PlE D.host)} {d : ∀ i M, Fam X i M}
def withFam (Y : NExp D.R D.host D.what₂ D.LL0 N X) (h : ∀ i M, AdmFam X i M (H i M) (S i M) (d i M)) :
    NExp D.R D.host D.what₂ D.LL0 N X :=
  { Y with
    delU := fun i Q M => famDel (H i M) (S i M) (d i M) Q
    delU_unr := fun i Q M v hv A hA σ hσ =>
      (famDel_eq_one_iff _ _ _ Q σ).2 fun P _ => (famCoord_laws (h i M) Q P).2.2.2 v hv A hA σ hσ
    delU_l := fun i Q M v hv A hA σ hσ =>
      (famDel_eq_one_iff _ _ _ Q σ).2 fun P _ => (famCoord_laws (h i M) Q P).2.2.1 v hv A hA σ hσ
    delU_anti := fun i Q M g g' hg => Multiplicative.toAdd.injective (funext fun P =>
      congrArg Multiplicative.toAdd ((famCoord_laws (h i M) Q P.1).2.1 g g' hg))
    delU_open := fun i Q M => by
      have e : ((famDel (H i M) (S i M) (d i M) Q).ker : Set (GE N)) =
          ⋂ P ∈ Q, ((famCoord (H i M) (S i M) (d i M) Q P).ker : Set (GE N)) := by
        ext σ
        simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter, famDel_eq_one_iff]
      rw [e]
      exact isOpen_biInter_finset fun P _ => (famCoord_laws (h i M) Q P).1
    delU_res := fun i M Q' Q hs h1 h2 σ P hP => by
      rw [famDel_apply, famDel_apply, famCoord_of_closed _ _ _ h1 hP, famCoord_of_closed _ _ _ h2 (hs hP)]
    delU_conj := fun i Q M P hP P' hP' hc => ⟨1, fun σ => by
      rw [famDel_apply, famDel_apply]
      simp only [famCoord_conj _ _ _ Q hc, Units.val_one, Int.cast_one, one_mul]⟩ }
end Record
def withTrivial (Y : NExp D.R D.host D.what₂ D.LL0 N X) : NExp D.R D.host D.what₂ D.LL0 N X :=
  { Y with
    delU := fun _ _ _ => 1
    delU_unr := fun _ _ _ _ _ _ _ _ _ => rfl
    delU_l := fun _ _ _ _ _ _ _ _ _ => rfl
    delU_anti := fun _ _ _ _ _ _ => inv_one.symm
    delU_open := fun _ _ _ => by rw [MonoidHom.ker_one]; exact isOpen_univ
    delU_res := fun _ _ _ _ _ _ _ _ _ _ => rfl
    delU_conj := fun _ _ _ _ _ _ _ _ => ⟨1, fun _ => (mul_zero _).symm⟩ }
end GlobalTheory.UnivChar
end


