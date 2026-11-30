-- Prove2me | Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:46:38.304711+00:00
-- url     : https://prove2.me/theorems/4dd66bc8-5f9d-5acf-a2ab-2c4b301ca9c5
-- title:
--   Hermitian Plane Strong Approx
-- statement:
--   Definitions and structural lemmas for Hermitian Plane Strong Approx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianPlaneStrongApprox.lean

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published
open scoped TensorProduct Quaternion
namespace GlobalTheory.CompanionTheory.PlaneSA
section Places
variable (F : Type) [Field F] [NumberField F]
abbrev Pl : Type := InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F)
variable {F}
def Kp : Pl F → Type
  | .inl w => w.Completion
  | .inr v => v.adicCompletion F
instance (u : Pl F) : Field (Kp u) :=
  match u with
  | .inl w => inferInstanceAs (Field w.Completion)
  | .inr v => inferInstanceAs (Field (v.adicCompletion F))
instance (u : Pl F) : Algebra F (Kp u) :=
  match u with
  | .inl w => inferInstanceAs (Algebra F w.Completion)
  | .inr v => inferInstanceAs (Algebra F (v.adicCompletion F))
instance (u : Pl F) : TopologicalSpace (Kp u) :=
  match u with
  | .inl w => inferInstanceAs (TopologicalSpace w.Completion)
  | .inr v => inferInstanceAs (TopologicalSpace (v.adicCompletion F))
def proj : (u : Pl F) → AF F →ₐ[F] Kp u
  | .inl w => (Pi.evalAlgHom F (fun w : InfinitePlace F => w.Completion) w).comp (fstA F)
  | .inr v => (evalV F v).comp (sndA F)
open Classical in

def inc : (u : Pl F) → Kp u → AF F
  | .inl w => fun y => pairA F (Pi.single w y) 0
  | .inr v => fun y => pairA F 0 (singleV F v y)
instance (u : Pl F) : IsTopologicalRing (Kp u) :=
  match u with
  | .inl w => inferInstanceAs (IsTopologicalRing w.Completion)
  | .inr v => inferInstanceAs (IsTopologicalRing (v.adicCompletion F))
instance (u : Pl F) : T2Space (Kp u) :=
  match u with
  | .inl w => inferInstanceAs (T2Space w.Completion)
  | .inr v => inferInstanceAs (T2Space (v.adicCompletion F))
instance (u : Pl F) : IsTopologicalDivisionRing (Kp u) :=
  match u with
  | .inl w => inferInstanceAs (IsTopologicalDivisionRing w.Completion)
  | .inr v => inferInstanceAs (IsTopologicalDivisionRing (v.adicCompletion F))
end Places
section Quat
variable {F : Type} [Field F]
abbrev Q (d β : F) (R : Type) [CommRing R] [Algebra F R] : Type :=
  ℍ[R, algebraMap F R d, 0, algebraMap F R β]
variable {d β : F} {R : Type} [CommRing R] [Algebra F R]
def qn (x : Q d β R) : R :=
  x.re ^ 2 - algebraMap F R d * x.imI ^ 2 - algebraMap F R β * x.imJ ^ 2 +
    algebraMap F R d * algebraMap F R β * x.imK ^ 2
def qtr (x : Q d β R) : R := 2 * x.re
def qmap {R' : Type} [CommRing R'] [Algebra F R'] (f : R →ₐ[F] R') : Q d β R →+* Q d β R' where
  toFun x := ⟨f x.re, f x.imI, f x.imJ, f x.imK⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
def rat : Q d β F →+* Q d β R := qmap (Algebra.ofId F R)
section Top
variable [TopologicalSpace R]
instance qTop : TopologicalSpace (Q d β R) :=
  TopologicalSpace.induced (QuaternionAlgebra.equivProd _ _ _) inferInstance
def qHomeo : Q d β R ≃ₜ R × R × R × R :=
  (QuaternionAlgebra.equivProd _ _ _).toHomeomorphOfIsInducing ⟨rfl⟩
theorem continuous_re : Continuous fun x : Q d β R => x.re := by
  have h := continuous_induced_dom
    (f := (QuaternionAlgebra.equivProd (algebraMap F R d) 0 (algebraMap F R β) : Q d β R → R × R × R × R))
    (t := inferInstance)
  exact h.fst
theorem continuous_imI : Continuous fun x : Q d β R => x.imI := by
  have h := continuous_induced_dom
    (f := (QuaternionAlgebra.equivProd (algebraMap F R d) 0 (algebraMap F R β) : Q d β R → R × R × R × R))
    (t := inferInstance)
  exact h.snd.fst
theorem continuous_imJ : Continuous fun x : Q d β R => x.imJ := by
  have h := continuous_induced_dom
    (f := (QuaternionAlgebra.equivProd (algebraMap F R d) 0 (algebraMap F R β) : Q d β R → R × R × R × R))
    (t := inferInstance)
  exact h.snd.snd.fst
theorem continuous_imK : Continuous fun x : Q d β R => x.imK := by
  have h := continuous_induced_dom
    (f := (QuaternionAlgebra.equivProd (algebraMap F R d) 0 (algebraMap F R β) : Q d β R → R × R × R × R))
    (t := inferInstance)
  exact h.snd.snd.snd
theorem continuous_q_iff {X : Type*} [TopologicalSpace X] {f : X → Q d β R} :
    Continuous f ↔ Continuous (fun x => (f x).re) ∧ Continuous (fun x => (f x).imI) ∧
      Continuous (fun x => (f x).imJ) ∧ Continuous (fun x => (f x).imK) := by
  constructor
  · intro hf
    exact ⟨continuous_re.comp hf, continuous_imI.comp hf, continuous_imJ.comp hf, continuous_imK.comp hf⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact continuous_induced_rng.2 (h1.prodMk (h2.prodMk (h3.prodMk h4)))
instance [IsTopologicalRing R] : IsTopologicalRing (Q d β R) where
  continuous_add := by
    rw [continuous_q_iff]
    simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · first
      | exact (continuous_re.comp continuous_fst).add (continuous_re.comp continuous_snd)
      | exact (continuous_imI.comp continuous_fst).add (continuous_imI.comp continuous_snd)
      | exact (continuous_imJ.comp continuous_fst).add (continuous_imJ.comp continuous_snd)
      | exact (continuous_imK.comp continuous_fst).add (continuous_imK.comp continuous_snd)
  continuous_mul := by
    have a1 := (continuous_re (d := d) (β := β) (R := R)).comp (continuous_fst (X := Q d β R) (Y := Q d β R))
    have a2 := (continuous_imI (d := d) (β := β) (R := R)).comp (continuous_fst (X := Q d β R) (Y := Q d β R))
    have a3 := (continuous_imJ (d := d) (β := β) (R := R)).comp (continuous_fst (X := Q d β R) (Y := Q d β R))
    have a4 := (continuous_imK (d := d) (β := β) (R := R)).comp (continuous_fst (X := Q d β R) (Y := Q d β R))
    have b1 := (continuous_re (d := d) (β := β) (R := R)).comp (continuous_snd (X := Q d β R) (Y := Q d β R))
    have b2 := (continuous_imI (d := d) (β := β) (R := R)).comp (continuous_snd (X := Q d β R) (Y := Q d β R))
    have b3 := (continuous_imJ (d := d) (β := β) (R := R)).comp (continuous_snd (X := Q d β R) (Y := Q d β R))
    have b4 := (continuous_imK (d := d) (β := β) (R := R)).comp (continuous_snd (X := Q d β R) (Y := Q d β R))
    simp only [Function.comp_def] at a1 a2 a3 a4 b1 b2 b3 b4
    rw [continuous_q_iff]
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> fun_prop
  continuous_neg := by
    rw [continuous_q_iff]
    simp only [QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg, QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg]
    exact ⟨continuous_re.neg, continuous_imI.neg, continuous_imJ.neg, continuous_imK.neg⟩
end Top
end Quat
section QuatAlg
variable {F : Type} [Field F] {d β : F} {R : Type} [CommRing R] [Algebra F R]
end QuatAlg
section Adelic
variable {F : Type} [Field F] [NumberField F] {d β : F}
def Ov (v : HeightOneSpectrum (𝓞 F)) : Set (Kp (Sum.inr v : Pl F)) :=
  (v.adicCompletionIntegers F : Set (v.adicCompletion F))
def IntQ (v : HeightOneSpectrum (𝓞 F)) (x : Q d β (Kp (Sum.inr v : Pl F))) : Prop :=
  x.re ∈ Ov v ∧ x.imI ∈ Ov v ∧ x.imJ ∈ Ov v ∧ x.imK ∈ Ov v
def SuppAt (d β : F) (T : Set (Pl F)) : Set (Q d β (AF F)) :=
  {g | qn g = 1 ∧ ∀ u, u ∉ T → qmap (proj u) g = 1}
def SAQ (d β : F) (s : Pl F) : Set (Q d β (AF F)) :=
  {x | ∃ γ : Q d β F, qn γ = 1 ∧ ∃ h ∈ SuppAt d β {s}, x = rat γ * h}
def QSA (d β : F) (s : Pl F) : Prop :=
  ∀ T : Finset (Pl F), SuppAt d β (T : Set (Pl F)) ⊆ closure (SAQ d β s)
end Adelic
section Two
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
def J2 (E : Type) [Field E] [Algebra F E] (β : F) : Matrix (Fin 2) (Fin 2) E :=
  !![1, 0; 0, -algebraMap F E β]
def HermitianPlaneStrongApprox (σ : E →ₐ[F] E) (β : F) : Prop :=
  ∀ (S₁ : Finset (InfinitePlace F)) (S₂ : Finset (HeightOneSpectrum (𝓞 F))) (ε : AF F), IsPlacesIdem S₁ S₂ ε →
    ¬ IsCompact (SUSupp σ (J2 E β) ε) →
    ∀ (T₁ : Finset (InfinitePlace F)) (T₂ : Finset (HeightOneSpectrum (𝓞 F))) (δ : AF F), IsPlacesIdem T₁ T₂ δ →
      SUSupp σ (J2 E β) δ ⊆ closure (Sa2.SASet σ (J2 E β) ε)
end Two
end GlobalTheory.CompanionTheory.PlaneSA


