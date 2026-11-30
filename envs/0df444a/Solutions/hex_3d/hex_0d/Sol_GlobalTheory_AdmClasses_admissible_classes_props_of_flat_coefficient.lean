-- Prove2me | solution 1 for GlobalTheory.AdmClasses.admissible_classes_props_of_flat_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:57:02.289724+00:00
-- url     : https://prove2.me/submissions/6b0dc703-4a14-4a40-ae01-6841a3f79d19

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Theorems.hex_59.hex_d1.Thm_GlobalTheory_AdmClasses_ClosedClass_twist
import Theorems.hex_c0.hex_05.Thm_GlobalTheory_AdmClasses_ClosedClass_push
import Theorems.hex_87.hex_14.Thm_GlobalTheory_AdmClasses_ClosedClass_pull
import Theorems.hex_f7.hex_e2.Thm_GlobalTheory_AdmClasses_ClosedClass_add
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_AdmClasses_ClosedClass_zero
import Theorems.hex_f4.hex_5e.Thm_GlobalTheory_AdmClasses_ClosedClass_level
import Theorems.hex_0f.hex_80.Thm_GlobalTheory_AdmClasses_lTensor_twCoef
import Theorems.hex_ae.hex_82.Thm_GlobalTheory_AdmClasses_exists_coefH1_mk
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_18.Thm_GlobalTheory_AdmLoc_mk_mem_admissibleAt_iff_cocycle
import Theorems.hex_03.hex_76.Thm_GlobalTheory_AdmLoc_twist_twCoef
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


section
noncomputable section
namespace GlobalTheory.AdmClasses
open GlobalTheory.AdmLoc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
section General
variable {O G : Type} [CommRing O] [Group G]
variable {Ad : ∀ (M : Type) [AddCommGroup M] [Module O M], Representation O G M → Prop}
variable [TopologicalSpace G]
variable {M M' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
  {π : Representation O G M} {π' : Representation O G M'}
end General
section Ring
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end Ring
section Classes
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {n : ℕ} {emb : ZMod n → (K₀ →ₐ[Qp] LL)}
    {Γ : GalData G Qp LL O} {t : ℕ} {Ut : ZMod n → Multiset ℤ}
    {M : Type} [AddCommGroup M] [Module O M] {W : Representation O G M}
private theorem mem_admAt_of_mem_admAt (hcl : ClosedClass (fun (N : Type) [AddCommGroup N] [Module O N] (π : Representation O G N) =>
      Admissible PD emb Γ t Ut π))
    (hW : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X], Admissible PD emb Γ t Ut (coefRep W X))
    (hχ : ∀ a : ℕ, Admissible PD emb Γ t Ut
      (twistRep (Representation.trivial O G (O ⧸ Ideal.span {Γ.lam ^ a})) Γ.χ₁))
    (X : Type) [AddCommGroup X] [Module O X] [Finite X] {a b : ℕ}
    (ha : ∀ x : X, Γ.lam ^ a • x = 0) (hb : ∀ x : X, Γ.lam ^ b • x = 0) {c : H1 (twCoef W Γ.χ₁ X) ⊤}
    (hc : c ∈ admAt PD emb Γ t Ut W X a ha) : c ∈ admAt PD emb Γ t Ut W X b hb := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [mk_mem_admissibleAt_iff_cocycle] at hc ⊢
  have hπ : Admissible PD emb Γ t Ut (twistRep (twCoef W Γ.χ₁ X) Γ.χ₁) := by
    rw [twist_twCoef]
    exact hW X
  exact (hcl.twist Γ.χ₁).level (smul_tensor_eq_zero ha) (smul_tensor_eq_zero hb) z hπ (hχ b) hc
end Classes
open GlobalTheory.PhiGam GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
end GlobalTheory.AdmClasses
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmClasses
open GlobalTheory.AdmLoc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {n : ℕ} {emb : ZMod n → (K₀ →ₐ[Qp] LL)}
    {Γ : GalData G Qp LL O} {t : ℕ} {Ut : ZMod n → Multiset ℤ}
    {M : Type} [AddCommGroup M] [Module O M] {W : Representation O G M}
namespace GlobalTheory.AdmClasses
theorem _root_.solution [Module.Flat O M]
    (hcl : ClosedClass (fun (N : Type) [AddCommGroup N] [Module O N] (π : Representation O G N) =>
      Admissible PD emb Γ t Ut π))
    (hW : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X], Admissible PD emb Γ t Ut (coefRep W X))
    (hχ : ∀ a : ℕ, Admissible PD emb Γ t Ut
      (twistRep (Representation.trivial O G (O ⧸ Ideal.span {Γ.lam ^ a})) Γ.χ₁))
    (hnil : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X], ∃ a : ℕ, 1 ≤ a ∧ ∀ x : X, Γ.lam ^ a • x = 0)
    (X : Type) [AddCommGroup X] [Module O X] [Finite X] :
    (∃ A : Submodule O (H1 (twCoef W Γ.χ₁ X) ⊤), adm PD emb Γ t Ut W X = A) ∧
    (∀ (a : ℕ) (ha : ∀ x : X, Γ.lam ^ a • x = 0), 1 ≤ a →
      adm PD emb Γ t Ut W X = admAt PD emb Γ t Ut W X a ha) ∧
    ∀ (X' : Type) [AddCommGroup X'] [Module O X'] [Finite X'] (f : X →ₗ[O] X') (c : H1 (twCoef W Γ.χ₁ X) ⊤),
      (c ∈ adm PD emb Γ t Ut W X → coefH1 W Γ.χ₁ f c ∈ adm PD emb Γ t Ut W X') ∧
      (Function.Injective f → coefH1 W Γ.χ₁ f c ∈ adm PD emb Γ t Ut W X' → c ∈ adm PD emb Γ t Ut W X) := by
  have hT := hcl.twist Γ.χ₁
  have hπ : ∀ (Y : Type) [AddCommGroup Y] [Module O Y] [Finite Y],
      Admissible PD emb Γ t Ut (twistRep (twCoef W Γ.χ₁ Y) Γ.χ₁) := fun Y _ _ _ => by
    rw [twist_twCoef]
    exact hW Y

  have hlev : ∀ (a : ℕ) (ha : ∀ x : X, Γ.lam ^ a • x = 0), 1 ≤ a →
      adm PD emb Γ t Ut W X = admAt PD emb Γ t Ut W X a ha := fun a ha h1a =>
    Set.ext fun c => ⟨fun ⟨_, ha', _, hc⟩ => mem_admAt_of_mem_admAt hcl hW hχ X ha' ha hc,
      fun hc => ⟨a, ha, h1a, hc⟩⟩
  obtain ⟨a, h1a, ha⟩ := hnil X
  have hzero : (0 : H1 (twCoef W Γ.χ₁ X) ⊤) ∈ adm PD emb Γ t Ut W X := by
    rw [hlev a ha h1a, ← Submodule.Quotient.mk_zero, mk_mem_admissibleAt_iff_cocycle]
    exact hT.zero (smul_tensor_eq_zero ha) (hπ X) (hχ a)
  have hadd : ∀ {x y : H1 (twCoef W Γ.χ₁ X) ⊤}, x ∈ adm PD emb Γ t Ut W X → y ∈ adm PD emb Γ t Ut W X →
      x + y ∈ adm PD emb Γ t Ut W X := by
    intro x y hx hy
    rw [hlev a ha h1a] at hx hy ⊢
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨z', rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [mk_mem_admissibleAt_iff_cocycle] at hx hy
    rw [← Submodule.Quotient.mk_add, mk_mem_admissibleAt_iff_cocycle]
    exact hT.add (smul_tensor_eq_zero ha) z z' hx hy (hπ X)
  have hsmul : ∀ (r : O) {x : H1 (twCoef W Γ.χ₁ X) ⊤}, x ∈ adm PD emb Γ t Ut W X →
      r • x ∈ adm PD emb Γ t Ut W X := by
    intro r x hx
    rw [hlev a ha h1a] at hx ⊢
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [mk_mem_admissibleAt_iff_cocycle] at hx
    rw [← Submodule.Quotient.mk_smul, mk_mem_admissibleAt_iff_cocycle]
    exact hT.push (dvd_refl _) (smul_tensor_eq_zero ha) (smul_tensor_eq_zero ha) (r • LinearMap.id)
      (fun σ x => by simp) z (r • z) (fun _ => rfl) hx (hπ X)
  refine ⟨⟨{ carrier := _, add_mem' := hadd, zero_mem' := hzero, smul_mem' := hsmul }, rfl⟩, hlev, ?_⟩
  · intro X' _ _ _ f c
    obtain ⟨b, h1b, hb⟩ := hnil (X × X')
    have hbX : ∀ x : X, Γ.lam ^ b • x = 0 := fun x => by
      simpa using congrArg Prod.fst (hb (x, 0))
    have hbX' : ∀ x : X', Γ.lam ^ b • x = 0 := fun x => by
      simpa using congrArg Prod.snd (hb (0, x))
    have hlev' : adm PD emb Γ t Ut W X' = admAt PD emb Γ t Ut W X' b hbX' :=
      Set.ext fun c => ⟨fun ⟨_, ha', _, hc⟩ => mem_admAt_of_mem_admAt hcl hW hχ X' ha' hbX' hc,
        fun hc => ⟨b, hbX', h1b, hc⟩⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨z', hz'c, hz'⟩ := exists_coefH1_mk Γ.χ₁ f z
    rw [hlev b hbX h1b, hlev', hz'c, mk_mem_admissibleAt_iff_cocycle, mk_mem_admissibleAt_iff_cocycle]
    refine ⟨fun hz => hT.push (dvd_refl _) (smul_tensor_eq_zero hbX) (smul_tensor_eq_zero hbX')
      (f.lTensor M) (fun σ x => lTensor_twCoef Γ.χ₁ f σ x) z z' hz' hz (hπ X'), fun hi hz => ?_⟩
    exact hT.pull (dvd_refl _) (smul_tensor_eq_zero hbX) (smul_tensor_eq_zero hbX') (f.lTensor M)
      (fun σ x => lTensor_twCoef Γ.χ₁ f σ x) (Module.Flat.lTensor_preserves_injective_linearMap f hi)
      z z' hz' hz (hχ b)
end GlobalTheory.AdmClasses
