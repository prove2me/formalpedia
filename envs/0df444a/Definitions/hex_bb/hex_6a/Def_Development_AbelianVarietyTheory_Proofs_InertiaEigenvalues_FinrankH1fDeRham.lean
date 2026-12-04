-- Prove2me | Definitions.hex_bb.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankH1fDeRham
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankH1fDeRham
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:05:28.081031+00:00
-- url     : https://prove2.me/theorems/bb6a7b52-d5d2-5883-a9ed-f47cb215fd44
-- title:
--   Finrank H1f De Rham
-- statement:
--   Definitions and structural lemmas for Finrank H1f De Rham, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankH1fDeRham.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_f4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorFundamentalExactSequenceCrystalline
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBlochKatoCocycleOfCrysDeRhamPair
import Definitions.hex_c1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCoboundaryLift
import Definitions.hex_b5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineBoundsCrystallineDeRhamConcreteRingsStatement
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.SeqDim
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
include PD in
theorem nontrivial_B : Nontrivial B := by
  refine nontrivial_of_ne PD.t 0 ?_
  intro h
  apply PD.not_mem_filtration_two
  rw [h, map_zero]
  exact (PD.Fil 2).zero_mem
def incl : V →ₗ[LL] V ⊗[Qp] B where
  toFun v := v ⊗ₜ[Qp] (1 : B)
  map_add' a b := add_tmul a b 1
  map_smul' c v := (smul_tmul' c v (1 : B)).symm
include PD in
theorem incl_injective : Function.Injective (fun v : V => v ⊗ₜ[Qp] (1 : B)) := by
  haveI := nontrivial_B PD
  have h1 : Function.Injective (Algebra.linearMap Qp B) := (algebraMap Qp B).injective
  have h2 := Module.Flat.lTensor_preserves_injective_linearMap (M := V) _ h1
  intro a b hab
  have : (TensorProduct.rid Qp V).symm a = (TensorProduct.rid Qp V).symm b := by
    apply h2
    simpa [TensorProduct.rid_symm_apply] using hab
  exact (TensorProduct.rid Qp V).symm.injective this
variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
def E : Submodule LL (V ⊗[Qp] B) where
  carrier := {x | ∃ c ∈ finiteCocycles PD ρ, ∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x}
  zero_mem' := ⟨0, (finiteCocycles PD ρ).zero_mem, fun g => by simp⟩
  add_mem' := by
    rintro x y ⟨c, hc, hx⟩ ⟨d, hd, hy⟩
    refine ⟨c + d, (finiteCocycles PD ρ).add_mem hc hd, fun g => ?_⟩
    simp only [Pi.add_apply, add_tmul, hx, hy, map_add]
    abel
  smul_mem' := by
    rintro a x ⟨c, hc, hx⟩
    refine ⟨a • c, (finiteCocycles PD ρ).smul_mem a hc, fun g => ?_⟩
    simp only [Pi.smul_apply, map_smul, ← smul_sub, ← hx]
    rfl
include PD in
theorem cob_unique {x : V ⊗[Qp] B} {c c' : G → V}
    (hc : ∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x)
    (hc' : ∀ g, c' g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x) : c = c' :=
  funext fun g => incl_injective PD (show c g ⊗ₜ[Qp] (1 : B) = c' g ⊗ₜ[Qp] (1 : B) by rw [hc, hc'])
def cE : E PD ρ →ₗ[LL] finiteCocycles PD ρ where
  toFun x := ⟨x.2.choose, x.2.choose_spec.1⟩
  map_add' x y := by
    apply Subtype.ext
    refine cob_unique PD ρ (x := ((x + y : E PD ρ) : V ⊗[Qp] B)) (x + y).2.choose_spec.2 ?_
    intro g
    simp only [Submodule.coe_add, Pi.add_apply, add_tmul, x.2.choose_spec.2, y.2.choose_spec.2, map_add]
    abel
  map_smul' a x := by
    apply Subtype.ext
    refine cob_unique PD ρ (x := ((a • x : E PD ρ) : V ⊗[Qp] B)) (a • x).2.choose_spec.2 ?_
    intro g
    have hx := x.2.choose_spec.2 g
    change (a • x.2.choose g) ⊗ₜ[Qp] (1 : B) = actVB PD ρ g (a • (x : V ⊗[Qp] B)) - a • (x : V ⊗[Qp] B)
    rw [← TensorProduct.smul_tmul', hx, map_smul, smul_sub]
theorem cE_spec (x : E PD ρ) (g : G) :
    ((cE PD ρ x : finiteCocycles PD ρ) : G → V) g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x :=
  x.2.choose_spec.2 g
def Θ : E PD ρ →ₗ[LL] FiniteCohomology PD ρ :=
  (Submodule.mkQ ((B1 ρ).comap (finiteCocycles PD ρ).subtype)).comp (cE PD ρ)
section abelian₂
variable (hinj : ∀ (c : G → V) (x : V ⊗[Qp] B), (∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x) →
      x - φVB PD (LL := LL) (V := V) x ∈ Dcris PD ρ ∧
        ∃ d ∈ DdR PD ρ, ιV PD (LL := LL) (V := V) x - d ∈ FilV PD (LL := LL) (V := V) 0)
abbrev F0 : Submodule LL (DdR PD ρ) := (FilV PD (LL := LL) (V := V) 0).comap (DdR PD ρ).subtype
def Λ₁ : E PD ρ →ₗ[LL] Dcris PD ρ :=
  LinearMap.codRestrict (Dcris PD ρ)
    ((LinearMap.id - φVB PD (LL := LL) (V := V)).comp (E PD ρ).subtype)
    (fun x => (hinj _ _ (cE_spec PD ρ x)).1)
def dE (x : E PD ρ) : DdR PD ρ :=
  ⟨(hinj _ _ (cE_spec PD ρ x)).2.choose, (hinj _ _ (cE_spec PD ρ x)).2.choose_spec.1⟩
theorem dE_spec (x : E PD ρ) :
    ιV PD (LL := LL) (V := V) (x : V ⊗[Qp] B) - (dE PD ρ hinj x : V ⊗[Qp] BdR) ∈ FilV PD (LL := LL) (V := V) 0 :=
  (hinj _ _ (cE_spec PD ρ x)).2.choose_spec.2
def Λ₂ : E PD ρ →ₗ[LL] (DdR PD ρ ⧸ F0 PD ρ) where
  toFun x := Submodule.Quotient.mk (dE PD ρ hinj x)
  map_add' x y := by
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq, Submodule.mem_comap]
    have h := (FilV PD (LL := LL) (V := V) 0).sub_mem
      ((FilV PD (LL := LL) (V := V) 0).add_mem (dE_spec PD ρ hinj x) (dE_spec PD ρ hinj y))
      (dE_spec PD ρ hinj (x + y))
    convert h using 1
    simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.subtype_apply, map_add]
    abel
  map_smul' a x := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap]
    have h := (FilV PD (LL := LL) (V := V) 0).sub_mem
      ((FilV PD (LL := LL) (V := V) 0).smul_mem a (dE_spec PD ρ hinj x))
      (dE_spec PD ρ hinj (a • x))
    convert h using 1
    simp only [Submodule.coe_sub, Submodule.coe_smul, Submodule.subtype_apply, map_smul, smul_sub]
    abel
def Λ : E PD ρ →ₗ[LL] (Dcris PD ρ × (DdR PD ρ ⧸ F0 PD ρ)) := LinearMap.prod (Λ₁ PD ρ hinj) (Λ₂ PD ρ hinj)
end abelian₂
end Gen
end GlobalTheory.SeqDim


