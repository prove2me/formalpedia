-- Prove2me | Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:58:23.805074+00:00
-- url     : https://prove2.me/theorems/75cc120f-ca74-402e-acdd-dc3ec0fc1243
-- title:
--   Univ Sup Of Isotypic Parts Internal Direct Sum
-- statement:
--   Definitions and structural lemmas for Univ Sup Of Isotypic Parts Internal Direct Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivSupOfIsotypicPartsInternalDirectSum.lean

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_18.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TypePreservedOfAdmissibleIntegral
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
namespace GlobalTheory.SupLaw.Model
open GlobalTheory.TwAll GlobalTheory.TwAll.Model
variable (D : D7)
instance finG : Finite (G0g D.nd) := by
  haveI : ∀ k, NeZero (D.host.g k) := fun k => ⟨(D.host.g_prime k).ne_zero⟩
  infer_instance
abbrev Pt (j : ℕ) : Type := {_g : G0g D.nd // j ∈ Finset.Icc 1 D.R.m}
instance finPt (j : ℕ) : Fintype (Pt D j) := Fintype.ofFinite _
abbrev KK (i : D.ntw.Tw) : Type := FractionRing (D.ntw.O i)
@[reducible] def tw : @NTw D.R D.host D.what₂ D.nfLL D.starLL D.LL0 D.nd :=
  { D.ntw with
    B := fun i j _ => Pt D j → D.ntw.O i
    acgB := fun _ _ _ => inferInstance
    modB := fun _ _ _ => inferInstance
    freeB := fun _ _ _ => inferInstance
    finB := fun _ _ _ => inferInstance
    Theta := fun _ _ _ => ⊤
    ThetaPsi := fun _ _ _ _ _ _ => ⊤
    ThetaPsi_one := fun _ _ _ _ => (Submodule.baseChange_top _).symm
    hk := fun _ _ _ _ _ => 1
    hk_zero := fun _ _ _ _ => rfl
    hEig := fun _ _ _ _ => 1 }
def transl (i : D.ntw.Tw) (j : ℕ) : G0g D.nd →* ((Pt D j → KK D i) ≃ₗ[KK D i] (Pt D j → KK D i)) where
  toFun g :=
    { toFun := fun f y => f ⟨y.1 * g, y.2⟩
      invFun := fun f y => f ⟨y.1 * g⁻¹, y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => by funext y; simp
      right_inv := fun f => by funext y; simp }
  map_one' := by ext f y; simp
  map_mul' g h := by ext f y; simp [mul_assoc]
def intF (i : D.ntw.Tw) (j : ℕ) : (Pt D j → D.ntw.O i) →ₗ[D.ntw.O i] (Pt D j → KK D i) :=
  (Algebra.linearMap (D.ntw.O i) (KK D i)).compLeft _
variable (A : ∀ (i : D.ntw.Tw) (j : ℕ), ℕ → PlE D.host → Module.End (KK D i) (Pt D j → KK D i))
  (s : ∀ i : D.ntw.Tw, ℕ → KK D i)
@[reducible] def ex : @NExp D.R D.host D.what₂ D.nfLL D.starLL D.LL0 D.nd (tw D) :=
  { D.nexp with
    Fm := fun i j _ => Pt D j → KK D i
    acgFm := fun _ _ _ => inferInstance
    modFmK := fun _ _ _ => inferInstance
    modFmO := fun _ _ _ => inferInstance
    towFm := fun _ _ _ => inferInstance
    fdFm := fun _ _ _ => inferInstance
    actG := fun i j _ => transl D i j
    U := ⊥
    psiU := fun _ _ => 1
    Bsup := fun i j _ => LinearMap.range (intF D i j)
    Dat := fun i j _ => Pt D j → KK D i
    th := fun _ _ _ a => a
    lev := fun _ _ _ _ => ∅
    thPsi := fun i _ _ k _ _ a => {(1 : D.ntw.Ok i k) ⊗ₜ[D.ntw.O i] a}
    thPsi_one := fun _ _ _ _ _ => rfl
    thU := fun i _ _ Q M a => (s i M • a) ⊗ₜ[D.ntw.O i]
      AddMonoidAlgebra.single (0 : DelQM D.host (D.ntw.l i) Q M) (1 : D.ntw.O i)
    twPsi := fun i j _ k _ => TensorProduct.mk (D.ntw.O i) (D.ntw.Ok i k) (Pt D j → KK D i) 1
    twPsi_one := fun _ _ _ _ _ => rfl
    twDel := fun _ _ _ _ _ => 0
    thP := fun _ _ _ _ _ _ => 0
    hkF := fun i j _ => A i j
    embB := fun i j _ => intF D i j
    embB_inj := fun i j _ f g h => by
      funext y
      exact IsFractionRing.injective (D.ntw.O i) (KK D i) (congrFun h y)
    eH := fun _ _ _ => 1
    eH_idem := fun _ _ _ => mul_one _ }
theorem mem_intF (i : D.ntw.Tw) (j : ℕ) (f : Pt D j → KK D i) :
    f ∈ LinearMap.range (intF D i j) ↔ ∀ y, f y ∈ (algebraMap (D.ntw.O i) (KK D i)).range := by
  constructor
  · rintro ⟨g, rfl⟩ y
    exact ⟨g y, rfl⟩
  · intro h
    choose g hg using h
    exact ⟨g, funext hg⟩
open Classical in

@[reducible] def th : @NTh D.R D.host D.what₂ D.nfLL D.starLL D.LL0 D.nd (tw D) (ex D A s) :=
  { D.nth with
    Pt := fun _ j => Pt D j
    ev := fun i j _ => (D.nth.iC i).toAddMonoidHom.compLeft _
    ev_smul := fun i j _ a f y => map_mul (D.nth.iC i) a (f y)
    ev_inj := fun i j _ f g h => by
      funext y
      exact (D.nth.iC i).injective (congrFun h y)
    thV := fun _ _ _ _ _ => 0
    thV_add := fun _ _ _ _ _ _ => (add_zero _).symm
    thV_smul := fun _ _ _ _ _ _ => (mul_zero _).symm
    thV_addP := fun _ _ _ _ _ _ => (add_zero _).symm
    thV_smulP := fun _ _ _ _ _ _ => (mul_zero _).symm
    datPhi := fun _ _ _ _ _ => 0
    datP := fun _ _ _ _ => 0
    recDet := fun _ _ _ => 1
    Kq := fun _ _ _ => PUnit
    grpKq := fun _ _ _ => inferInstance
    actK := fun _ _ _ _ y => y
    actK_one := fun _ _ _ _ => rfl
    actK_mul := fun _ _ _ _ _ _ => rfl
    recDetq := fun _ _ _ _ => 1
    recDetq_mem := fun _ _ _ _ => one_mem _
    recDet_act := fun _ _ _ _ _ _ _ _ _ _ => rfl
    recDetq_act := fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl
    hkIdx := fun _ j _ _ => Pt D j
    finHk := fun _ _ _ _ => inferInstance
    hkMove := fun _ _ _ _ c _ => c
    hkU := fun i j _ k P c y => D.nth.iC i (A i j k P (Pi.single c 1) y)
    hk_ev := fun i j _ k P _ _ _ _ f y => by
      change D.nth.iC i (A i j k P f y) = ∑ c, D.nth.iC i (A i j k P (Pi.single c 1) y) * D.nth.iC i (f c)
      simp_rw [← map_mul, ← map_sum]
      congr 1
      conv_lhs => rw [pi_eq_sum_univ' f]
      simp [map_sum, mul_comm]
    MaximalUnramifiedExtension := fun _ => ⊤
    FmUr := fun _ _ _ => ⊤
    FmUr_smul := fun _ _ _ _ _ _ _ => trivial
    FmUr_span := fun _ _ _ => by simp
    Bsup_def := fun i j _ => by
      have : {f : Pt D j → KK D i | f ∈ (⊤ : AddSubgroup (Pt D j → KK D i)) ∧ ∀ y, ‖D.nth.iC i (f y)‖ ≤ 1} =
          (LinearMap.range (intF D i j) : Set _) := by
        ext f
        simp only [AddSubgroup.mem_top, true_and, Set.mem_setOf_eq, SetLike.mem_coe, mem_intF, D.nth.iC_int]
      change LinearMap.range (intF D i j) = Submodule.span _
        {f : Pt D j → KK D i | f ∈ (⊤ : AddSubgroup (Pt D j → KK D i)) ∧ ∀ y, ‖D.nth.iC i (f y)‖ ≤ 1}
      rw [this, Submodule.span_eq] }
@[reducible] def rec : D7 := { D with ntw := tw D, nexp := ex D A s, nth := th D A s }
def dat : XD (rec D A s) where
  Dat0 := fun _ _ _ => Set.univ
  theta_base_equivariant := fun i j b a _ u => by
    have hu : (u : G0g D.nd) = 1 := Subgroup.mem_bot.1 u.2
    rw [hu]
    funext y
    simp [transl]
abbrev scal (t : ∀ i : D.ntw.Tw, ℕ → KK D i) :
    ∀ (i : D.ntw.Tw) (j : ℕ), ℕ → PlE D.host → Module.End (KK D i) (Pt D j → KK D i) :=
  fun i _ k _ => t i k • LinearMap.id
open Classical in

def unitOp (i : D.ntw.Tw) (j : ℕ) (g₁ g₀ : G0g D.nd) : Module.End (KK D i) (Pt D j → KK D i) where
  toFun f y := if y.1 = g₁ then f ⟨g₀, y.2⟩ else 0
  map_add' f f' := by funext y; by_cases h : y.1 = g₁ <;> simp [h]
  map_smul' a f := by funext y; by_cases h : y.1 = g₁ <;> simp [h]
end GlobalTheory.SupLaw.Model
end


