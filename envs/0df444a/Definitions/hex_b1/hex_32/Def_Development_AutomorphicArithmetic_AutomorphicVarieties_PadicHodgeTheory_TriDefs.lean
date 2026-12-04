-- Prove2me | Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:02:30.718899+00:00
-- url     : https://prove2.me/theorems/b132fea2-d150-5998-aaf3-321a80f30888
-- title:
--   Tri Defs
-- statement:
--   Definitions and structural lemmas for Tri Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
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
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.Loc
open Formalism.BasicNotions Formalism.BasicNotions.Loc UpperTheory.V.U3 ReciprocityTheory.Gal
section Alg
variable {G B : Type} [Group G] [CommRing B]
def triM (t : Fin 3 → Bˣ) (x y z : B) : Matrix (Fin 3) (Fin 3) B :=
  !![(t 0 : B), x * t 1, z * t 2; 0, t 1, y * t 2; 0, 0, t 2]
structure Tor (η : G →* ℤˣ) (B : Type) [CommRing B] where
  t : G → Fin 3 → Bˣ
  mul : ∀ g h i, t (g * h) i = t g i * if η g = 1 then t h i else (t h i.rev)⁻¹
def omg (v w : B × B) : B := v.1 * w.2 - v.2 * w.1
def ext2 (a b : G →* Bˣ) (x : G → B) (hx : ∀ g h, x (g * h) = x g + ((a / b) g : Bˣ) * x h) :
    Representation B G (B × B) where
  toFun g :=
    { toFun := fun v => ((a g : B) * v.1 + x g * b g * v.2, (b g : B) * v.2)
      map_add' := fun v w => by ext <;> simp <;> ring
      map_smul' := fun c v => by ext <;> simp <;> ring }
  map_one' := by
    have h := hx 1 1
    simp only [mul_one, map_one, Units.val_one, one_mul, left_eq_add] at h
    refine LinearMap.ext fun v => ?_
    simp [h]
  map_mul' g h := by
    refine LinearMap.ext fun v => ?_
    have e : (((a / b) g : Bˣ) : B) * b g = a g := by
      rw [← Units.val_mul, MonoidHom.div_apply, div_mul_cancel]
    ext
    · simp only [map_mul, Units.val_mul, hx, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, ← e]
      ring
    · simp only [map_mul, Units.val_mul, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply]
      ring
namespace Tor
variable {η : G →* ℤˣ} (T : Tor η B)
theorem t_one (i : Fin 3) : T.t 1 i = 1 := by
  have h := T.mul 1 1 i
  simpa using h
def M1 : Representation B G (B × B) where
  toFun g :=
    { toFun := fun v => if η g = 1 then (((T.t g 0 / T.t g 1 : Bˣ) : B) * v.1, ((T.t g 1 / T.t g 2 : Bˣ) : B) * v.2)
        else (-(((T.t g 0 / T.t g 1 : Bˣ) : B) * v.2), -(((T.t g 1 / T.t g 2 : Bˣ) : B) * v.1))
      map_add' := fun v w => by split_ifs <;> ext <;> simp <;> ring
      map_smul' := fun c v => by split_ifs <;> ext <;> simp <;> ring }
  map_one' := by
    refine LinearMap.ext fun v => ?_
    simp [T.t_one]
  map_mul' g h := by
    refine LinearMap.ext fun v => ?_
    have hn : ((-1 : ℤˣ) = 1) = False := by decide
    have r0 : (0 : Fin 3).rev = 2 := rfl
    have r1 : (1 : Fin 3).rev = 1 := rfl
    have r2 : (2 : Fin 3).rev = 0 := rfl
    rcases Int.units_eq_one_or (η g) with hg | hg <;> rcases Int.units_eq_one_or (η h) with hh | hh <;>
      simp only [map_mul, T.mul, hg, hh, hn, r0, r1, r2, if_true, if_false, mul_one, one_mul, neg_mul_neg,
        LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, div_eq_mul_inv, mul_inv, inv_inv, Units.val_mul] <;>
      ext <;> simp only [] <;> ring
def χ2 : G →* Bˣ where
  toFun g := Units.map (Int.castRingHom B : ℤ →* B) (η g) * (T.t g 0 / T.t g 2)
  map_one' := by simp [T.t_one]
  map_mul' g h := by
    have r0 : (0 : Fin 3).rev = 2 := rfl
    have r2 : (2 : Fin 3).rev = 0 := rfl
    simp only [map_mul, T.mul, r0, r2]
    split_ifs <;> simp only [div_eq_mul_inv, mul_inv, inv_inv] <;> ac_rfl
def ch (H : Subgroup G) (hH : ∀ g ∈ H, η g = 1) (i : Fin 3) : H →* Bˣ where
  toFun g := T.t g i
  map_one' := T.t_one i
  map_mul' g h := by rw [Subgroup.coe_mul, T.mul, if_pos (hH g g.2)]
def IsGam (h : B) (β : G → B × B) (γ : G → B) : Prop :=
  ∀ g g', γ (g * g') = γ g + T.χ2 g * γ g' + h * omg (β g) (T.M1 g (β g'))
structure Coord (h : B) (β : G → B × B) (γ : G → B) (u : G →* GG 3 B) : Prop where
  right : ∀ g, (u g).right = η g
  mat : ∀ g, (u g).mat = triM (T.t g) (β g).1 (β g).2 (γ g + h * (β g).1 * (β g).2)
end Tor
end Alg
section Top
variable {G B : Type} [Group G] [TopologicalSpace G] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
end Top
section admitted
variable {l : ℕ} [Fact l.Prime]
def LCr {B : Type} [CommRing B] [Algebra ℚ_[l] B] (H : Subgroup (GQ l)) (u : GQ l →* GG 3 B) : Prop :=
  ∃ ρ : ↥H →* GL (Fin 3) B, (∀ g, ρ g = (u g).left) ∧ IsCr H.subtype (colRep ρ)
variable {E : Type} [Field E] [Algebra ℚ_[l] E] [Algebra ℤ_[l] E]
structure TriDat (η : GQ l →* ℤˣ) (Ψ : GQ l →* Eˣ) (H : Subgroup (GQ l)) (e : ℕ) : Prop where
  normal : H.Normal
  isOpen : IsOpen (H : Set (GQ l))
  fin : H.FiniteIndex
  ηH : ∀ g ∈ H, η g = 1
  ηI : ∀ g ∈ Iq l, η g = 1
  ηlc : IsLocallyConstant η
  e_pos : 1 ≤ e
  ΨH : ∀ g ∈ H, g ∈ Iq l → Ψ g = cycA l l E g ^ e
  Ψc : QCont l fun g => (Ψ g : E)
variable {B : Type} [CommRing B] [Algebra E B] [TopologicalSpace B]
structure Tor.Good {η : GQ l →* ℤˣ} (T : Tor η B) (π : B →ₐ[E] E) (Ψ : GQ l →* Eˣ) : Prop where
  cont : ∀ i, Continuous fun g => (T.t g i : B)
  cont_inv : ∀ i, Continuous fun g => (((T.t g i)⁻¹ : Bˣ) : B)
  ine : ∀ g ∈ Iq l, ∀ i, (T.t g i : B) = algebraMap E B ((Ψ g ^ wt1 i : Eˣ) : E)
  red : ∀ g i, π (T.t g i : B) = ((Ψ g ^ wt1 i : Eˣ) : E)
structure Chars [Algebra ℤ_[l] B] {G : Type} [Group G] [TopologicalSpace G] (φ : G →* GQ l) (π : B →ₐ[E] E) (e : ℕ)
    (ψ : G →* Eˣ) (κ : Fin 3 → G →* Bˣ) : Prop where
  e_pos : 1 ≤ e
  cont : ∀ i, Continuous fun g => (κ i g : B)
  ine : ∀ g, φ g ∈ Iq l → ∀ i, κ i g = cycA l l B (φ g) ^ ((e : ℤ) * wt1 i)
  red : ∀ g i, π (κ i g : B) = ((ψ g ^ wt1 i : Eˣ) : E)
  wt : ∀ g, φ g ∈ Iq l → ψ g = cycA l l E (φ g) ^ e
end admitted
end UpperTheory.V.Loc


