-- Prove2me | Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T11:31:03.900629+00:00
-- url     : https://prove2.me/theorems/99e8dc2b-e3aa-58cb-8df8-978d3d347135
-- title:
--   Eq Zero Of In AMul
-- statement:
--   Definitions and structural lemmas for Eq Zero Of In AMul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfInAMul.lean

import Mathlib
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dc.hex_d5.Thm_GlobalTheory_AinfK_exists_thetaW
import Theorems.hex_20.hex_62.Thm_GlobalTheory_BKReal_gal_wA
import Theorems.hex_89.hex_23.Thm_GlobalTheory_BKReal_intToOC_thetaW
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add
import Theorems.hex_d4.hex_f6.Thm_GlobalTheory_Decompl_Near_mul
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_ExpImage_Lifts_add
import Theorems.hex_81.hex_4a.Thm_GlobalTheory_ExpImage_Lifts_mul
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_ExpImage_Solv_add
import Theorems.hex_b6.hex_88.Thm_GlobalTheory_ExpImage_Solv_mul
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_01.hex_68.Thm_GlobalTheory_HWL_TensorWitt_complete_tensor
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_9b.hex_fa.Thm_GlobalTheory_Per_AinfComplete_eq_zero_of_haus
import Theorems.hex_73.hex_9f.Thm_GlobalTheory_Prism_IsAinf_galHom_mul
import Theorems.hex_dc.hex_49.Thm_GlobalTheory_Prism_IsAinf_galHom_one
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_7c.hex_85.Thm_P2M_FrobeniusApplyA_Bridge_RingBasics__A_apply_dfc57016e47f
import Theorems.hex_8d.hex_a6.Thm_P2M_FrobeniusMulA_Bridge_RingBasics__A_mul_26e7061a6108
import Theorems.hex_95.hex_d6.Thm_P2M_FrobeniusOneA_Bridge_RingBasics__A_one_be8529a531d9
import Theorems.hex_66.hex_aa.Thm_P2M_GlobalTheory_RingBasics__A_apply_a7d0145e67ac
import Theorems.hex_a6.hex_d6.Thm_P2M_GlobalTheory_RingBasics__A_mul_c42070062ef6
import Theorems.hex_8b.hex_ac.Thm_P2M_GlobalTheory_RingBasics__A_one_1045d462a1a6
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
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
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal GlobalTheory.Prism IsLocalRing Formalism.BasicNotions.Examples₂.LB
open scoped Formalism.Per TensorProduct
namespace GlobalTheory.AinfK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
theorem phiA_coeff_pt (l : ℕ) [Fact l.Prime] (w : Per.Ainf l) (n : ℕ) :
    (Per.φA l w).coeff n = w.coeff n ^ l := by
  rw [GlobalTheory.RingBasics.φA_apply, WittVector.coeff_frobenius_charP]
abbrev W0 : Type := Wq l (fK K)
scoped instance algWA : Algebra (W0 K) (Ainf l) := (wA l (fK K)).toRingHom.toAlgebra
scoped instance algWO : Algebra (W0 K) ↥(OL K) := (thetaW (fK K) K).toRingHom.toAlgebra
scoped instance towWO : IsScalarTower ℤ_[l] (W0 K) ↥(OL K) :=
  IsScalarTower.of_algebraMap_eq fun z => ((thetaW (fK K) K).commutes z).symm
scoped instance finiteWO : Module.Finite (W0 K) ↥(OL K) := Module.Finite.of_restrictScalars_finite ℤ_[l] _ _
theorem thetaW_injective : Function.Injective (thetaW (fK K) K) := fun x y h =>
  GlobalTheory.TameFrob.iotaO_injective l (fK K) ((algebraMap (Om l) ℂ_[l]).injective (by
    have h1 := congrArg (intToOC K) h
    rw [intToOC_thetaW, intToOC_thetaW, ← intToOC_thetaW _ (unrExt l (fK K)),
      ← intToOC_thetaW _ (unrExt l (fK K))] at h1
    exact congrArg Subtype.val h1))
scoped instance freeWO : Module.Free (W0 K) ↥(OL K) := by
  have : FaithfulSMul (W0 K) ↥(OL K) := (faithfulSMul_iff_algebraMap_injective _ _).2 (thetaW_injective K)
  infer_instance
def AK : Type := Ainf l ⊗[W0 K] ↥(OL K)
instance : CommRing (AK K) := inferInstanceAs (CommRing (Ainf l ⊗[W0 K] ↥(OL K)))
instance : Algebra (Ainf l) (AK K) := inferInstanceAs (Algebra (Ainf l) (Ainf l ⊗[W0 K] ↥(OL K)))
instance : Algebra ↥(OL K) (AK K) :=
  (Algebra.TensorProduct.includeRight : ↥(OL K) →ₐ[W0 K] Ainf l ⊗[W0 K] ↥(OL K)).toRingHom.toAlgebra
instance : Module.Free (Ainf l) (AK K) := inferInstanceAs (Module.Free (Ainf l) (Ainf l ⊗[W0 K] ↥(OL K)))
instance : Module.Finite (Ainf l) (AK K) := inferInstanceAs (Module.Finite (Ainf l) (Ainf l ⊗[W0 K] ↥(OL K)))
abbrev inA : Ainf l →+* AK K := algebraMap (Ainf l) (AK K)
abbrev inO : ↥(OL K) →+* AK K := algebraMap ↥(OL K) (AK K)
theorem tmul_eq (a : Ainf l) (c : ↥(OL K)) : (show AK K from a ⊗ₜ[W0 K] c) = inA K a * inO K c := by
  change a ⊗ₜ[W0 K] c = (a ⊗ₜ[W0 K] (1 : ↥(OL K))) * ((1 : Ainf l) ⊗ₜ[W0 K] c)
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
theorem inA_wA (w : W0 K) : inA K (wA l (fK K) w) = inO K (thetaW (fK K) K w) :=
  ((Algebra.TensorProduct.includeRight : ↥(OL K) →ₐ[W0 K] Ainf l ⊗[W0 K] ↥(OL K)).commutes w).symm
variable {K} in

@[elab_as_elim] theorem induction_on {p : AK K → Prop} (x : AK K) (mul : ∀ a c, p (inA K a * inO K c))
    (add : ∀ x y, p x → p y → p (x + y)) : p x :=
  TensorProduct.induction_on (motive := p) x (by
    have := mul 0 0; rwa [map_zero, zero_mul] at this) (fun a c => by
    have := mul a c; rwa [← tmul_eq] at this) add
variable {K} in

theorem ringHom_ext {S : Type*} [CommRing S] {u v : AK K →+* S} (hA : ∀ a, u (inA K a) = v (inA K a))
    (hO : ∀ c, u (inO K c) = v (inO K c)) : u = v :=
  RingHom.ext fun x => induction_on x (fun a c => by rw [map_mul, map_mul, hA, hO])
    fun x y hx hy => by rw [map_add, map_add, hx, hy]
section Lift
variable {K} {S : Type*} [CommRing S] (u : Ainf l →+* S) (v : ↥(OL K) →+* S)
  (h : ∀ w : W0 K, u (wA l (fK K) w) = v (thetaW (fK K) K w))
def lift : AK K →+* S :=
  letI : Algebra (W0 K) S := (u.comp (wA l (fK K)).toRingHom).toAlgebra
  (Algebra.TensorProduct.productMap (R := W0 K) { toRingHom := u, commutes' := fun _ => rfl }
    { toRingHom := v, commutes' := fun w => (h w).symm }).toRingHom
@[simp] theorem lift_inA (a : Ainf l) : lift u v h (inA K a) = u a := by
  change u a * v 1 = u a
  rw [map_one, mul_one]
@[simp] theorem lift_inO (c : ↥(OL K)) : lift u v h (inO K c) = v c := by
  change u 1 * v c = v c
  rw [map_one, one_mul]
end Lift
variable {K} in

def mapA (s : Ainf l →+* Ainf l) (hs : ∀ w : W0 K, s (wA l (fK K) w) = wA l (fK K) w) : AK K →ₐ[↥(OL K)] AK K where
  toRingHom := lift ((inA K).comp s) (inO K) fun w => by rw [RingHom.comp_apply, hs, inA_wA]
  commutes' c := lift_inO _ _ _ c
variable {K} in
theorem mapA_inA (s : Ainf l →+* Ainf l) (hs : ∀ w : W0 K, s (wA l (fK K) w) = wA l (fK K) w) (a : Ainf l) :
    mapA s hs (inA K a) = inA K (s a) :=
  lift_inA ((inA K).comp s) (inO K) (fun w => by rw [RingHom.comp_apply, hs, inA_wA]) a
theorem coeff_iter (n : ℕ) (a : Ainf l) (i : ℕ) : ((⇑(Per.φA l))^[n] a).coeff i = a.coeff i ^ l ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', phiA_coeff_pt, ih, ← pow_mul, ← pow_succ]
theorem iter_wA (w : W0 K) : (Per.φA l ^ fK K) (wA l (fK K) w) = wA l (fK K) w := by
  refine WittVector.ext fun i => ?_
  rw [RingHom.coe_pow, coeff_iter]
  exact (w.coeff i).2
def frobq : AK K →ₐ[↥(OL K)] AK K := mapA (Per.φA l ^ fK K) (iter_wA K)
variable {K}
theorem σA_wA (g : ↥(GK K)) (w : W0 K) : Per.σA (g : GQ l) (wA l (fK K) w) = wA l (fK K) w :=
  gal_wA l _ (fun x hx => (IntermediateField.mem_fixingSubgroup_iff _ _).1 g.2 x (HasUnr.le hx)) w
def galHom (g : ↥(GK K)) : AK K →ₐ[↥(OL K)] AK K := mapA (Per.σA (g : GQ l)) (σA_wA g)
theorem galHom_inA (g : ↥(GK K)) (a : Ainf l) : galHom g (inA K a) = inA K (Per.σA (g : GQ l) a) :=
  mapA_inA _ _ a
theorem galHom_one (x : AK K) : galHom (1 : ↥(GK K)) x = x :=
  RingHom.congr_fun (ringHom_ext (u := (galHom (1 : ↥(GK K))).toRingHom) (v := RingHom.id _)
    (fun a => (galHom_inA 1 a).trans (congrArg (inA K) (GlobalTheory.RingBasics.σA_one a))) fun c => (galHom 1).commutes c) x
theorem galHom_mul (g h : ↥(GK K)) (x : AK K) : galHom (g * h) x = galHom g (galHom h x) :=
  RingHom.congr_fun (ringHom_ext (u := (galHom (g * h)).toRingHom)
    (v := (galHom g).toRingHom.comp (galHom h).toRingHom)
    (fun a => by
      change galHom (g * h) _ = galHom g (galHom h _)
      rw [galHom_inA, galHom_inA, galHom_inA, Subgroup.coe_mul, GlobalTheory.RingBasics.σA_mul]) fun c => by simp) x
variable (K) in

def gal : ↥(GK K) →* (AK K ≃ₐ[↥(OL K)] AK K) where
  toFun g := AlgEquiv.ofAlgHom (galHom g) (galHom g⁻¹)
    (AlgHom.ext fun x => by rw [AlgHom.comp_apply, ← galHom_mul, mul_inv_cancel, galHom_one]; rfl)
    (AlgHom.ext fun x => by rw [AlgHom.comp_apply, ← galHom_mul, inv_mul_cancel, galHom_one]; rfl)
  map_one' := AlgEquiv.ext galHom_one
  map_mul' g h := AlgEquiv.ext (galHom_mul g h)
variable (K) in

def thetaK : AK K →+* OC l := lift (Per.θ l) (intToOC K) fun w => (intToOC_thetaW _ K w).symm
variable (K) in

theorem exists_resInv : ∃ r : ResidueField ↥(OL K) →+* Fq l (fK K),
    ∀ w : W0 K, r (residue _ (thetaW (fK K) K w)) = w.coeff 0 := by
  let φ : W0 K →+* ResidueField ↥(OL K) := (residue _).comp (thetaW (fK K) K).toRingHom
  have hs : Function.Surjective φ := fun y =>
    (residue_surjective y).elim fun x hx => hx ▸ exists_thetaW (card_res K) x
  have hk : RingHom.ker φ ≤ RingHom.ker (WittVector.constantCoeff : W0 K →+* Fq l (fK K)) := fun w hw => by
    by_contra h
    exact ((WittVector.isUnit_of_coeff_zero_ne_zero w h).map φ).ne_zero hw
  exact ⟨φ.liftOfSurjective hs ⟨_, hk⟩, fun w => φ.liftOfSurjective_comp_apply hs ⟨_, hk⟩ w⟩
variable (K) in

def resO : ↥(OL K) →+* Fq l (fK K) := (exists_resInv K).choose.comp (residue _)
theorem resO_thetaW (w : W0 K) : resO K (thetaW (fK K) K w) = w.coeff 0 := (exists_resInv K).choose_spec w
theorem resO_eq_zero_iff (c : ↥(OL K)) : resO K c = 0 ↔ ¬ IsUnit c := by
  rw [resO, RingHom.comp_apply, map_eq_zero, residue_eq_zero_iff]
  rfl
variable (K) in

def red : AK K →+* OCb l :=
  lift WittVector.constantCoeff ((Fq.val l (fK K)).comp (resO K)) fun w => by
    rw [RingHom.comp_apply, resO_thetaW]; rfl
theorem red_inA (a : Ainf l) : red K (inA K a) = a.coeff 0 := lift_inA _ _ _ a
theorem red_inO (c : ↥(OL K)) : red K (inO K c) = Fq.val l (fK K) (resO K c) := lift_inO _ _ _ c
theorem red_inO_eq_zero {c : ↥(OL K)} (hc : ¬ IsUnit c) : red K (inO K c) = 0 := by
  rw [red_inO, (resO_eq_zero_iff c).2 hc, map_zero]
section Unif
variable {π : ↥(OL K)} (hπ : Irreducible π)
include hπ
theorem dvd_of_not_isUnit {c : ↥(OL K)} (hc : ¬ IsUnit c) : π ∣ c := by
  rw [← Ideal.mem_span_singleton, ← hπ.maximalIdeal_eq]
  exact hc
theorem dvd_l : inO K π ∣ (l : AK K) := by
  simpa using map_dvd (inO K) (dvd_of_not_isUnit hπ (l_mem_max K))
theorem exists_l_dvd_pow : ∃ n : ℕ, (l : ↥(OL K)) ∣ π ^ (n + 1) := by
  obtain ⟨n, h⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (x := (l : ↥(OL K))) (Nat.cast_ne_zero.2 hl.out.ne_zero) hπ
  exact ⟨n, h.dvd.trans (pow_dvd_pow _ n.le_succ)⟩
theorem exists_inA (x : AK K) : ∃ a y, x = inA K a + inO K π * y :=
  induction_on x (fun a c => by
    obtain ⟨w, hw⟩ := exists_thetaW (card_res K) c
    rw [eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff] at hw
    obtain ⟨d, hd⟩ := dvd_of_not_isUnit hπ hw
    refine ⟨a * wA l (fK K) w, inA K a * inO K d, ?_⟩
    rw [map_mul, inA_wA, sub_eq_iff_eq_add.1 hd, map_add, map_mul]
    ring)
    fun x y ⟨a, z, h⟩ ⟨a', z', h'⟩ => ⟨a + a', z + z', by rw [h, h', map_add]; ring⟩
theorem ker_red : RingHom.ker (red K) = Ideal.span {inO K π} := by
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨a, y, rfl⟩ := exists_inA hπ x
    rw [RingHom.mem_ker, map_add, map_mul, red_inO_eq_zero hπ.not_isUnit, zero_mul, add_zero, red_inA,
      ← WittVector.constantCoeff_apply, ← RingHom.mem_ker, WittVector.ker_constantCoeff,
      Ideal.mem_span_singleton] at hx
    refine Ideal.mem_span_singleton.2 (dvd_add ((dvd_l hπ).trans ?_) (dvd_mul_right _ _))
    simpa using map_dvd (inA K) hx
  · rw [Ideal.span_singleton_le_iff_mem]
    exact red_inO_eq_zero hπ.not_isUnit
omit hπ in

theorem eq_zero_of_inA_mul {a : Ainf l} (ha : a ≠ 0) {x : AK K} (h : inA K a * x = 0) : x = 0 := by
  rw [← Algebra.smul_def] at h
  refine (Module.Free.chooseBasis (Ainf l) (AK K)).repr.injective (Finsupp.ext fun i => ?_)
  have h1 := congrArg (fun y => (Module.Free.chooseBasis (Ainf l) (AK K)).repr y i) h
  simp only [map_smul, map_zero, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at h1 ⊢
  exact (mul_eq_zero.1 h1).resolve_left ha
theorem eq_zero_of_mul_pi (x : AK K) (h : x * inO K π = 0) : x = 0 := by
  obtain ⟨c, hc⟩ := dvd_l hπ
  refine eq_zero_of_inA_mul (a := (l : Ainf l)) (WittVector.p_nonzero l _) ?_
  rw [map_natCast, hc]
  linear_combination c * h
omit hπ in
variable (K) in

theorem complete_l : IsAdicComplete (Ideal.span {(l : AK K)}) (AK K) := by
  have h := GlobalTheory.HWL.TensorWitt.complete_tensor (Module.Free.chooseBasis (W0 K) ↥(OL K)) (l : Ainf l)
  let e : ↥(OL K) ⊗[W0 K] Ainf l ≃+* AK K := (Algebra.TensorProduct.comm (W0 K) ↥(OL K) (Ainf l)).toRingEquiv
  rw [← IsAdicComplete.congr_ringEquiv _ e, Ideal.map_span, Set.image_singleton] at h
  have e1 : e ((1 : ↥(OL K)) ⊗ₜ[W0 K] (l : Ainf l)) = (l : AK K) := map_natCast (inA K) l
  rwa [e1] at h
omit hπ hl in

theorem complete_of_le {A : Type*} [CommRing A] {I J : Ideal A} {N : ℕ} (h : I ^ (N + 1) ≤ J) (hJ : J ≤ I)
    [IsAdicComplete J A] : IsAdicComplete I A where
  haus' x hx := IsHausdorff.haus' (I := J) x fun n => by
    have := hx ((N + 1) * n)
    simp only [SModEq.zero, smul_eq_mul, Ideal.mul_top, pow_mul] at this ⊢
    exact Ideal.pow_right_mono h n this
  prec' f hf := by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hf ⊢
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := J) (fun n => f ((N + 1) * n)) fun {m n} hmn => by
      simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      have := hf (Nat.mul_le_mul_left (N + 1) hmn)
      rw [pow_mul] at this
      exact Ideal.pow_right_mono h m this
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hL
    refine ⟨L, fun n => ?_⟩
    have h1 := hf (m := n) (n := (N + 1) * n) (Nat.le_mul_of_pos_left n N.succ_pos)
    simpa using add_mem h1 (Ideal.pow_right_mono hJ n (hL n))
theorem complete_pi : IsAdicComplete (Ideal.span {inO K π}) (AK K) := by
  obtain ⟨n, hn⟩ := exists_l_dvd_pow hπ
  have := complete_l K
  refine complete_of_le (J := Ideal.span {(l : AK K)}) (N := n) ?_
    (Ideal.span_singleton_le_span_singleton.2 (dvd_l hπ))
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]
  simpa using map_dvd (inO K) hn
end Unif
theorem exists_unif : ∃ π : ↥(OL K), Irreducible π := IsDiscreteValuationRing.exists_irreducible _
instance : IsDomain (AK K) := by
  obtain ⟨π, hπ⟩ := exists_unif (K := K)
  have := complete_pi hπ
  have : Nontrivial (AK K) := (red K).domain_nontrivial
  have key : ∀ x : AK K, x ≠ 0 → ∃ n z, x = inO K π ^ n * z ∧ red K z ≠ 0 := fun x hx => by
    by_contra h
    push Not at h
    refine hx (GlobalTheory.Per.AinfComplete.eq_zero_of_haus (inO K π) x fun n => Ideal.mem_span_singleton.2 ?_)
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (ker_red hπ ▸ h n z hz : z ∈ Ideal.span {inO K π})
      exact ⟨w, by rw [hz, hw]; ring⟩
  have hreg : ∀ (n : ℕ) (z : AK K), inO K π ^ n * z = 0 → z = 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => exact fun z hz => eq_zero_of_mul_pi hπ z (ih _ (by rw [← hz]; ring))
  have : NoZeroDivisors (AK K) := ⟨fun {x y} h => by
    by_contra h0
    rw [not_or] at h0
    obtain ⟨n, z, rfl, hz⟩ := key x h0.1
    obtain ⟨m, w, rfl, hw⟩ := key y h0.2
    have h1 := hreg (n + m) (z * w) (by rw [← h]; ring)
    exact mul_ne_zero hz hw (by rw [← map_mul, h1, map_zero])⟩
  exact NoZeroDivisors.to_isDomain _
section Ker
variable {π : ↥(OL K)} (hπ : Irreducible π) {p : OCb l} (hp : p.untilt = intToOC K π)
def eta (π : ↥(OL K)) (p : OCb l) : AK K := inA K (WittVector.teichmuller l p) - inO K π
end Ker
end GlobalTheory.AinfK


