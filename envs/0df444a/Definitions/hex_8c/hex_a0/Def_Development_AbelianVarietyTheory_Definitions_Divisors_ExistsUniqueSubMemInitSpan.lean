-- Prove2me | Definitions.hex_8c.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueSubMemInitSpan
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueSubMemInitSpan
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T16:25:17.72013+00:00
-- url     : https://prove2.me/theorems/8ca0c8da-4def-5d6f-ae6d-c96e2bdc30ac
-- title:
--   Exists Unique Sub Mem Init Span
-- statement:
--   Definitions and structural lemmas for Exists Unique Sub Mem Init Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsUniqueSubMemInitSpan.lean

import Mathlib
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_44.hex_29.Thm_GlobalTheory_FlagMod_le_preimage_inf
import Theorems.hex_5f.hex_d3.Thm_GlobalTheory_FlagMod_vec_chg
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
namespace GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
section Tri
variable {R : Type} [CommRing R] {m : ℕ}
theorem tri_mul_diag {B B' : Matrix (Fin m) (Fin m) R} (h : B.BlockTriangular id) (h' : B'.BlockTriangular id)
    (i : Fin m) : (B * B') i i = B i i * B' i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with e | e
    · rw [h e, zero_mul]
    · rw [h' e, mul_zero]
  · simp
variable {N : Type} [AddCommGroup N] [Module R N]
def initSpan (R : Type) [CommRing R] [Module R N] (v : Fin m → N) (i : ℕ) : Submodule R N :=
  Submodule.span R (v '' {j | (j : ℕ) < i})
end Tri
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
structure Frames (Y : Model Xo c β) {Z : Scheme.{0}} (π : Z ⟶ Y.X) where
  J : Type
  U : J → Z.Opens
  cover : ⨆ k, U k = ⊤
  M : J → GChart Y
  le : ∀ k, U k ≤ π ⁻¹ᵁ (M k).U
  u : ∀ (k : J) (σ : E →+* ℂ), Matrix (Fin (M k).n) (Fin (Dw.mult σ)) Γ(Z, U k)
  split : ∀ k σ, ∃ w : Matrix (Fin (Dw.mult σ)) (Fin (M k).n) Γ(Z, U k), w * u k σ = 1
  tri : ∀ k k' σ, ∃ B : Matrix (Fin (Dw.mult σ)) (Fin (Dw.mult σ)) Γ(Z, U k ⊓ U k'), B.BlockTriangular id ∧
    (chg (M k).toMChart (M k').toMChart).map
        (π.appLE ((M k).U ⊓ (M k').U) (U k ⊓ U k') (inf_le_inf (le k) (le k'))).hom *
      (u k' σ).map (resG Z inf_le_right) = (u k σ).map (resG Z inf_le_left) * B
namespace Frames
variable {Z : Scheme.{0}} {π : Z ⟶ Y.X} (F : Frames Y π) {S S' : Type} [CommRing S] [CommRing S']
theorem inM {k : F.J} {z : Sp S ⟶ Z} (hz : ⊤ ≤ z ⁻¹ᵁ F.U k) {x : Sp S ⟶ Y.X} (hx : z ≫ π = x) :
    ⊤ ≤ x ⁻¹ᵁ (F.M k).U := hx ▸ le_preimage_map π (F.le k) hz
def uAt (k : F.J) (z : Sp S ⟶ Z) (hz : ⊤ ≤ z ⁻¹ᵁ F.U k) (σ : E →+* ℂ) :
    Matrix (Fin (F.M k).n) (Fin (Dw.mult σ)) S := (F.u k σ).map (ev z _ hz)
def vecAt (k : F.J) (z : Sp S ⟶ Z) (hz : ⊤ ≤ z ⁻¹ᵁ F.U k) {x : Sp S ⟶ Y.X} (hx : z ≫ π = x) (σ : E →+* ℂ)
    (i : Fin (Dw.mult σ)) : TanM x Y.t.G :=
  vec (F.M k).toMChart x (F.inM hz hx) (fun j => F.uAt k z hz σ j i)
theorem sum_vecAt (k : F.J) (z : Sp S ⟶ Z) (hz : ⊤ ≤ z ⁻¹ᵁ F.U k) {x : Sp S ⟶ Y.X} (hx : z ≫ π = x) (σ : E →+* ℂ)
    (a : Fin (Dw.mult σ) → S) : ∑ i, a i • F.vecAt k z hz hx σ i =
      vec (F.M k).toMChart x (F.inM hz hx) ((F.uAt k z hz σ).mulVec a) := by
  simp only [vecAt, ← map_smul, ← map_sum]
  congr 1
  funext j
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, _root_.mul_comm]
theorem uAt_split (k : F.J) (z : Sp S ⟶ Z) (hz : ⊤ ≤ z ⁻¹ᵁ F.U k) (σ : E →+* ℂ) :
    ∃ w : Matrix (Fin (Dw.mult σ)) (Fin (F.M k).n) S, w * F.uAt k z hz σ = 1 := by
  obtain ⟨w, hw⟩ := F.split k σ
  exact ⟨w.map (ev z _ hz), by rw [uAt, ← Matrix.map_mul, hw, Matrix.map_one _ (map_zero _) (map_one _)]⟩
theorem linearIndependent_vecAt (k : F.J) (z : Sp S ⟶ Z) (hz : ⊤ ≤ z ⁻¹ᵁ F.U k) {x : Sp S ⟶ Y.X} (hx : z ≫ π = x)
    (σ : E →+* ℂ) : LinearIndependent S (F.vecAt k z hz hx σ) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  rw [sum_vecAt, LinearEquiv.map_eq_zero_iff] at ha
  obtain ⟨w, hw⟩ := F.uAt_split k z hz σ
  have := congrArg w.mulVec ha
  rw [Matrix.mulVec_mulVec, hw, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  exact congrFun this
def B (k k' : F.J) (σ : E →+* ℂ) : Matrix (Fin (Dw.mult σ)) (Fin (Dw.mult σ)) Γ(Z, F.U k ⊓ F.U k') :=
  (F.tri k k' σ).choose
theorem B_tri (k k' : F.J) (σ : E →+* ℂ) : (F.B k k' σ).BlockTriangular id := (F.tri k k' σ).choose_spec.1
theorem B_map_tri (k k' : F.J) (σ : E →+* ℂ) (f : Γ(Z, F.U k ⊓ F.U k') →+* S) :
    ((F.B k k' σ).map f).BlockTriangular id := fun i j h => by
  rw [Matrix.map_apply, F.B_tri k k' σ h, map_zero]
theorem chg_uAt (k k' : F.J) (z : Sp S ⟶ Z) (hz : ⊤ ≤ z ⁻¹ᵁ F.U k) (hz' : ⊤ ≤ z ⁻¹ᵁ F.U k')
    (hh : ⊤ ≤ z ⁻¹ᵁ (F.U k ⊓ F.U k')) {x : Sp S ⟶ Y.X} (hx : z ≫ π = x)
    (hM : ⊤ ≤ x ⁻¹ᵁ ((F.M k).U ⊓ (F.M k').U)) (σ : E →+* ℂ) :
    (chg (F.M k).toMChart (F.M k').toMChart).map (ev x _ hM) * F.uAt k' z hz' σ =
      F.uAt k z hz σ * (F.B k k' σ).map (ev z _ hh) := by
  subst hx
  have e := congrArg (fun A => Matrix.map A (ev z _ hh)) (F.tri k k' σ).choose_spec.2
  have e' := (Matrix.map_mul (f := ev z _ hh)).symm.trans (e.trans (Matrix.map_mul (f := ev z _ hh)))
  convert e' using 2
  · ext i j; exact (ev_appLE z π _ hh hM _).symm
  · ext i j; exact (ev_res z _ hh hz' _).symm
  · ext i j; exact (ev_res z _ hh hz _).symm
  · rfl
theorem vecAt_eq_sum (k k' : F.J) (z : Sp S ⟶ Z) (hz : ⊤ ≤ z ⁻¹ᵁ F.U k) (hz' : ⊤ ≤ z ⁻¹ᵁ F.U k')
    (hh : ⊤ ≤ z ⁻¹ᵁ (F.U k ⊓ F.U k')) {x : Sp S ⟶ Y.X} (hx : z ≫ π = x) (σ : E →+* ℂ) (i : Fin (Dw.mult σ)) :
    F.vecAt k' z hz' hx σ i = ∑ j, (F.B k k' σ).map (ev z _ hh) j i • F.vecAt k z hz hx σ j := by
  have hM := le_preimage_inf (F.inM hz hx) (F.inM hz' hx)
  rw [sum_vecAt, vecAt, ← vec_chg (F.M k).toMChart (F.M k').toMChart x (F.inM hz hx) (F.inM hz' hx) hM]
  congr 1
  funext j
  exact congrFun (congrFun (F.chg_uAt k k' z hz hz' hh hx hM σ) j) i
theorem B_map_mul (k k' k'' : F.J) (z : Sp S ⟶ Z) (h₁ : ⊤ ≤ z ⁻¹ᵁ (F.U k ⊓ F.U k'))
    (h₂ : ⊤ ≤ z ⁻¹ᵁ (F.U k' ⊓ F.U k'')) (h₃ : ⊤ ≤ z ⁻¹ᵁ (F.U k ⊓ F.U k'')) (σ : E →+* ℂ) :
    (F.B k k' σ).map (ev z _ h₁) * (F.B k' k'' σ).map (ev z _ h₂) = (F.B k k'' σ).map (ev z _ h₃) := by
  have a := le_preimage_mono inf_le_left h₁
  have b := le_preimage_mono inf_le_right h₁
  have d := le_preimage_mono inf_le_right h₂
  ext j i
  have e := F.vecAt_eq_sum k' k'' z b d h₂ rfl σ i
  rw [F.vecAt_eq_sum k k'' z a d h₃ rfl σ i] at e
  simp only [F.vecAt_eq_sum k k' z a b h₁ rfl σ, Finset.smul_sum, smul_smul] at e
  rw [Finset.sum_comm] at e
  simp only [← Finset.sum_smul] at e
  have := (Fintype.linearIndependent_iffₛ.1 (F.linearIndependent_vecAt k z a rfl σ)) _ _ e j
  rw [this, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => _root_.mul_comm _ _
theorem B_map_self (k : F.J) (z : Sp S ⟶ Z) (h : ⊤ ≤ z ⁻¹ᵁ (F.U k ⊓ F.U k)) (σ : E →+* ℂ) :
    (F.B k k σ).map (ev z _ h) = 1 := by
  have a := le_preimage_mono inf_le_left h
  ext j i
  have e := F.vecAt_eq_sum k k z a a h rfl σ i
  refine ((Fintype.linearIndependent_iffₛ.1 (F.linearIndependent_vecAt k z a rfl σ))
    (fun j => (1 : Matrix _ _ S) j i) (fun j => (F.B k k σ).map (ev z _ h) j i) ?_ j).symm
  rw [← e]
  simp [Matrix.one_apply]
theorem ev_B_diag_mul (k k' k'' : F.J) (z : Sp S ⟶ Z) (h₁ : ⊤ ≤ z ⁻¹ᵁ (F.U k ⊓ F.U k'))
    (h₂ : ⊤ ≤ z ⁻¹ᵁ (F.U k' ⊓ F.U k'')) (h₃ : ⊤ ≤ z ⁻¹ᵁ (F.U k ⊓ F.U k'')) (σ : E →+* ℂ) (i : Fin (Dw.mult σ)) :
    ev z _ h₁ (F.B k k' σ i i) * ev z _ h₂ (F.B k' k'' σ i i) = ev z _ h₃ (F.B k k'' σ i i) :=
  (tri_mul_diag (F.B_map_tri k k' σ _) (F.B_map_tri k' k'' σ _) i).symm.trans
    (congrFun (congrFun (F.B_map_mul k k' k'' z h₁ h₂ h₃ σ) i) i)
theorem isUnit_B_diag (k k' : F.J) (σ : E →+* ℂ) (i : Fin (Dw.mult σ)) : IsUnit (F.B k k' σ i i) := by
  refine IsUnit.of_mul_eq_one (resG Z (le_inf inf_le_right inf_le_left) (F.B k' k σ i i)) (ext_ev fun S _ z hz => ?_)
  have h₂ : ⊤ ≤ z ⁻¹ᵁ (F.U k' ⊓ F.U k) := le_preimage_mono (le_inf inf_le_right inf_le_left) hz
  have h₃ : ⊤ ≤ z ⁻¹ᵁ (F.U k ⊓ F.U k) := le_preimage_mono (le_inf inf_le_left inf_le_left) hz
  rw [map_mul, ev_res z _ hz h₂, F.ev_B_diag_mul k k' k z hz h₂ h₃, map_one]
  exact (congrFun (congrFun (F.B_map_self k z h₃ σ) i) i).trans (Matrix.one_apply_eq i)
def T (k k' : F.J) : Ix Dw → Γ(Z, F.U k ⊓ F.U k')ˣ
  | none => Units.map (π.appLE ((F.M k).U ⊓ (F.M k').U) (F.U k ⊓ F.U k') (inf_le_inf (F.le k) (F.le k'))).hom.toMonoidHom
      (thUnit (F.M k) (F.M k'))
  | some p => (F.isUnit_B_diag k k' p.1 p.2).unit
def TAt (k k' : F.J) (z : Sp S ⟶ Z) (h : ⊤ ≤ z ⁻¹ᵁ (F.U k ⊓ F.U k')) (ix : Ix Dw) : Sˣ :=
  Units.map (ev z _ h).toMonoidHom (F.T k k' ix)
def line (ix : Ix Dw) : LB Z := ⟨F.J, F.U, fun k k' => F.T k k' ix⟩
def gr (σ : E →+* ℂ) (i : Fin (Dw.mult σ)) : LB Z := F.line (some ⟨σ, i⟩)
open Classical in

def LL (e : Ix Dw → ℤ) : LB Z := ⟨F.J, F.U, fun k k' => ∏ ix, F.T k k' ix ^ (-e ix)⟩
def de : LB Z := GlobalTheory.CechPic.dual (F.line none)
def detOm : LB Z := ⟨F.J, F.U, fun k k' => (Units.map
  (π.appLE ((F.M k).U ⊓ (F.M k').U) (F.U k ⊓ F.U k') (inf_le_inf (F.le k) (F.le k'))).hom.toMonoidHom
    (detChg (F.M k).toMChart (F.M k').toMChart))⁻¹⟩
def step (z : Sp S ⟶ Z) {x : Sp S ⟶ Y.X} (_hx : z ≫ π = x) (σ : E →+* ℂ) (i : ℕ) : Submodule S (TanM x Y.t.G) where
  carrier := {v | ∀ (S' : Type) [CommRing S'] (φ : S →+* S') (x' : Sp S' ⟶ Y.X) (e : spMap φ ≫ x = x') (k : F.J)
    (z' : Sp S' ⟶ Z) (_ : spMap φ ≫ z = z') (hz' : ⊤ ≤ z' ⁻¹ᵁ F.U k) (hx' : z' ≫ π = x'),
    tanPull φ e v ∈ initSpan S' (F.vecAt k z' hz' hx' σ) i}
  zero_mem' := fun S' _ φ x' e k z' _ hz' hx' => by rw [map_zero]; exact Submodule.zero_mem _
  add_mem' := fun hu hv S' _ φ x' e k z' ez hz' hx' => by
    rw [map_add]; exact Submodule.add_mem _ (hu S' φ x' e k z' ez hz' hx') (hv S' φ x' e k z' ez hz' hx')
  smul_mem' := fun a v hv S' _ φ x' e k z' ez hz' hx' => by
    rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ (hv S' φ x' e k z' ez hz' hx')
end Frames
end GlobalTheory.FlagMod


