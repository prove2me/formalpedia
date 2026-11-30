-- Prove2me | Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:49:19.27336+00:00
-- url     : https://prove2.me/theorems/0efd55cd-39bb-4f27-9f2d-4563639a0339
-- title:
--   Exists Pow Eq Of Base Change
-- statement:
--   Definitions and structural lemmas for Exists Pow Eq Of Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPowEqOfBaseChange.lean

import Mathlib
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Theorems.hex_72.hex_54.Thm_GlobalTheory_TorusExt_add_val
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_d0.hex_5f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__944b82dcaa95
import Theorems.hex_7f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_scaleGen_isGen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_09.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gt
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_76.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_val
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_52.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_gt
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
section Cocycle
variable {X U : Type} [AddCommGroup X] [CommGroup U]
structure IsSymmCocycle (c : X → X → U) : Prop where
  zero : ∀ x, c 0 x = 1
  symm : ∀ x y, c x y = c y x
  coc : ∀ x y z, c (x + y) z * c x y = c x (y + z) * c y z
@[ext] structure CocycleExt {c : X → X → U} (hc : IsSymmCocycle c) where

  u : U

  x : X
instance {c : X → X → U} (hc : IsSymmCocycle c) : AddCommGroup (CocycleExt hc) :=
  letI : Add (CocycleExt hc) := ⟨fun a b => ⟨a.u * b.u * (c a.x b.x)⁻¹, a.x + b.x⟩⟩
  letI : Zero (CocycleExt hc) := ⟨⟨1, 0⟩⟩
  letI : Neg (CocycleExt hc) := ⟨fun a => ⟨a.u⁻¹ * c (-a.x) a.x, -a.x⟩⟩
  { add_assoc := fun a b d => CocycleExt.ext (by
      show a.u * b.u * (c a.x b.x)⁻¹ * d.u * (c (a.x + b.x) d.x)⁻¹ =
        a.u * (b.u * d.u * (c b.x d.x)⁻¹) * (c a.x (b.x + d.x))⁻¹
      have e := congrArg Additive.ofMul (hc.coc a.x b.x d.x)
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv] at e ⊢
      linear_combination (norm := abel) -e) (add_assoc _ _ _)
    zero_add := fun a => CocycleExt.ext (by
      show 1 * a.u * (c 0 a.x)⁻¹ = a.u
      rw [hc.zero]; simp) (zero_add _)
    add_zero := fun a => CocycleExt.ext (by
      show a.u * 1 * (c a.x 0)⁻¹ = a.u
      rw [hc.symm, hc.zero]; simp) (add_zero _)
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun a => CocycleExt.ext (by
      show a.u⁻¹ * c (-a.x) a.x * a.u * (c (-a.x) a.x)⁻¹ = 1
      rw [mul_right_comm a.u⁻¹]; simp) (neg_add_cancel _)
    add_comm := fun a b => CocycleExt.ext (by
      show a.u * b.u * (c a.x b.x)⁻¹ = b.u * a.u * (c b.x a.x)⁻¹
      rw [hc.symm, mul_comm a.u]) (add_comm _ _) }
end Cocycle
section Division
variable {S : Scheme.{0}} {k : Type} [Field k] [IsAlgClosed k] (t : Spec (CommRingCat.of k) ⟶ S)
end Division
section Values
variable {X Y Z : Scheme.{0}} {L : LB X} {K K' : Type} [Fintype K] [Fintype K']
theorem val_scaleGen {φ : K → (Y ⟶ X)} {ε : K → ℤ} (c : Γ(Y, ⊤)ˣ) (t : LB.Gen (LB.LinComb L φ ε)) (r : Z ⟶ Y) {z : Z}
    {J : (Z ⟶ X) → L.ι} (hJ : Good L z J) : val (scaleGen c t) r z J = gm r z ⊤ c * val t r z J :=
  (map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_res r z le_top (hJ.mem φ r) c) rfl)
theorem oneGen_isGen : (LB.oneGen L (Y := Y)).IsGen :=
  fun _ _ => (map_one _).trans ((congrArg₂ (· * ·) (Fintype.prod_empty _) (map_one _)).trans (_root_.mul_one _)).symm
variable {F : Type} [Field F]
def stalkConst (y : Sp F) : F →+* (Sp F).presheaf.stalk y :=
  ((Sp F).presheaf.germ ⊤ y trivial).hom.comp (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom
theorem stalkConst_surjective (y : Sp F) : Function.Surjective (stalkConst y) := fun a => by
  obtain ⟨U, hU, f, rfl⟩ := (Sp F).presheaf.exists_germ_eq a
  obtain rfl : U = ⊤ := eq_top_iff.2 fun z _ => (Subsingleton.elim (α := PrimeSpectrum F) y z) ▸ hU
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of F)).inv).2 f
  exact ⟨x, rfl⟩
def stalkUnits (y : Sp F) : Fˣ ≃* ((Sp F).presheaf.stalk y)ˣ :=
  Units.mapEquiv (RingEquiv.ofBijective (stalkConst y) ⟨(stalkConst y).injective, stalkConst_surjective y⟩).toMulEquiv
theorem gm_unitOn (y : Sp F) (u : Fˣ) : gm (𝟙 (Sp F)) y ⊤ (unitOn u) = stalkUnits y u :=
  Units.ext (gm_val _ y ⊤ trivial _)
theorem gs_eq_stalkConst (x : Sp F ⟶ X) (y : Sp F) {U : X.Opens} (h : ⊤ ≤ x ⁻¹ᵁ U) (f : Γ(X, U)) :
    gs x y U f = stalkConst y (valF x U f) := by
  rw [valF, dif_pos h, gs_eq x y U (h trivial)]
  show _ = ((Sp F).presheaf.germ ⊤ y trivial).hom ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom
    ((Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom _))
  rw [Iso.hom_inv_id_apply]
  exact (TopCat.Presheaf.germ_res_apply (Sp F).presheaf (homOfLE h) y trivial _).symm
end Values
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
def IsTorusPtF (g : GtPtF D F) (t : D.X → F) : Prop :=
  g.b = DegPre.zeroF D F ∧ ∀ χ j, LB.Coh D.P.L (DegPre.gtφ D F g.b χ) j →
    ⊤ ≤ LB.wchart D.P.L (DegPre.gtφ D F g.b χ) j → valF (𝟙 (Sp F)) _ ((g.s χ).s j).val = t χ
theorem pt_eq (y y' : (TF (R := R) F).left) : y = y' := Subsingleton.elim (α := PrimeSpectrum F) y y'
theorem isTorusPtF_iff_val (g : GtPtF D F) (t : D.X → F) : IsTorusPtF g t ↔
    g.b = 1 ∧ ∀ χ y J, Good D.P.L y J → (charVal g χ y J).val = stalkConst (F := F) y (t χ) := by
  have key : ∀ χ (y : (TF (R := R) F).left) j (hj : ⊤ ≤ LB.wchart D.P.L (DegPre.gtφ D F g.b χ) j),
      (gm (𝟙 (TF (R := R) F).left) y (LB.wchart D.P.L (DegPre.gtφ D F g.b χ) j) ((g.s χ).s j)).val =
        stalkConst (F := F) y (valF (𝟙 (Sp F)) _ ((g.s χ).s j).val) := fun χ y j hj =>
    (gs_unit (𝟙 (Sp F)) y _ (hj trivial) _).symm.trans (gs_eq_stalkConst (𝟙 (Sp F)) y (U := LB.wchart D.P.L (DegPre.gtφ D F g.b χ) j) hj _)
  refine and_congr Iff.rfl ⟨fun h χ y J hJ => ?_, fun h χ j hc hj => ?_⟩
  · have hj : ⊤ ≤ LB.wchart D.P.L (DegPre.gtφ D F g.b χ) (fun k => J (𝟙 _ ≫ DegPre.gtφ D F g.b χ k)) :=
      fun z _ => pt_eq y z ▸ hJ.mem (DegPre.gtφ D F g.b χ) (𝟙 _)
    exact (key χ y _ hj).trans (congrArg _ (h χ _ (fun a b e => congrArg (fun q => J (𝟙 _ ≫ q)) e) hj))
  · let y : (TF (R := R) F).left := IsLocalRing.closedPoint F
    obtain ⟨J, hJ, e⟩ := exists_good D.P.L D.P.isLB y _ j hc fun k => Set.mem_iInter.1 (hj (trivial : y ∈ ⊤)) k
    refine (stalkConst (F := F) y).injective ((key χ y j hj).symm.trans (Eq.trans ?_ (h χ y J hJ)))
    exact congrArg Units.val (val_of (g.s χ) _ y J j fun k => by rw [Category.id_comp]; exact e k).symm
theorem IsTorusPtF.unique {g g' : GtPtF D F} {t : D.X → F} (h : IsTorusPtF g t) (h' : IsTorusPtF g' t) : g = g' := by
  obtain ⟨b, v⟩ := (isTorusPtF_iff_val _ _).1 h
  obtain ⟨b', v'⟩ := (isTorusPtF_iff_val _ _).1 h'
  exact gt_ext_val (b.trans b'.symm) fun χ y J hJ => Units.ext ((v χ y J hJ).trans (v' χ y J hJ).symm)
theorem formEq_gt_one (χ : D.X) : FormEq (K := PEmpty) PEmpty.elim PEmpty.elim
    (DegPre.gtφ D F (1 : TF (R := R) F ⟶ D.P.A) χ) DegPre.gtε :=
  fun U _ h => by rw [prod_gt, _root_.mul_one]; simp
theorem exists_isTorusPtF (t : Multiplicative D.X →* Fˣ) :
    ∃ g : GtPtF D F, IsTorusPtF g fun χ => t (Multiplicative.ofAdd χ) := by
  have vv : ∀ χ (y : (TF (R := R) F).left) J, Good D.P.L y J →
      val (scaleGen (unitOn (t (Multiplicative.ofAdd χ))) (LB.oneGen D.P.L (Y := (TF (R := R) F).left)))
        (𝟙 (TF (R := R) F).left) y J =
        stalkUnits (F := F) y (t (Multiplicative.ofAdd χ)) := fun χ y J hJ =>
    (val_scaleGen _ _ _ hJ).trans ((congrArg₂ (· * ·) rfl (val_one _)).trans ((_root_.mul_one _).trans (gm_unitOn y _)))
  obtain ⟨g, hb, hv⟩ := exists_gt (D := D) (F := F) 1 (K := PEmpty) (φ := fun _ => PEmpty.elim) (ε := PEmpty.elim)
    (fun χ => scaleGen (unitOn (t (Multiplicative.ofAdd χ))) (LB.oneGen D.P.L))
    (fun _ => scaleGen_isGen _ _ oneGen_isGen) formEq_gt_one
    (fun y J hJ => (vv 0 y J hJ).trans (by rw [ofAdd_zero, map_one, map_one])) (fun χ χ' y J hJ => by
      have C : IsCub (th D (T := TF (R := R) F) y J) := isCub_cubV D.cub hJ
      rw [C.face₃, _root_.mul_one, vv _ y J hJ, vv _ y J hJ, vv _ y J hJ, ofAdd_add, map_mul]
      exact map_mul (stalkUnits (F := F) y) _ _)
  exact ⟨g, (isTorusPtF_iff_val _ _).2 ⟨hb, fun χ y J hJ => congrArg Units.val ((hv χ y J hJ).trans (vv χ y J hJ))⟩⟩
theorem IsTorusPtF.add {g g' : GtPtF D F} {t t' : D.X → F} (h : IsTorusPtF g t) (h' : IsTorusPtF g' t') :
    IsTorusPtF (g + g') (t * t') := by
  obtain ⟨b, v⟩ := (isTorusPtF_iff_val _ _).1 h
  obtain ⟨b', v'⟩ := (isTorusPtF_iff_val _ _).1 h'
  refine (isTorusPtF_iff_val _ _).2 ⟨by rw [add_b, b, b', _root_.mul_one], fun χ y J hJ => ?_⟩
  have C : IsCub (th D (T := TF (R := R) F) y J) := isCub_cubV D.cub hJ
  have e := add_val g g' χ hJ
  rw [b', C.face₃, _root_.mul_one] at e
  rw [e, Units.val_mul, v χ y J hJ, v' χ y J hJ]
  exact (map_mul (stalkConst (F := F) y) _ _).symm
def torusPt (D : DegPre R) (F : Type) [Field F] [Algebra (FractionRing R) F] :
    Additive (Multiplicative D.X →* Fˣ) →+ GtPtF D F :=
  AddMonoidHom.mk' (fun t => (exists_isTorusPtF t.toMul).choose) fun t t' =>
    (exists_isTorusPtF (t + t').toMul).choose_spec.unique
      ((exists_isTorusPtF t.toMul).choose_spec.add (exists_isTorusPtF t'.toMul).choose_spec)
section Action
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X] (hG : GlobalFnsSt) (oa : D.OAct O)
end Action
section Divisible
variable [IsAlgClosed F] {n : ℕ}
end Divisible
end GlobalTheory.TorusExt


