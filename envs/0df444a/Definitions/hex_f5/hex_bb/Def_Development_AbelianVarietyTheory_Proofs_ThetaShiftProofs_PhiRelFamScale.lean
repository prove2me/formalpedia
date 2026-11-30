-- Prove2me | Definitions.hex_f5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PhiRelFamScale
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PhiRelFamScale
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:58:18.298417+00:00
-- url     : https://prove2.me/theorems/f5bb15a8-c214-553c-baf3-c2f9987a7166
-- title:
--   Phi Rel Fam Scale
-- statement:
--   Definitions and structural lemmas for Phi Rel Fam Scale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PhiRelFamScale.lean

import Mathlib
import Definitions.hex_22.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_QkRelQkScaleEquiv
import Theorems.hex_7d.hex_31.Thm_GlobalTheory_TauTwist_IsScalarForm_nsmul_left
import Theorems.hex_35.hex_11.Thm_GlobalTheory_TauTwist_IsScalarForm_nsmul_right
import Theorems.hex_b1.hex_56.Thm_GlobalTheory_TauTwist_unitAt_spMap
import Theorems.hex_b0.hex_19.Thm_GlobalTheory_TauTwist_val_powGen
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_ea.hex_7e.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_res_res__b0a8af1c3378
import Theorems.hex_7f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_scaleGen_isGen
import Theorems.hex_ba.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_famMult
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TauTwist
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusExt
section Sections
variable {X Y Z : Scheme.{0}} {L : LB X} {K K₁ K₂ K₃ : Type} [Fintype K] [Fintype K₁] [Fintype K₂] [Fintype K₃]
def scaleSec {M : LB Y} (c : Γ(Y, ⊤)ˣ) (s : LB.Sec M) : LB.Sec M where
  f j := (res (le_top : M.U j ≤ ⊤) c).val * s.f j
  compat i j := by
    have e : ∀ {W W' : Y.Opens} (h : W' ≤ W), (Y.presheaf.map (homOfLE h).op).hom (res (le_top : W ≤ ⊤) c).val =
        (res (le_top : W' ≤ ⊤) c).val := fun h => congrArg Units.val (res_res' _ _ c)
    rw [map_mul, map_mul, s.compat i j, e, e, mul_left_comm]
theorem sval_scaleSec {φ : K → (Y ⟶ X)} {ε : K → ℤ} (c : Γ(Y, ⊤)ˣ) (s : LB.Sec (LB.LinComb L φ ε)) (r : Z ⟶ Y) {z : Z}
    {J : (Z ⟶ X) → L.ι} (hJ : Good L z J) : sval (scaleSec c s) r z J = (gm r z ⊤ c).val * sval s r z J :=
  (gs_mul r z _ (hJ.mem φ r) _ _).trans (congrArg₂ (· * ·) ((gs_unit r z _ (hJ.mem φ r) _).trans
    (congrArg Units.val (gm_res r z le_top (hJ.mem φ r) c))) rfl)
variable {F : Type} [Field F]
def constUnit (p : Y ⟶ Sp F) (a : Fˣ) : Γ(Y, ⊤)ˣ := pullU p ⊤ (unitOn a)
theorem gm_constUnit (p : Y ⟶ Sp F) (a : Fˣ) (r : Z ⟶ Y) (z : Z) : gm r z ⊤ (constUnit p a) = unitAt (r ≫ p) z a :=
  gm_pull r p z ⊤ trivial (unitOn a)
theorem secRel_scale (hL : L.IsLB) (p : Y ⟶ Sp F) {h : Y ⟶ Y} (hp : h ≫ p = p) {e : Sp F ⟶ Y} (he : e ≫ p = 𝟙 _)
    {φ₁ : K₁ → (Y ⟶ X)} {ε₁ : K₁ → ℤ} {φ₂ : K₂ → (Y ⟶ X)} {ε₂ : K₂ → ℤ} {φ₃ : K₃ → (Y ⟶ X)} {ε₃ : K₃ → ℤ}
    {φ : K → (Sp F ⟶ X)} {ε : K → ℤ} (s₁ : LB.Sec (LB.LinComb L φ₁ ε₁)) (s₂ : LB.Sec (LB.LinComb L φ₂ ε₂))
    {v v' : LB.Gen (LB.LinComb L φ ε)} {a b c : Fˣ} (habc : a = b * c)
    (hv : ∀ y J, Good L y J → val v' (𝟙 _) y J = unitAt (𝟙 _) y c * val v (𝟙 _) y J)
    (H : ∀ u : LB.Gen (LB.LinComb L φ₃ ε₃), u.IsGen → LB.Gen.Corr L _ _ _ _ (LB.pullGen L _ _ u e) v →
      GeneratorPullback.SecRel L φ₁ ε₁ s₁ φ₂ ε₂ s₂ h φ₃ ε₃ u)
    (u : LB.Gen (LB.LinComb L φ₃ ε₃)) (hu : u.IsGen) (hc : LB.Gen.Corr L _ _ _ _ (LB.pullGen L _ _ u e) v') :
    GeneratorPullback.SecRel L φ₁ ε₁ (scaleSec (constUnit p a) s₁) φ₂ ε₂ (scaleSec (constUnit p b) s₂) h φ₃ ε₃ u := by
  have H₀ := (secRel_iff hL _ _ _ _ _ _ _ _ _ _).1 (H (scaleGen (constUnit p c⁻¹) u) (scaleGen_isGen _ _ hu)
    (corr_of_val hL fun y J hJ => by
      have e₁ := (val_pull hJ _ _ _).symm.trans ((val_corr hJ hc (𝟙 _)).trans (hv y J hJ))
      rw [val_pull hJ, val_scaleGen _ _ _ hJ, gm_constUnit, e₁, Category.assoc, he, Category.id_comp, map_inv,
        inv_mul_cancel_left]))
  refine (secRel_iff hL _ _ _ _ _ _ _ _ _ _).2 fun y J hJ => ?_
  rw [sval_scaleSec _ _ _ hJ, sval_scaleSec _ _ _ hJ, H₀ _ _ y J hJ, val_scaleGen _ _ _ hJ, gm_constUnit, gm_constUnit,
    gm_constUnit, Category.assoc, hp, habc, map_mul, map_inv, Units.val_mul, Units.val_mul]
  have := (unitAt (𝟙 Y ≫ p) y c).mul_inv
  linear_combination ((unitAt (𝟙 Y ≫ p) y b).val * sval s₂ (𝟙 Y ≫ h) y J * (val u (𝟙 Y) y J).val) * this
end Sections
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {ψ : PsiFam D} {hψ : ∀ χ, (ψ χ).IsGen}
  {F : Type} [Field F] [Algebra (FractionRing R) F]
  {O : Type} [CommRing O] [StarRing O] [Module O D.X] {w : O} {t : D.X → D.X → (FractionRing R)ˣ} {k : ℕ}
  {r : D.X → D.X → Fˣ}
def famScale (hw : w + star w = 1) (ht : IsScalarForm O t) (hq : PsiRel D ψ fun y => t y (w • y))
    (hr : IsRootForm O k t r) (hψ : ∀ χ, (ψ χ).IsGen) (s : Fam D F k) : Fam (withPsi D ψ hψ) F k where
  s α := scaleSec (constUnit (fst (TF (R := R) F) D.P.A).left (r α (w • α))) (s.s α)
  fe mu α := by
    refine secRel_scale D.P.isLB (fst (TF (R := R) F) D.P.A).left
      (congrArg (fun q => q.left) (lift_fst _ _ : DegPre.trF D F mu ≫ _ = _))
      (congrArg (fun q => q.left) (lift_fst _ _ : DegPre.zF D F ≫ _ = _)) _ _
      (c := Units.map (algebraMap (FractionRing R) F).toMonoidHom (t mu α * t mu (w • mu) ^ k)) ?_
      (fun y J hJ => ?_) (s.fe mu α)
    · rw [hr.1.refine_add hw, map_mul, map_pow, ← hr.2, ← hr.2, smul_comm w k mu, hr.1.nsmul_left, hr.1.nsmul_right,
        hr.1.nsmul_right, hr.1.symm α mu]
      ac_rfl
    · have key : ∀ (y : (TF (R := R) F).left) J, Good D.P.L y J →
          val (DegPre.famMult (withPsi D ψ hψ) F k mu α) (𝟙 (TF (R := R) F) :).left y J =
          unitAt ((𝟙 (TF (R := R) F) :).left ≫ jFK (R := R) F) y (t mu α * t mu (w • mu) ^ k) *
            val (DegPre.famMult D F k mu α) (𝟙 (TF (R := R) F) :).left y J := fun y J hJ => by
        rw [val_famMult (D := D) (𝟙 (TF (R := R) F)) hJ k mu α]
        refine (val_famMult (D := withPsi D ψ hψ) (𝟙 (TF (R := R) F)) hJ k mu α).trans ?_
        refine (congrArg₂ (· * ·) (hq.val_tau (ht.refine_add hw mu α) _ hJ) (congrArg₂ (· * ·)
          ((val_powGen _ _ _ _ _).trans (congrArg (· ^ k) (hq mu _ _ y J hJ))) rfl)).trans ?_
        rw [map_mul, map_pow, mul_pow, val_powGen (D.psi mu), _root_.mul_assoc (_ ^ k), _root_.mul_mul_mul_comm]
        rfl
      exact (key y J hJ).trans (congrArg₂ (· * ·) (unitAt_spMap _ (algebraMap (FractionRing R) F) y _) rfl)
variable (hw : w + star w = 1) (ht : IsScalarForm O t) (hq : PsiRel D ψ fun y => t y (w • y)) (hr : IsRootForm O k t r)
include hw ht hq hr
end GlobalTheory.TauTwist


