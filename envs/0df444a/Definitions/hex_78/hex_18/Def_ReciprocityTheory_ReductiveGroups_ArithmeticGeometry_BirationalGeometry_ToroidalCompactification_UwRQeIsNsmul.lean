-- Prove2me | Definitions.hex_78.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UwRQeIsNsmul
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UwRQeIsNsmul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T08:36:52.890844+00:00
-- url     : https://prove2.me/theorems/78189033-1263-4a8c-879b-503054c659d1
-- title:
--   Uw RQe Is Nsmul
-- statement:
--   Definitions and structural lemmas for Uw RQe Is Nsmul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/UwRQeIsNsmul.lean

import Definitions.hex_1f.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_QkExtExistsSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_1b.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_pullGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
theorem uwRQe_gen {X : Scheme.{0}} {L : LB X} (hL : L.IsLB) {Y Y' : Scheme.{0}} {K : Type} [Fintype K]
    {φ : K → (Y ⟶ X)} {φ' : K → (Y' ⟶ X)} {ε : K → ℤ} (g : Y' ⟶ Y) (hφ : ∀ k, φ' k = g ≫ φ k)
    (t : LB.Gen (LB.LinComb L φ ε)) (ht : t.IsGen) :
    ∃ t' : LB.Gen (LB.LinComb L φ' ε), t'.IsGen ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) (J : (Z ⟶ X) → L.ι), Good L z J →
        val t' r z J = val t (r ≫ g) z J := by
  obtain rfl : φ' = fun k => g ≫ φ k := funext hφ
  refine ⟨LB.pullGen L φ ε t g, LB.isGen_pullGen (φ := φ) (ε := ε) (c := t) (hc := ht) (h := g), ?_⟩
  intro Z r z J hg
  first
    | exact val_pull hg t g r
    | exact val_pull t g r
section QkExt
variable {R : Type} [CommRing R] [IsDomain R] (D : Out.DegPre R) {F F' : Type} [Field F]
  [Algebra (FractionRing R) F] [Field F'] [Algebra (FractionRing R) F'] (f : F →+* F')
  (hf : ∀ r : FractionRing R, f (algebraMap _ F r) = algebraMap _ F' r)
include hf
theorem uwRQe_e : CommRingCat.ofHom (algebraMap (FractionRing R) F) ≫ CommRingCat.ofHom f =
    CommRingCat.ofHom (algebraMap (FractionRing R) F') := by
  ext x
  first
    | exact hf x
    | simpa using hf x
theorem uwRQe_rho_jFK : spMap f ≫ Out.jFK (R := R) F = Out.jFK (R := R) F' := by
  first
    | rw [← Spec.map_comp, uwRQe_e f hf]
    | (simp only [spMap, Out.jFK]; rw [← Spec.map_comp, uwRQe_e f hf])
def uwRQe_rho : Out.TF (R := R) F' ⟶ Out.TF (R := R) F :=
  Over.homMk (spMap f) (by
    show spMap f ≫ (Out.jFK (R := R) F ≫ Out.jK R) = Out.jFK (R := R) F' ≫ Out.jK R
    rw [← Category.assoc, uwRQe_rho_jFK f hf])
theorem uwRQe_cF (χ : D.X) : Out.DegPre.cF D F' χ = uwRQe_rho f hf ≫ Out.DegPre.cF D F χ := by
  first
    | simp [Out.DegPre.cF]
    | (show toUnit _ ≫ D.c χ = uwRQe_rho f hf ≫ toUnit _ ≫ D.c χ
       rw [← Category.assoc, CartesianMonoidalCategory.comp_toUnit])
theorem uwRQe_zeroF : Out.DegPre.zeroF D F' = uwRQe_rho f hf ≫ Out.DegPre.zeroF D F := by
  first
    | simp [Out.DegPre.zeroF]
    | (show toUnit _ ≫ η[D.P.A] = uwRQe_rho f hf ≫ toUnit _ ≫ η[D.P.A]
       rw [← Category.assoc, CartesianMonoidalCategory.comp_toUnit])
theorem uwRQe_padd (x y : Out.TF (R := R) F ⟶ D.P.A) :
    padd D.P.A (uwRQe_rho f hf ≫ x) (uwRQe_rho f hf ≫ y) = uwRQe_rho f hf ≫ padd D.P.A x y := by
  simp only [padd]
  rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]
theorem uwRQe_gtφ (b : Out.TF (R := R) F ⟶ D.P.A) (χ : D.X) (k : Fin 4) :
    Out.DegPre.gtφ D F' (uwRQe_rho f hf ≫ b) χ k = spMap f ≫ Out.DegPre.gtφ D F b χ k := by
  have e : ∀ m : Out.TF (R := R) F ⟶ D.P.A, (uwRQe_rho f hf ≫ m).left = spMap f ≫ m.left :=
    fun _ => rfl
  fin_cases k
  · change (padd D.P.A (Out.DegPre.cF D F' χ) (uwRQe_rho f hf ≫ b)).left =
      spMap f ≫ (padd D.P.A (Out.DegPre.cF D F χ) b).left
    rw [uwRQe_cF D f hf χ, uwRQe_padd D f hf]
    all_goals exact e _
  · change (Out.DegPre.cF D F' χ).left = spMap f ≫ (Out.DegPre.cF D F χ).left
    rw [uwRQe_cF D f hf χ]
    all_goals exact e _
  · exact e b
  · change (Out.DegPre.zeroF D F').left = spMap f ≫ (Out.DegPre.zeroF D F).left
    rw [uwRQe_zeroF D f hf]
    all_goals exact e _
theorem uwRQe_sgen (g : Out.GtPtF D F) (χ : D.X) :
    ∃ t' : LB.Gen (LB.LinComb D.P.L (Out.DegPre.gtφ D F' (uwRQe_rho f hf ≫ g.b) χ) Out.DegPre.gtε), t'.IsGen ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ (Out.TF (R := R) F').left) (z : Z) (J : (Z ⟶ D.P.A.left) → D.P.L.ι),
        Good D.P.L z J → val t' r z J = val (g.s χ) (r ≫ spMap f) z J :=
  uwRQe_gen D.P.isLB (spMap f) (fun k => uwRQe_gtφ D f hf g.b χ k) (g.s χ) (g.isGen χ)
theorem uwRQe_cub {Z : Scheme.{0}} {z : Z} {J : (Z ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L z J)
    (x x' y : Out.TF (R := R) F' ⟶ D.P.A) (u u' v : Out.TF (R := R) F ⟶ D.P.A) (hx : x = uwRQe_rho f hf ≫ u)
    (hx' : x' = uwRQe_rho f hf ≫ u') (hy : y = uwRQe_rho f hf ≫ v) (r : Z ⟶ (Out.TF (R := R) F').left) :
    val (Out.DegPre.cubAt D F' x x' y) r z J = val (Out.DegPre.cubAt D F u u' v) (r ≫ spMap f) z J := by
  subst hx hx' hy
  have e : lift (uwRQe_rho f hf ≫ u) (lift (uwRQe_rho f hf ≫ u') (uwRQe_rho f hf ≫ v)) =
      uwRQe_rho f hf ≫ lift u (lift u' v) := by
    rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift]
  simp only [Out.DegPre.cubAt]
  rw [e]
  first
    | exact (val_pull D.cub.t _ r).trans ((congrArg (fun q => val D.cub.t q z J)
        (Category.assoc r (spMap f) _).symm).trans (val_pull D.cub.t _ (r ≫ spMap f)).symm)
    | exact (val_pull hJ D.cub.t _ r).trans ((congrArg (fun q => val D.cub.t q z J)
        (Category.assoc r (spMap f) _).symm).trans (val_pull hJ D.cub.t _ (r ≫ spMap f)).symm)
def uwRQe_ext (g : Out.GtPtF D F) : Out.GtPtF D F' where
  b := uwRQe_rho f hf ≫ g.b
  s χ := (uwRQe_sgen D f hf g χ).choose
  isGen χ := (uwRQe_sgen D f hf g χ).choose_spec.1
  s_zero := corr_of_val D.P.isLB fun y J hJ => by
    rw [(uwRQe_sgen D f hf g 0).choose_spec.2 _ _ y J hJ, val_corr hJ g.s_zero, val_one, val_one]
  mult χ χ' := corr_of_val D.P.isLB fun y J hJ =>
    (val_mul hJ _ _ _).trans ((congrArg₂ (· * ·) ((uwRQe_sgen D f hf g (χ + χ')).choose_spec.2 _ _ y J hJ)
      (uwRQe_cub D f hf hJ _ _ _ _ _ _ (uwRQe_cF D f hf χ) (uwRQe_cF D f hf χ') rfl (𝟙 _))).trans
      ((val_mul hJ _ _ _).symm.trans ((val_corr hJ (g.mult χ χ') _).trans ((val_mul hJ _ _ _).trans
        ((congrArg₂ (· * ·) ((uwRQe_sgen D f hf g χ).choose_spec.2 _ _ y J hJ)
          ((uwRQe_sgen D f hf g χ').choose_spec.2 _ _ y J hJ)).symm.trans (val_mul hJ _ _ _).symm)))))
end QkExt
end ReciprocityTheory.ChartRestriction.G.Geo.Tor


