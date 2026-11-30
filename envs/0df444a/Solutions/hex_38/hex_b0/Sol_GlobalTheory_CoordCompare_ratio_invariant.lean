-- Prove2me | solution 1 for GlobalTheory.CoordCompare.ratio_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:18:26.884029+00:00
-- url     : https://prove2.me/submissions/71483e17-5e6f-4eba-aaaa-ebea623cce7f

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_71.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsIsGenOfInvariant
import Definitions.hex_13.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCAndCoordCorrespond
import Theorems.hex_ec.hex_0f.Thm_GlobalTheory_CoordCompare_torus_pG
import Theorems.hex_66.hex_92.Thm_GlobalTheory_CoordCompare_val_torus_mul
import Theorems.hex_1e.hex_97.Thm_GlobalTheory_Cartier_IsRegularFn_mul_right_cancel
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_b0.hex_67.Thm_GlobalTheory_TorusCoord_exists_torus
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CoordCompare
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
open TorusCoord
variable (g : GtCoord I D e G) (g' : GtCoord I D' e G) (Φ : D'.P.A ⟶ D.P.A) (hp : g'.pG ≫ Φ = g.pG)
  (χ : D.X) (χ' : D'.X)
include hp
namespace GlobalTheory.CoordCompare
theorem _root_.solution [Mono Φ.left]
    (hker : ∀ (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e G).left) (z : Z) (J) (J'), Good D.P.L z J →
      Good D'.P.L z J' → r ≫ g.pG.left = r ≫ (fstG I e G).left ≫ G.hom ≫ eSec D.P.A →
      r ≫ g'.pG.left = r ≫ (fstG I e G).left ≫ G.hom ≫ eSec D'.P.A →
      val (g.t χ) r z J = val (g'.t χ') r z J')
    {Z : Scheme.{0}} (r r' : Z ⟶ (thickObj R I e G).left) (z : Z) (J) (J') (hJ : Good D.P.L z J)
    (hJ' : Good D'.P.L z J') (h : r ≫ g.q.left = r' ≫ g.q.left) :
    r ≫ g'.pG.left = r' ≫ g'.pG.left ∧
      val (g'.t χ') r z J' * (val (g.t χ) r z J)⁻¹ = val (g'.t χ') r' z J' * (val (g.t χ) r' z J)⁻¹ := by
  have h₀ : r ≫ g.pG.left = r' ≫ g.pG.left :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (D.prBe I e).left) h).trans (Category.assoc _ _ _))
  have hp' : g'.pG.left ≫ Φ.left = g.pG.left := congrArg (fun q => q.left) hp
  have h₁ : r ≫ g'.pG.left = r' ≫ g'.pG.left := by
    rw [← cancel_mono Φ.left]
    exact (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) hp').trans (h₀.trans
      ((congrArg (r' ≫ ·) hp').symm.trans (Category.assoc _ _ _).symm)))
  refine ⟨h₁, ?_⟩
  have hw : r ≫ (thickObj R I e G).hom = r' ≫ (thickObj R I e G).hom := by
    rw [← Over.w g.q, reassoc_of% h]
  let Z' : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) := Over.mk (r' ≫ (thickObj R I e G).hom)
  let a : Z' ⟶ thickObj R I e G := Over.homMk r hw
  let a' : Z' ⟶ thickObj R I e G := Over.homMk r' rfl
  obtain ⟨τ, hτ⟩ := exists_torus g a a' (Over.OverMorphism.ext h)
  obtain ⟨τ', hτ'⟩ := exists_torus g' a a' (Over.OverMorphism.ext (pullback.hom_ext
    ((Category.assoc _ _ _).trans (h₁.trans (Category.assoc _ _ _).symm))
    ((Over.w (a ≫ g'.q)).trans (Over.w (a' ≫ g'.q)).symm)))
  have hk : τ ≫ g.i = τ' ≫ g'.i := mul_right_cancel (hτ.symm.trans hτ')
  have v := val_torus_mul g χ (Z := Z') hJ τ _ a a' rfl hτ
  have v' := val_torus_mul g' χ' (Z := Z') hJ' τ' _ a a' hk hτ
  have v₀ := hker _ (τ ≫ g.i).left z J J' hJ hJ' (torus_pG g τ) (hk ▸ torus_pG g' τ')
  refine (congrArg₂ (fun s t => s * t⁻¹) v' v).trans ?_
  rw [v₀, mul_inv, _root_.mul_mul_mul_comm, mul_inv_cancel, _root_.one_mul]
  rfl
end GlobalTheory.CoordCompare
