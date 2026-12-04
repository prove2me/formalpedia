-- Prove2me | solution 1 for GlobalTheory.ProdTorsion.exists_phiRel_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:43:45.201275+00:00
-- url     : https://prove2.me/submissions/9f4df1cd-83bf-486c-bcff-2ed1d331f64a

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_ef.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxSecPowExt
import Definitions.hex_12.hex_24.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SpanEqTopOfCard
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_50.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxSec
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_a4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsFSum
import Definitions.hex_a7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPhiRelSmul
import Theorems.hex_41.hex_1d.Thm_GlobalTheory_ProdTorsion_val_scale
import Theorems.hex_2e.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiRel_iff
import Theorems.hex_7f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_scaleGen_isGen
import Theorems.hex_05.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_DVR_sval_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ProdTorsion
open Geo.Tor
namespace GlobalTheory.ProdTorsion
theorem _root_.solution (hG : GlobalFnsSt) {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
    {F : Type} [Field F] [Algebra (FractionRing R) F] {k : ℕ} (p : QkPt D F k)
    (w : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D F p.g.b) (DegPre.lineε k))) (hw : w.IsGen)
    (ζ : F) (hζ : ζ ≠ 0) :
    ∃ w' : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D F p.g.b) (DegPre.lineε k)), w'.IsGen ∧
      ∀ s t : Fam D F k, PhiRel D F k p w s t → PhiRel D F k p w' s (ζ • t) := by
  let u : Γ((TF (R := R) F).left, ⊤)ˣ :=
    ((Ne.isUnit hζ).map (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom).unit
  have hw' := scaleGen_isGen u w hw
  refine ⟨scaleGen u w, hw', fun s t h => (phiRel_iff hG p _ hw' s _).2 ?_⟩
  intro a' β hβ T ρ z' J hJ
  have h1 := (phiRel_iff hG p w hw s t).1 h a' β hβ T ρ z' J hJ
  have hu : gs (ρ.left ≫ (fst (TF (R := R) F) D.P.A).left) z' ⊤
      ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom ζ) =
      (gm (ρ ≫ fst (TF (R := R) F) D.P.A).left z' ⊤ u).val :=
    gs_unit _ z' ⊤ trivial u
  rw [sval_smul ζ t β ρ.left z' hJ, h1, val_mul hJ, val_mul hJ, val_scale hJ, hu]
  simp only [Units.val_mul]
  ring
end GlobalTheory.ProdTorsion
