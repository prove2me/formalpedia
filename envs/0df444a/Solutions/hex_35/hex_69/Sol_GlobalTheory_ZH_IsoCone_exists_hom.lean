-- Prove2me | solution 1 for GlobalTheory.ZH.IsoCone.exists_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:28:35.81548+00:00
-- url     : https://prove2.me/submissions/45ff982b-9c7a-4d94-8ff0-4fad9c05122d

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
import Definitions.hex_56.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFactorClosedImmersionDensePoints
import Definitions.hex_db.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsIsoOfEqualCoordinateCones
import Theorems.hex_8a.hex_ed.Thm_GlobalTheory_ZH_IsoCone_dense_points
import Theorems.hex_a7.hex_d8.Thm_GlobalTheory_ZH_CrdCalc_crd_exists
import Theorems.hex_a9.hex_08.Thm_GlobalTheory_ZH_ToImm_exists_factor
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.IsoCone
open GlobalTheory.ZH.CrdCalc GlobalTheory.ZH.ImmSep GlobalTheory.ZH.ToImm
namespace GlobalTheory.ZH.IsoCone
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] {X Y : Scheme.{0}} [IsReduced Y] (p : X ⟶ Sp K)
    (p' : Y ⟶ Sp K) [LocallyOfFiniteType p'] {H : LB X} {H' : LB Y} {J : Type} [Fintype J] {s : J → H.Sec}
    {s' : J → H'.Sec} (hH : H.IsLB) (hH' : H'.IsLB) (hI : ImmBy p H s Set.univ) (hI' : ImmBy p' H' s' Set.univ)
    (hc : cone p' H' s' ⊆ cone p H s) :
    ∃ g : Y ⟶ X, g ≫ p = p' ∧ ∀ (R : Type) [CommRing R] [IsLocalRing R] (y : Sp R ⟶ Y) (v : J → R),
      Crd H' s' y v → Crd H s (y ≫ g) v := by
  have hx : ∀ a : {x : Sp K ⟶ Y // x ≫ p' = 𝟙 _}, ∃ x' : Sp K ⟶ X, x' ≫ p = a.1 ≫ p' ∧
      ∃ v, Crd H' s' a.1 v ∧ Crd H s x' v := by
    intro a
    obtain ⟨v, hv⟩ := crd_exists hH' s' a.1
    obtain ⟨x', h1, h2⟩ := hc ⟨a.1, a.2, hv⟩
    exact ⟨x', h1.trans a.2.symm, v, hv, h2⟩
  choose x' hx' using hx
  have hcov : ⨆ j, Out.nonzeroLocus (s' j) = ⊤ := by simpa using hI'.1
  obtain ⟨g, h1, -, h3⟩ := exists_factor K X Y p p' H H' J s s' hH hH' hI hcov K _
    (fun a : {x : Sp K ⟶ Y // x ≫ p' = 𝟙 _} => a.1) x' (dense_points p') hx'
  exact ⟨g, h1, h3⟩
end GlobalTheory.ZH.IsoCone
