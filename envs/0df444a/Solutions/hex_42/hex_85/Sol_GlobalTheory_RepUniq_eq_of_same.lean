-- Prove2me | solution 1 for GlobalTheory.RepUniq.eq_of_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:17:57.314922+00:00
-- url     : https://prove2.me/submissions/658c9617-260a-4958-80f6-84e7d78f01f5

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_54.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsoOfProjectiveCoordinateRepresentation
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_e8.hex_d3.Thm_GlobalTheory_RepUniq_exists_affine_secCoord
import Theorems.hex_17.hex_ad.Thm_GlobalTheory_RepUniq_exists_spMap
import Theorems.hex_2a.hex_58.Thm_GlobalTheory_RepUniq_secCoord_of_same
import Theorems.hex_59.hex_20.Thm_GlobalTheory_RepUniq_isoSpec_hom_fromSpec
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.RepUniq
open TopologicalSpace GlobalTheory.Cartier GlobalTheory.ProjSpace
variable {σ : Type} {T T' X X' X'' : Scheme.{0}}
variable {M : LB X} {th : σ → M.Sec} {M' : LB X'} {th' : σ → M'.Sec} {M'' : LB X''} {th'' : σ → M''.Sec}
  {x : T ⟶ X} {x' : T ⟶ X'} {x'' : T ⟶ X''}
variable {R : Type} [CommRing R] {I I' : Ideal (MvPolynomial σ R)} {s : X ⟶ Sp R} {s' : X' ⟶ Sp R}
namespace GlobalTheory.RepUniq
theorem _root_.solution (h : ProjRep I s M th) {x y : T ⟶ X} (hs : x ≫ s = y ≫ s) (H : Same M th x M th y) :
    x = y := by
  refine Scheme.hom_ext_of_forall _ _ fun t => ?_
  obtain ⟨W, hW, j, hj, ht, hc⟩ := exists_affine_secCoord h.1 th x t
  obtain ⟨β, hβ⟩ := exists_spMap (A := Γ(T, W)) ((hW.fromSpec ≫ x) ≫ s)
  obtain ⟨h₁, h₂⟩ := h.2.1 _ β _ _ hβ hc
  have hy := secCoord_of_same h hc (H.comp hW.fromSpec)
  have e : hW.fromSpec ≫ x = hW.fromSpec ≫ y := (h.2.2 _ β _ h₁ h₂).unique ⟨hβ, hc⟩
    ⟨((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hs.symm)).trans ((Category.assoc _ _ _).symm.trans hβ), hy⟩
  refine ⟨W, ht, ?_⟩
  rw [← isoSpec_hom_fromSpec hW, Category.assoc, Category.assoc, e]
end GlobalTheory.RepUniq
