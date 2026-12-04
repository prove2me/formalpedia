-- Prove2me | solution 1 for GlobalTheory.FormalValue.exists_isTau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:06:52.551905+00:00
-- url     : https://prove2.me/submissions/ac45a578-596f-4266-a2d7-9968480d0e44

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_7c.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_WeightIndep
import Definitions.hex_06.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PGAppEqZeroIff
import Definitions.hex_aa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtOfSucc
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSub
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Theorems.hex_61.hex_f3.Thm_GlobalTheory_FormalValue_isUnit_valR
import Theorems.hex_c3.hex_1b.Thm_GlobalTheory_FormalValue_fstG_mono
import Theorems.hex_33.hex_2a.Thm_GlobalTheory_FormalValue_HasCoords_top_le_chart
import Theorems.hex_2a.hex_aa.Thm_GlobalTheory_FormalValue_exists_unit_limit
import Theorems.hex_a3.hex_4e.Thm_GlobalTheory_FormalValue_factor_wVal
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalValue
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  {S : Type} [CommRing S] {s : Sp S ⟶ Sp R}
variable {U} {g : GtPt D.toPre (Over.mk s)} {x : Sp S ⟶ G.left}
variable {J : Ideal S} [IsLocalRing S] [IsAdicComplete J S] {jL jL' : U.LG.L.ι} {jM jM' : D.toPre.P.L.ι}
namespace GlobalTheory.FormalValue
theorem _root_.solution (h : IsFormalPt U J g x) (hL : ⊤ ≤ x ⁻¹ᵁ U.LG.L.U jL)
    (hM : ⊤ ≤ basePt g ⁻¹ᵁ D.toPre.P.L.U jM) : ∃ τ : Sˣ, IsTau U J x jL jM τ := by
  choose y hy using h
  have hu : ∀ e, IsUnit (wVal U e (y e) jL jM) := fun e => isUnit_valR _ _ ((hy e).top_le_chart hL hM) _
  have hc := fun e => factor_wVal (hy e) (hy (e + 1)) hL hM
  obtain ⟨a, ha⟩ := exists_unit_limit J (fun e => wVal U e (y e) jL jM) hc hu
  refine ⟨a, fun e xe hxe => ?_⟩
  have := fstG_mono (I := I) (G := G) e
  rw [(cancel_mono _).1 (hxe.trans (hy e).1.symm)]
  exact ha e
end GlobalTheory.FormalValue
