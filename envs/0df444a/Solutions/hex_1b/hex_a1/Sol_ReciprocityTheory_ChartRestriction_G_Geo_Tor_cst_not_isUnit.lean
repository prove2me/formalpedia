-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.cst_not_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:08:19.325249+00:00
-- url     : https://prove2.me/submissions/8977ce18-96b1-4020-9b91-d1e365ff65ef

import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace NumberField
  IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
variable {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {V : Type} [CommRing V] [IsLocalRing V] (p : X ⟶ Sp V) (x : X) (hx : p x = closedPoint V) {r : V}
    (hr : r ∈ maximalIdeal V) : ¬ IsUnit (cst p x r) := by
  intro hu
  have e : cst p x r = (p.stalkMap x).hom (((Sp V).presheaf.germ ⊤ (p x) trivial).hom
      ((Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom r)) := by
    unfold cst gs
    rw [dif_pos (by trivial)]
    have e' := congrArg (fun φ => CommRingCat.Hom.hom φ ((Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom r))
      (Scheme.Hom.germ_stalkMap p ⊤ x trivial)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e'
    exact e'.symm
  rw [e] at hu
  have hu2 := isUnit_of_map_unit (p.stalkMap x).hom _ hu
  have hmem := ((Sp V).mem_basicOpen (U := ⊤) _ (p x) trivial).2 hu2
  have hb : (Sp V).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom r) = PrimeSpectrum.basicOpen r := by
    first
    | exact AlgebraicGeometry.basicOpen_eq_of_affine r
    | exact AlgebraicGeometry.Scheme.basicOpen_eq_of_affine r
    | exact AlgebraicGeometry.basicOpen_eq_of_affine' r
    | (simp; rfl)
    | (simp; exact rfl)
  rw [hb, hx] at hmem
  exact (PrimeSpectrum.mem_basicOpen _ _).1 hmem hr
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
