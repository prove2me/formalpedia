-- Prove2me | Definitions.hex_13.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaArc
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaArc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T08:31:25.393724+00:00
-- url     : https://prove2.me/theorems/1390d89b-c0f8-4cdd-af1b-9623cc0a48a2
-- title:
--   Theta Arc
-- statement:
--   Definitions and structural lemmas for Theta Arc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/ThetaArc.lean

import Definitions.hex_09.hex_3b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenPf
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
namespace ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing TG ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
section H0
variable {X : Scheme.{0}} {L : LB X}
theorem h0_le (j : Fin 1 → L.ι) : LB.wchart L (fun _ : Fin 1 => 𝟙 X) j ≤ L.U (j 0) := fun y hy => by
  simpa using Set.mem_iInter.1 hy 0
theorem chart_le_weighted_chart_single (i : L.ι) : L.U i ≤ LB.wchart L (fun _ : Fin 1 => 𝟙 X) fun _ => i := fun y hy =>
  Set.mem_iInter.2 fun _ => by simpa using hy
theorem transition_factor_single_identity (y : X) (j j' : Fin 1 → L.ι) : trF (L := L) (fun _ : Fin 1 => 𝟙 X) (fun _ => ((1 : ℕ) : ℤ)) (𝟙 X) y j j' =
    gm (𝟙 X) y (L.U (j 0) ⊓ L.U (j' 0)) (L.g (j 0) (j' 0)) := by
  simp [trF]
def toH0 (θ : LB.Sec L) : H0 L 1 where
  f j := (X.presheaf.map (homOfLE (h0_le j)).op).hom (θ.f (j 0))
  compat j j' := fn_ext fun y hy => by
    have hm : (𝟙 X : X ⟶ X) y ∈ LB.wchart L (fun _ : Fin 1 => 𝟙 X) j ⊓ LB.wchart L (fun _ : Fin 1 => 𝟙 X) j' := hy
    refine ((gs_res _ y inf_le_left hm _).trans (gs_res _ y (h0_le j) hm.1 _)).trans ((gs_compat θ _ y (h0_le j hm.1)
      (h0_le j' hm.2)).trans (Eq.symm ((gs_mul _ y _ hm _ _).trans (congrArg₂ (· * ·) ((gs_unit _ y _ hm _).trans
      (congrArg Units.val ((gm_linComb L _ _ (𝟙 X) y j j' hm.1 hm.2).trans (transition_factor_single_identity y j j'))))
      ((gs_res _ y inf_le_right hm _).trans (gs_res _ y (h0_le j') hm.2 _))))))
def secOfH0 (σ : H0 L 1) : LB.Sec L where
  f i := (X.presheaf.map (homOfLE (chart_le_weighted_chart_single i)).op).hom (σ.f fun _ => i)
  compat i i' := fn_ext fun y hy => by
    have hm : (𝟙 X : X ⟶ X) y ∈ L.U i ⊓ L.U i' := hy
    refine ((gs_res _ y inf_le_left hm _).trans (gs_res _ y (chart_le_weighted_chart_single i) hm.1 _)).trans ((sec_trans σ _ y (chart_le_weighted_chart_single i hm.1)
      (chart_le_weighted_chart_single i' hm.2)).trans (Eq.symm ((gs_mul _ y _ hm _ _).trans (congrArg₂ (· * ·) ((gs_unit _ y _ hm _).trans
      (congrArg Units.val (transition_factor_single_identity y (fun _ => i) fun _ => i').symm))
      ((gs_res _ y inf_le_right hm _).trans (gs_res _ y (chart_le_weighted_chart_single i') hm.2 _))))))
end H0
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {D : DegData R (maximalIdeal R)}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  (U : Unif (maximalIdeal R) D A G)
end ReciprocityTheory.ChartRestriction.G.DVR


