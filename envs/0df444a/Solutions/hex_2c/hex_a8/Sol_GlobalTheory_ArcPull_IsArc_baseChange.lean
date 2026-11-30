-- Prove2me | solution 1 for GlobalTheory.ArcPull.IsArc.baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:34:29.38758+00:00
-- url     : https://prove2.me/submissions/2ab85973-8d9c-4e92-8610-386ea85526cc

import Mathlib
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_a9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AdmissibleBasePowerSeriesSpanX
import Theorems.hex_b3.hex_f0.Thm_GlobalTheory_ArcPull_IsArcBase_isPrincipalIdealRing
import Theorems.hex_1c.hex_54.Thm_GlobalTheory_ArcPull_IsArcBase_ne_zero
import Theorems.hex_a5.hex_ba.Thm_GlobalTheory_ArcPull_IsArcBase_dvd_pow
import Theorems.hex_c2.hex_c7.Thm_P2M_GlobalTheory_ArcPull_map_comp_C__7c7574f06494
import Theorems.hex_ab.hex_53.Thm_GlobalTheory_ArcPull_IsBC_injective
import Theorems.hex_e4.hex_61.Thm_GlobalTheory_ArcPull_exists_witness_powerSeries
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_69.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Model_hasArcData_iff
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
open NumberField GlobalTheory.TorusExt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {O' O'' : Type} [CommRing O'] [IsDomain O']
  [CommRing O''] [IsDomain O''] {b : O →+* O'} {f : O' →+* O''} {a : ArcIn D l β O' b} {a' : ArcIn D l β O'' (f.comp b)}
  {hD : IsPullDeg f a.D₀ a'.D₀}
namespace GlobalTheory.ArcPull
namespace IsArc
theorem _root_.solution (hG : GlobalFnsSt) (hP : PolBaseChangeSt) (hU : UnifBaseChangeSt) (h5 : Laws5)
    (h : IsBC f a a' hD) {ϖ : O'} {ϖ' : O''} (hϖ : IsArcBase O' ϖ) (hϖ' : IsArcBase O'' ϖ')
    {χ : Sp (PowerSeries O') ⟶ Y.X} (hχ : IsArc Y a ϖ χ) : IsArc Y a' ϖ' (spMap (PowerSeries.map f) ≫ χ) := by
  have := hϖ.isPrincipalIdealRing
  have := hϖ'.isPrincipalIdealRing
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hχ
  have mem : ∀ (x : Sp (PowerSeries O'')) (s : PowerSeries O'),
      s ∈ (spMap (PowerSeries.map f) x).asIdeal ↔ PowerSeries.map f s ∈ x.asIdeal := fun _ _ => Iff.rfl
  refine ⟨?_, fun x => ?_, fun x hx => ?_, ?_⟩
  · rw [Category.assoc, h₁, ← Category.assoc, ← spMap_comp, map_comp_C', spMap_comp, spMap_comp, Category.assoc]
  · refine (h₂ (spMap (PowerSeries.map f) x)).trans ?_
    rw [mem, PowerSeries.map_X]
  · refine h₃ (spMap (PowerSeries.map f) x) fun hm => hx ?_
    rw [mem, map_mul, PowerSeries.map_X, PowerSeries.map_C] at hm
    rcases x.isPrime.mem_or_mem hm with hm | hm
    · obtain ⟨n, y, hy⟩ := hϖ'.dvd_pow ((map_ne_zero_iff f h.injective).2 hϖ.ne_zero)
      refine Ideal.mul_mem_right _ _ (x.isPrime.mem_of_pow_mem n ?_)
      rw [← map_pow, hy, map_mul]
      exact Ideal.mul_mem_right _ _ hm
    · exact Ideal.mul_mem_left _ _ hm
  · obtain ⟨W⟩ := (Y.hasArcData_iff _ _ _ _ _).1 h₄
    obtain ⟨W', -⟩ := exists_witness_powerSeries hG hP hU h5 h W
    exact (Y.hasArcData_iff _ _ _ _ _).2 ⟨W'⟩
end IsArc
end GlobalTheory.ArcPull
