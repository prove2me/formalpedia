-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.TB.SCPf.nablaL_bracket
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T17:07:14.700425+00:00
-- url     : https://prove2.me/submissions/d4fbeaa0-b02e-4da5-b372-6469509e5dbd

import Definitions.hex_f9.hex_26.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_GermSC
import Definitions.hex_93.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantTheorems_WickFormula
import Definitions.hex_a5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LiftXHasSubst
import Theorems.hex_62.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_TB_SCPf_nablaL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.TB.SCPf.nablaL_apply

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.SCPf
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable {k : Type} [CommRing k] [Algebra ℚ k] [Algebra R k]
namespace ReciprocityTheory.ChartRestriction.G.TB.SCPf
theorem _root_.solution (hN2 : ConnectionCommutator) (B : FB R d O) (h : PS k 2 d) (m : ℕ) (ξ η : (Fin d → k) × (Fin d → k)) :
    nablaL B h m ξ.1 ξ.2 * nablaL B h m η.1 η.2 - nablaL B h m η.1 η.2 * nablaL B h m ξ.1 ξ.2 =
      algebraMap k (Module.End k (AA k d)) ((m : k) * betaH k ξ η) := by
  unfold ConnectionCommutator at hN2
  apply LinearMap.ext
  intro G
  simp only [LinearMap.sub_apply, Module.End.mul_apply, nablaL_apply, Module.algebraMap_end_apply]
  first
  | exact hN2 B h m ξ η G
  | exact hN2 B h m ξ.1 ξ.2 η.1 η.2 G
  | exact hN2 B h m G ξ η
  | simpa using hN2 B h m ξ η G
  | simpa using hN2 B h m ξ.1 ξ.2 η.1 η.2 G
  | (apply hN2; done)
  | (simp only [Algebra.smul_def] at *; apply hN2; done)
end ReciprocityTheory.ChartRestriction.G.TB.SCPf
