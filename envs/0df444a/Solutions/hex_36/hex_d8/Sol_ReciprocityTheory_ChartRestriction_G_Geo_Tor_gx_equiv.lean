-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.gx_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:36:38.786162+00:00
-- url     : https://prove2.me/submissions/4806c025-9b72-49f8-901b-429fd8e0e0cd

import Definitions.hex_8f.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MoveQkCore
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_f5.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsGenVal
import Theorems.hex_51.hex_e8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gx_add
import Theorems.hex_7b.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gx_iota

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
variable {T : Over (Sp R)} (σ : T ⟶ TF (R := R) F) {y : T.left} {J : (T.left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L y J)
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {n : ℕ} {p p' : QkPt D F n} (h : QkPt.Equiv D F p p') :
    ∃ z, p'.y = p.y + n • z ∧ ∀ χ, gx σ hJ p'.g χ = gx σ hJ p.g χ * ix σ hJ z χ := by
  obtain ⟨z, hy, g, hi, ha⟩ := h
  exact ⟨z, hy, fun χ => by rw [gx_add σ hJ ha, gx_iota σ hJ hi]⟩
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
