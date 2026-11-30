-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.uwRQe_isZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:54:14.003849+00:00
-- url     : https://prove2.me/submissions/94b5753b-d727-4696-8a4a-556802eb11df

import Definitions.hex_1f.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_QkExtExistsSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_78.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UwRQeIsNsmul
import Theorems.hex_22.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_uwRQe_val
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] [IsDomain R] (D : Out.DegPre R) {F F' : Type} [Field F]
  [Algebra (FractionRing R) F] [Field F'] [Algebra (FractionRing R) F'] (f : F →+* F')
  (hf : ∀ r : FractionRing R, f (algebraMap _ F r) = algebraMap _ F' r)
include hf
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {g : Out.GtPtF D F} (h : g.IsZero) : (uwRQe_ext D f hf g).IsZero := by
  unfold Out.GtPtF.IsZero at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun χ => corr_of_val D.P.isLB fun p J hJ => ?_⟩
  · show uwRQe_rho f hf ≫ g.b = _
    rw [h1, uwRQe_zeroF D f hf]
  · rw [uwRQe_val D f hf g χ _ p J hJ, val_corr hJ (h2 χ), val_one, val_one]
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
