-- Prove2me | solution 1 for GlobalTheory.LieHt.SemiFib.smoothDim_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:22:38.675985+00:00
-- url     : https://prove2.me/submissions/806bb1e1-ab85-4383-a956-cf03f99851b9

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescription
import Definitions.hex_0f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeFgAndSpanEqTopRingOfIntegers
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_77.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibLieLatticeFull
import Theorems.hex_df.hex_d0.Thm_GlobalTheory_Retract_connectedSpace
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_ce.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_dim_of_preconnected
import Theorems.hex_75.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_H1_dim_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LieGlue
noncomputable section
open GlobalTheory GlobalTheory.LieHt GlobalTheory.LieHt.SemiFib
namespace GlobalTheory.LieHt.SemiFib
theorem _root_.solution {K : Type} [Field K] [NumberField K] (F : SemiFib K) :
    SmoothOfRelativeDimension F.P₀.g F.G.hom := by
  have := F.semi.smooth
  have := F.semi.geomConnected
  have : ConnectedSpace F.G.left := GeometricallyConnected.connectedSpace F.G.hom F.G.hom.isOpenMap
  let x : F.P₀.A.left := eSec F.P₀.A (default : PrimeSpectrum K)
  obtain ⟨n, hn⟩ := exists_dim_of_preconnected F.G.hom (F.φ.base x)
  have hn' : SmoothOfRelativeDimension n F.P₀.A.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback F.fib.1 hn
  rw [ReciprocityTheory.ChartRestriction.G.H1.dim_unique _ F.P₀.smoothDim hn' x]
  exact hn
end GlobalTheory.LieHt.SemiFib
