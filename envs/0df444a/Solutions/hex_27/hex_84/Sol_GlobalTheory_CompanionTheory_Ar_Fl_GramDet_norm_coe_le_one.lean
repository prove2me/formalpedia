-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.GramDet.norm_coe_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:42:39.647482+00:00
-- url     : https://prove2.me/submissions/ea533a3f-7a4f-4030-978e-d6aeb8bdcf41

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_c9.hex_59.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormLeOneOfIntegralInt
import Definitions.hex_24.hex_95.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UltrametricDetNormLeStatement
import Definitions.hex_7d.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealPadicGeneratorLogNormStatement
import Definitions.hex_ac.hex_11.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqUnimodularDualStatement
import Definitions.hex_28.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqSesquilinearSkewHermitianStatement
import Definitions.hex_88.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GramDeterminantLogDifferent
import Theorems.hex_ba.hex_b4.Thm_ReciprocityTheory_ChartRestriction_L1_KE_norm_le_one_of_integral_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.GramDet
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.Fl.GramDet
theorem _root_.solution {E : Type} [Field E] [NumberField E] {ℓ : Nat.Primes} (j : E →+* ℂ_[ℓ]) (b : 𝓞 E) :
    ‖j (b : E)‖ ≤ 1 :=
  ReciprocityTheory.ChartRestriction.L1.KE.norm_le_one_of_integral_int _
    (map_isIntegral_int j (RingOfIntegers.isIntegral_coe b))
end GlobalTheory.CompanionTheory.Ar.Fl.GramDet
