-- Prove2me | solution 1 for GlobalTheory.PlaceInt.TermBound.nval_inv_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:15:29.799987+00:00
-- url     : https://prove2.me/submissions/14c27de9-a698-4b90-87ec-9a61938af3a8

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ReachedSectionRegularOnIntegralModelStatement
import Definitions.hex_87.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralChartFormalBiextensionGaugeBoundStatement
import Definitions.hex_47.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueChainRuleNormalizedPullbackStatement
import Definitions.hex_83.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RegularSectionIntegralGermUniqueScaleStatement
import Definitions.hex_6b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MixedTranslatePullbackEqReachedSectionStatement
import Definitions.hex_2c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueIntegralPointEqValueOnBiextensionCoStatement
import Definitions.hex_36.hex_53.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueTranslatedProductValuationBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d2.hex_cb.Thm_P2M_GlobalTheory_SecTie_Comparison__symm_78cd997e8c91
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.TermBound
namespace GlobalTheory.PlaceInt.TermBound
theorem _root_.solution (T : CDVR) (e m d : ℕ) (hm : IsUnit (m : T.V)) (x : T.Fr) :
    nval T.V e ((((m : T.Fr)) ^ d)⁻¹ * x) = nval T.V e x := by
  have hv1 : valV T.V ((m : T.Fr)) = 1 := by
    obtain ⟨u, hu⟩ := hm
    have h1 : valV T.V (algebraMap T.V T.Fr (u : T.V)) ≤ 1 := by
      unfold valV
      apply IsDedekindDomain.HeightOneSpectrum.valuation_le_one
    have h2 : valV T.V (algebraMap T.V T.Fr ((u⁻¹ : T.Vˣ) : T.V)) ≤ 1 := by
      unfold valV
      apply IsDedekindDomain.HeightOneSpectrum.valuation_le_one
    have h3 : valV T.V (algebraMap T.V T.Fr (u : T.V)) *
        valV T.V (algebraMap T.V T.Fr ((u⁻¹ : T.Vˣ) : T.V)) = 1 := by
      rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    have hcast : (m : T.Fr) = algebraMap T.V T.Fr (u : T.V) := by rw [hu, map_natCast]
    rw [hcast]
    refine le_antisymm h1 ?_
    calc (1 : _) = _ := h3.symm
      _ ≤ valV T.V (algebraMap T.V T.Fr (u : T.V)) * 1 := by gcongr
      _ = _ := mul_one _
  have hv : valV T.V ((m : T.Fr) ^ d)⁻¹ = 1 := by
    rw [map_inv₀, map_pow, hv1, one_pow, inv_one]
  have hne : ((m : T.Fr) ^ d)⁻¹ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hv
    exact zero_ne_one hv
  unfold nval vV
  rw [map_mul, hv, _root_.one_mul]
  by_cases hx : x = 0
  · rw [if_pos (by rw [hx, mul_zero]), if_pos hx]
  · rw [if_neg (mul_ne_zero hne hx), if_neg hx]
end GlobalTheory.PlaceInt.TermBound
