-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.OnW.exists_different_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T15:01:39.717514+00:00
-- url     : https://prove2.me/submissions/b8f951e6-ef5f-49e2-a59c-e6f567a49647

import Mathlib
import Definitions.hex_28.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFrameVec
import Definitions.hex_94.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameArchimedeanStatement
import Definitions.hex_76.hex_95.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameNonarchimedeanStatement
import Definitions.hex_c1.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteResidueAbsoluteValueStatement
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_24.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DiscriminantValuationDifferentStatement
import Definitions.hex_6e.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NonarchValuationOfPrimeStatement
import Definitions.hex_c8.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsElementSamePrimeCountStatement
import Definitions.hex_da.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameHeightEstimate
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_e9.hex_3f.Thm_GlobalTheory_T_discriminant_valuation_different
import Theorems.hex_0d.hex_a9.Thm_GlobalTheory_T_exists_element_same_prime_count
import Theorems.hex_0a.hex_a7.Thm_GlobalTheory_T_nonarch_valuation_of_prime
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open AlgebraicGeometry CategoryTheory
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.FinRd GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.OnW
open UniqueFactorizationMonoid
namespace GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.OnW
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (p : ℕ) [hp : Fact p.Prime]
    (μ : 𝓞 E →*₀ ℝ) (h0 : ∀ x, 0 ≤ μ x) (h1 : ∀ x, μ x ≤ 1) (hu : ∀ x y, μ (x + y) ≤ max (μ x) (μ y))
    (hμp : μ (p : 𝓞 E) = (p : ℝ)⁻¹) :
    ∃ d₀ ∈ differentIdeal ℤ (𝓞 E),
      μ d₀ = (p : ℝ) ^ (-((padicValInt p (discr E) : ℝ) / Module.finrank ℚ E)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpos : (0 : ℝ) < p := by linarith
  have hp0 : (p : 𝓞 E) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨P, c, hPp, hPb, hpP, hc, hμ⟩ := GlobalTheory.T.nonarch_valuation_of_prime (𝓞 E) μ (p : 𝓞 E) hp0 h0 h1 hu
    (by rw [hμp]; exact inv_lt_one_of_one_lt₀ hp1) (by rw [hμp]; exact (inv_pos.2 hpos).ne')
  obtain ⟨d₀, hd, hd0, hcount⟩ := GlobalTheory.T.exists_element_same_prime_count (𝓞 E) (differentIdeal ℤ (𝓞 E)) P differentIdeal_ne_bot hPp hPb
  refine ⟨d₀, hd, ?_⟩
  have hk := GlobalTheory.T.discriminant_valuation_different E p P hPp hpP
  have he := hμ _ hp0
  have hv := hμ _ hd0
  rw [hcount] at hv
  rw [hμp] at he
  generalize (normalizedFactors (Ideal.span {(p : 𝓞 E)})).count P = e at hk he
  generalize (normalizedFactors (differentIdeal ℤ (𝓞 E))).count P = v at hk hv
  have hn : 0 < Module.finrank ℚ E := Module.finrank_pos
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [pow_zero] at he
    have := inv_lt_one_of_one_lt₀ hp1
    linarith
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he0
  have hn' : (Module.finrank ℚ E : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk' : (padicValInt p (discr E) : ℝ) * e = v * Module.finrank ℚ E := by exact_mod_cast hk
  have hq : (padicValInt p (discr E) : ℝ) / Module.finrank ℚ E = v / e := by
    field_simp
    linarith
  rw [hv, hq, ← Real.rpow_natCast c v]
  have hc1 : c = ((p : ℝ)⁻¹) ^ ((e : ℝ)⁻¹) := by
    rw [he, ← Real.rpow_natCast c e, ← Real.rpow_mul hc.le, mul_inv_cancel₀ he', Real.rpow_one]
  rw [hc1, ← Real.rpow_mul (inv_pos.2 hpos).le, Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]
  congr 1
  field_simp
end GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.OnW
