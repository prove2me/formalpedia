-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.RuleVal.norm_le_one_iff_log_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:40:34.554489+00:00
-- url     : https://prove2.me/submissions/4aff3684-7929-4323-87c6-6d6361f4e500

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_b5.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsEigFrameOfFrPt
import Definitions.hex_1b.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormLeOneIffLogValuation
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.RuleVal
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.CompanionTheory.Ar.Flat.RuleVal
theorem _root_.solution (la : IsDedekindDomain.HeightOneSpectrum (𝓞 c.F)) (a : c.F) (ha : a ≠ 0)
    {e : ℕ} (he : 0 < e) {ρ r : ℝ} (hρ : ρ < 0) (hr : 0 < r)
    (h : Real.log r = ((e : ℤ) * Formalism.L2.Pj.vLa la a : ℤ) * ρ) :
    la.valuation c.F a ≤ 1 ↔ r ≤ 1 := by
  have h0 : la.valuation c.F a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have c1 : la.valuation c.F a ≤ 1 ↔ 0 ≤ Formalism.L2.Pj.vLa la a := by
    rw [← WithZero.log_le_log h0 one_ne_zero, WithZero.log_one, Formalism.L2.Pj.vLa]
    omega
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hc : 0 < (e : ℝ) * (-ρ) := mul_pos he' (neg_pos.2 hρ)
  have h' : Real.log r = ((e : ℝ) * (-ρ)) * (-(Formalism.L2.Pj.vLa la a : ℝ)) := by
    rw [h]; push_cast; ring
  rw [c1]
  constructor
  · intro hL
    have hL' : (0 : ℝ) ≤ Formalism.L2.Pj.vLa la a := by exact_mod_cast hL
    have : Real.log r ≤ 0 := by rw [h']; nlinarith [mul_nonneg hc.le hL']
    by_contra hgt
    have := Real.log_pos (not_le.1 hgt)
    linarith
  · intro hr1
    have hl : Real.log r ≤ 0 := Real.log_nonpos hr.le hr1
    by_contra hL
    have hL' : (Formalism.L2.Pj.vLa la a : ℝ) < 0 := by exact_mod_cast not_le.1 hL
    have := mul_pos hc (neg_pos.2 hL')
    linarith
end GlobalTheory.CompanionTheory.Ar.Flat.RuleVal
