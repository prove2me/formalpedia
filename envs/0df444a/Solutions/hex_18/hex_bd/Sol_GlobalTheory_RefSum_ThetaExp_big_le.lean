-- Prove2me | solution 1 for GlobalTheory.RefSum.ThetaExp.big_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:33:56.841485+00:00
-- url     : https://prove2.me/submissions/99431464-d3aa-48cf-929a-6b1c8e8b4fbf

import Mathlib
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_aa.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaExponentsBigSmallFactorBounds
import Theorems.hex_b5.hex_0c.Thm_GlobalTheory_RefSum_ThetaExp_thA_big
import Theorems.hex_f5.hex_16.Thm_GlobalTheory_RefSum_ThetaExp_mult_psi
import Theorems.hex_da.hex_65.Thm_GlobalTheory_RefSum_ThetaExp_thA_anti
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_05.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_gap
import Theorems.hex_48.hex_ff.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_gap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_89.hex_9d.Thm_GlobalTheory_FactorDepth_sum_gap_row


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.RefSum
open GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes (IsIntHom IsOrbit FrobOnType embX primeBelow SplitInK InertInK)
open GlobalTheory.IndefiniteRowSideFullHecke.BigBlockCharacters (HasChars)
open GlobalTheory.IndefiniteRowSideFullHecke.FactorDepthInertBounds (boundAll boundInert boundFine)
open GlobalTheory.IndefiniteRowSideFullHecke.SplitQuadraticRamification (IsBig IsSpread IsSmall sumSmallSpread)
open GlobalTheory.AllWt
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RefSum GlobalTheory.RefSum.ThetaExp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
open Classical
open Classical
namespace GlobalTheory.RefSum.ThetaExp
theorem _root_.solution (u : Weight Dw) (k n B : ℕ) (hk : 2 ≤ k) (hkp : k ≤ Dw.p + 1) (hanti : ∀ τ, Antitone (u τ))
    (hz : ∀ τ (i : Fin (Dw.p + Dw.q)), (i : ℕ) + 2 = k → u τ i = 0) (hB : ∀ τ i, |u τ i| ≤ B) (τ : E →+* ℂ) :
    ∑ f ∈ Finset.univ.filter (fun f : Lt1 Dw => IsBig k f ∧ f.1 = τ), gap Dw (thA Dw u n) f ≤ B + 1 := by
  have hp : 0 < Dw.p := by omega
  by_cases h : InPsi H τ
  · obtain ⟨τ', rfl⟩ : ∃ τ' : Psi H, τ = τ'.1 := ⟨⟨τ, h⟩, rfl⟩
    have hlt : k - 2 < Dw.mult τ'.1 := by rw [mult_psi]; omega
    have e := sum_gap_row (Dw := Dw) (thA_anti u n hanti hp) τ'.1 ⟨k - 2, hlt⟩
    have e2 : Finset.univ.filter (fun f : Lt1 Dw => IsBig k f ∧ f.1 = τ'.1) =
        Finset.univ.filter (fun f : Lt1 Dw => f.1 = τ'.1 ∧ k - 2 < rk f) := by
      refine Finset.filter_congr fun f _ => ?_
      unfold IsBig
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩
        exact ⟨h3, by omega⟩
      · rintro ⟨h3, h2⟩
        exact ⟨⟨h3 ▸ h, by omega⟩, h3⟩
    rw [e2]
    refine le_of_eq_of_le (by convert e) ?_
    show thA Dw u n (τ'.1, k - 2) ≤ B + 1
    rw [thA_big u n τ' (k - 2) (by omega), hz τ' ⟨k - 2, by omega⟩ (by show k - 2 + 2 = k; omega), Int.toNat_le]
    have h2 := abs_le.1 (hB τ' ⟨Dw.p - 1, by omega⟩)
    omega
  · rw [Finset.sum_eq_zero]
    · omega
    · intro f hf
      have hf' := (Finset.mem_filter.1 hf).2
      exact absurd (hf'.2 ▸ hf'.1.1) h
end GlobalTheory.RefSum.ThetaExp
