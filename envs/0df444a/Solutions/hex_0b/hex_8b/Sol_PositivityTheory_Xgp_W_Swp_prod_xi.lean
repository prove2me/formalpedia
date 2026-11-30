-- Prove2me | solution 1 for PositivityTheory.Xgp.W.Swp.prod_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:35:13.945772+00:00
-- url     : https://prove2.me/submissions/de34e687-3b48-4ee5-8cf3-de0c343a28f8

import Mathlib
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorColsBEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {N j : ℕ}
open PositivityTheory.Xgp.W.Swp
variable {a b ca cb : Fin N} (s : Swp N j a b ca cb)
include s
variable {R : Type} [CommRing R]
namespace PositivityTheory.Xgp.W.Swp
theorem _root_.solution {E : Type} [Field E] {Ψ : Type} [DecidableEq Ψ] (τ : Ψ) (f : Fin N → E) :
    ∏ i, f i ^ xiCoef τ a (τ, i) = (∏ i : Fin N, if (i : ℕ) + 1 = a then f i else 1) * f b * ((f a)⁻¹) ^ 2 := by
  have h : ∀ i, f i ^ xiCoef τ a (τ, i) = (if (i : ℕ) + 1 = a then f i else 1) * (if i = b then f b else 1) *
      if i = a then ((f a)⁻¹) ^ 2 else 1 := fun i => by
    have hb := s.hb
    simp only [xiCoef, if_true, Fin.ext_iff]
    by_cases h1 : (i : ℕ) + 1 = a
    · rw [if_pos h1, if_pos h1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : (i : ℕ) = a + 1
      · rw [if_pos h2, if_neg (by omega), if_pos (by omega), if_neg (by omega), show i = b from Fin.ext (by omega)]
        simp
      · rw [if_neg h2, if_neg (show ¬ (i : ℕ) = b by omega)]
        by_cases h3 : (i : ℕ) = a
        · rw [if_pos h3, if_pos h3, show i = a from Fin.ext h3]
          simp [_root_.zpow_neg, zpow_ofNat]
        · rw [if_neg h3, if_neg h3]; simp
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp
end PositivityTheory.Xgp.W.Swp
