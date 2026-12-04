-- Prove2me | solution 1 for GlobalTheory.ProlongConj.le_of_valuation_lt_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:53:24.516023+00:00
-- url     : https://prove2.me/submissions/687be896-6465-4fe2-b549-edbba4983408

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_b3.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemValuationSubringOfIsIntegral
import Definitions.hex_6d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraBis
import Definitions.hex_3c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTransitiveOnValuationRings
import Theorems.hex_48.hex_d4.Thm_GlobalTheory_ProlongConj_exists_den

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.ProlongConj
variable {Ω : Type} [Field Ω]
variable (S : Type) [CommRing S] [IsDomain S] [IsDedekindDomain S] [Algebra S Ω] [IsFractionRing S Ω]
namespace GlobalTheory.ProlongConj
theorem _root_.solution {A A' : ValuationSubring Ω} (hS : ∀ s : S, algebraMap S Ω s ∈ A)
    (hS' : ∀ s : S, algebraMap S Ω s ∈ A')
    (h : ∀ s : S, A.valuation (algebraMap S Ω s) < 1 ↔ A'.valuation (algebraMap S Ω s) < 1) :
    A ≤ A' := by
  intro x hx
  obtain ⟨s, t, hs1, e⟩ := exists_den S A hS hx
  have hs0 : algebraMap S Ω s ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hs1
    exact zero_ne_one hs1
  have hs1' : A'.valuation (algebraMap S Ω s) = 1 := by
    refine le_antisymm ((A'.valuation_le_one_iff _).mpr (hS' s)) ?_
    rw [← not_lt, ← h s, hs1]
    exact lt_irrefl 1
  have hxt : x = algebraMap S Ω t * (algebraMap S Ω s)⁻¹ := by rw [← e]; field_simp
  rw [← A'.valuation_le_one_iff, hxt, Valuation.map_mul, map_inv₀, hs1', inv_one, _root_.mul_one,
    A'.valuation_le_one_iff]
  exact hS' t
end GlobalTheory.ProlongConj
