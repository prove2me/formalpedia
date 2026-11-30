-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.pPlus_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:09:11.578251+00:00
-- url     : https://prove2.me/submissions/d0d22892-e47c-4e57-b364-ab15301231a7

import Definitions.hex_29.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_KTypeIntDomStatement
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_4a.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousRepresentations_DerivExistsAllPosStatement
import Definitions.hex_b0.hex_00.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_PPlusPWtInjective
import Theorems.hex_1c.hex_c2.Thm_ReciprocityTheory_ChartRestriction_DS_HW_pPlus_pAdM_diag
import Theorems.hex_7a.hex_4b.Thm_ReciprocityTheory_ChartRestriction_DS_HW_pPlus_pWt_injective
import Theorems.hex_95.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_HW_pPlus_card_eq_one
import Theorems.hex_90.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_kHighest_w
import Theorems.hex_b3.hex_f4.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_kRel
import Theorems.hex_67.hex_39.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_kSpan_eq_top
import Theorems.hex_be.hex_d2.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_kUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution (hcount : PieriCountStatement) (htens : TensHWStatement)
    (hkt : KTypeIntDomStatement) (hws : WeylSumPStatement)
    (hρ : ∀ (n : ℕ) (ε : Fin n → Bool) (β : Bool),
      ∃ (ρ : KG ε →* unitary (Matrix (pIdx ε β) (pIdx ε β) ℂ))
        (dρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (pIdx ε β) (pIdx ε β) ℂ),
        Continuous (fun k : KG ε =>
          ((ρ k : unitary (Matrix (pIdx ε β) (pIdx ε β) ℂ)) : Matrix (pIdx ε β) (pIdx ε β) ℂ)) ∧
        (∀ X, inK ε X → ∀ γ : ℝ → KG ε, (∀ t : ℝ, toMK (γ t) = NormedSpace.exp ((t : ℂ) • X)) →
          ∀ i j, HasDerivAt (fun t : ℝ =>
            ((ρ (γ t) : unitary (Matrix (pIdx ε β) (pIdx ε β) ℂ)) : Matrix (pIdx ε β) (pIdx ε β) ℂ) i j)
            (dρ X i j) 0) ∧
        ∀ a b, dρ (Matrix.single a b 1) = pAdM ε β a b)
    (hrel : ∀ (n : ℕ) (ε : Fin n → Bool) (β : Bool), Formalism.REAL.KRel ε (pAdM ε β)) :
    PPlusStatement := by
  intro n ε β Λ T
  obtain ⟨ρ, dρ, hcont, hder, hsingle⟩ := hρ n ε β
  have hfun : (fun a b => dρ (Matrix.single a b 1)) = pAdM ε β := by
    funext a b
    exact hsingle a b
  obtain ⟨hint, hdom⟩ := hkt n ε Λ T
  obtain ⟨hsum, hvan⟩ := hws n ε β Λ hint hdom
  have hc := hcount n ε Λ T (pIdx ε β) ρ dρ (pWt ε β) hcont hder
    (by rw [hfun]; exact hrel n ε β)
    (fun a => by rw [hsingle]; exact pPlus_pAdM_diag ε β a) (pPlus_pWt_injective ε β)
    (by rw [hsum, Nat.card_eq_fintype_card]) hvan
  rw [hfun] at hc
  obtain ⟨hexist, hall⟩ := hc
  have ht := htens T.V n ε (kunits T) Λ T.w (pIdx ε β) (pAdM ε β) (pWt ε β) (KType.kRel T) (KType.kUnit T)
    (KType.kHighest_w T) (KType.kSpan_eq_top T) (hrel n ε β) (pPlus_pAdM_diag ε β)
  refine ⟨hall, fun p => ?_, hexist⟩
  calc Module.finrank ℂ (khwSub ε (tensAct (kunits T) (pAdM ε β)) (Λ + pWt ε β p))
      ≤ Nat.card {q : pIdx ε β // Λ + pWt ε β p = Λ + pWt ε β q} := (ht.2 _).2
    _ = 1 := pPlus_card_eq_one ε β Λ p
end ReciprocityTheory.ChartRestriction.DS.HW
