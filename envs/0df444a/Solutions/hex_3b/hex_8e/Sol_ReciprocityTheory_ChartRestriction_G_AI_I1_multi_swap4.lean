-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.multi_swap4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:45:34.004232+00:00
-- url     : https://prove2.me/submissions/53e8341a-afd9-4db5-9c30-554226ba83ef

import Definitions.hex_73.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Exists
import Definitions.hex_cb.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MultiIsProjVarFOfRatDiv
import Theorems.hex_fc.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_cycEval_sub
import Theorems.hex_29.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_cycEval_sub_fun
import Theorems.hex_6b.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_cycEval_sum_smul
import Theorems.hex_ac.hex_38.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_ratDiv_eq_sub
import Theorems.hex_74.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_swap_cycle


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution {V : Ideal (MRingOver F ι)} {n : ℕ} (hV : IsProjVarF V (n + 2))
    (J : Ideal (MRingOver F ι) → ℤ) {f g t₁ t₂ : MRingOver F ι} {α β γ δ : K → ℕ}
    (hf : IsMultiHomog f α) (hg : IsMultiHomog g β) (ht₁ : IsMultiHomog t₁ γ)
    (ht₂ : IsMultiHomog t₂ δ) (hfV : f ∉ V) (hgV : g ∉ V) (ht₁V : t₁ ∉ V) (ht₂V : t₂ ∉ V)
    (hft₁ : ∀ W ∈ divSupp V f, t₁ ∉ W) (hft₂ : ∀ W ∈ divSupp V f, t₂ ∉ W)
    (hgt₁ : ∀ W ∈ divSupp V g, t₁ ∉ W) (hgt₂ : ∀ W ∈ divSupp V g, t₂ ∉ W) :
    cycEval (fun W => cycEval J (ratDiv W t₁ t₂)) (ratDiv V f g) =
      cycEval (fun W => cycEval J (ratDiv W f g)) (ratDiv V t₁ t₂) := by
  have hsw : ∀ (h t : MRingOver F ι) (β γ : K → ℕ), IsMultiHomog h β → IsMultiHomog t γ →
      h ∉ V → t ∉ V → (∀ W ∈ divSupp V h, t ∉ W) →
      cycEval (fun W => cycEval J (ratDiv W t 1)) (ratDiv V h 1) =
        cycEval (fun W => cycEval J (ratDiv W h 1)) (ratDiv V t 1) := by
    intro h t β γ hh ht hhV htV hht
    rw [← cycEval_sum_smul, ← cycEval_sum_smul, swap_cycle (n := n) hV hh ht hhV htV hht]
  have fe : (fun W => cycEval J (ratDiv W t₁ t₂)) =
      fun W => cycEval J (ratDiv W t₁ 1) - cycEval J (ratDiv W t₂ 1) :=
    funext fun W => by rw [ratDiv_eq_sub W t₁ t₂, cycEval_sub]
  have fe' : (fun W => cycEval J (ratDiv W f g)) =
      fun W => cycEval J (ratDiv W f 1) - cycEval J (ratDiv W g 1) :=
    funext fun W => by rw [ratDiv_eq_sub W f g, cycEval_sub]
  rw [fe, fe', ratDiv_eq_sub V f g, ratDiv_eq_sub V t₁ t₂]
  simp only [cycEval_sub_fun, cycEval_sub]
  rw [hsw f t₁ α _ hf ht₁ hfV ht₁V hft₁, hsw f t₂ α _ hf ht₂ hfV ht₂V hft₂,
    hsw g t₁ β _ hg ht₁ hgV ht₁V hgt₁, hsw g t₂ β _ hg ht₂ hgV ht₂V hgt₂]
  ring
end ReciprocityTheory.ChartRestriction.G.AI.I1
