-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.DivisorCycleSwap.mem_minimalPrimes_of_mem_divSupp_divSupp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:53:09.537591+00:00
-- url     : https://prove2.me/submissions/d5c9a3af-85db-4992-aae0-ce0cf2e68cca

import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_d5.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection
import Definitions.hex_8f.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_SwapLoc
import Definitions.hex_f6.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemMinimalPrimesOfMemDivSuppDivSupp
import Theorems.hex_42.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_DivisorCycleSwap_not_lt_of_dim_eq
import Theorems.hex_08.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_DivisorCycleSwap_isRelevant_of_le
import Theorems.hex_75.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isProjVarF_of_mem_divSupp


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
open SwapLoc
open ReciprocityTheory.ChartRestriction.G.AI.I1.DivisorCycleSwap
namespace ReciprocityTheory.ChartRestriction.G.AI.I1.DivisorCycleSwap
theorem _root_.solution {V W Z : Ideal (MRingOver F ι)} {n : ℕ}
    {f t : MRingOver F ι} {α β : K → ℕ} (hV : IsProjVarF V (n + 2)) (hf : IsMultiHomog f α)
    (ht : IsMultiHomog t β) (hfV : f ∉ V) (hft : ∀ W ∈ divSupp V f, t ∉ W)
    (hW : W ∈ divSupp V f) (hZ : Z ∈ divSupp W t) :
    Z ∈ (V ⊔ Ideal.span {f} ⊔ Ideal.span {t}).minimalPrimes := by
  have hWd := isProjVarF_of_mem_divSupp (n := n + 1) hV hf hfV hW
  have hZd := isProjVarF_of_mem_divSupp hWd ht (hft W hW) hZ
  have hWZ : W ≤ Z := le_sup_left.trans hZ.1.1.2
  have hle : V ⊔ Ideal.span {f} ⊔ Ideal.span {t} ≤ Z :=
    sup_le (hW.1.1.2.trans hWZ) (le_sup_right.trans hZ.1.1.2)
  refine ⟨⟨hZ.1.1.1, hle⟩, fun Q ⟨hQ, hQle⟩ hQZ => ?_⟩
  by_contra hZQ
  have hlt : Q < Z := lt_of_le_of_ne hQZ fun e => hZQ (e ▸ le_rfl)
  obtain ⟨W', hW', hW'Q⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hQle)
  have hW'd : W' ∈ divSupp V f := ⟨hW', isRelevant_of_le hZ.2 (hW'Q.trans hQZ)⟩
  obtain ⟨Q', hQ', hQ'Q⟩ :=
    Ideal.exists_minimalPrimes_le (sup_le hW'Q (le_sup_right.trans hQle) :
      W' ⊔ Ideal.span {t} ≤ Q)
  have hQ'd : Q' ∈ divSupp W' t := ⟨hQ', isRelevant_of_le hZ.2 (hQ'Q.trans hQZ)⟩
  have h1 := isProjVarF_of_mem_divSupp (n := n + 1) hV hf hfV hW'd
  have h2 := isProjVarF_of_mem_divSupp h1 ht (hft W' hW'd) hQ'd
  haveI := hQ'.1.1
  haveI := hZ.1.1.1
  exact not_lt_of_dim_eq (hQ'Q.trans_lt hlt) h2.2 hZd.2
end ReciprocityTheory.ChartRestriction.G.AI.I1.DivisorCycleSwap
