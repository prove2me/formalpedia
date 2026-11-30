-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.multilin_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:45:34.824915+00:00
-- url     : https://prove2.me/submissions/1a2fa0fb-cef7-4f65-84a4-92b4f816cbac

import Definitions.hex_73.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Exists
import Definitions.hex_cb.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MultiIsProjVarFOfRatDiv
import Theorems.hex_1c.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_multi_isRatSection_mul
import Theorems.hex_d4.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_cycEval_add
import Theorems.hex_6c.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isRatSection_sec
import Theorems.hex_cf.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_ratDiv_mul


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
theorem _root_.solution {I : IFamily F ι} (hI : IsFieldIntersection I) {V : Ideal (MRingOver F ι)}
    {n : ℕ} (hV : IsProjVarF V (n + 1)) (L : Fin n → K → ℤ) (a b : K → ℤ) :
    I V (n + 1) (Fin.snoc (α := fun _ => K → ℤ) L (a + b)) =
      I V (n + 1) (Fin.snoc (α := fun _ => K → ℤ) L a) +
        I V (n + 1) (Fin.snoc (α := fun _ => K → ℤ) L b) := by
  have hs := isRatSection_sec (F := F) (ι := ι) hV.1 a
  have hs' := isRatSection_sec (F := F) (ι := ι) hV.1 b
  obtain ⟨-, -, -, -, hf, hg, -⟩ := id hs
  obtain ⟨-, -, -, -, hf', hg', -⟩ := id hs'
  rw [hI.2 V n L _ _ _ hV (multi_isRatSection_mul hV.1.1 hs hs'), hI.2 V n L _ _ _ hV hs,
    hI.2 V n L _ _ _ hV hs', ratDiv_mul hV.1.1 hf hg hf' hg', cycEval_add]
end ReciprocityTheory.ChartRestriction.G.AI.I1
