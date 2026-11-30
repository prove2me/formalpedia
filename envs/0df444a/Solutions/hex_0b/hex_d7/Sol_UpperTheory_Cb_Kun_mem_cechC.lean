-- Prove2me | solution 1 for UpperTheory.Cb.Kun.mem_cechC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:37:22.823803+00:00
-- url     : https://prove2.me/submissions/662d60df-0a37-42f7-9fc4-a6500047e4ae

import Mathlib
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BicechC
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAndTotalDifferentialAdditiveSquareZero
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition
import Theorems.hex_53.hex_60.Thm_UpperTheory_Cb_Kun_val_of_pi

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
open GlobalTheory.PD
open scoped TensorProduct
open UpperTheory UpperTheory.Cb UpperTheory.Cb.Kun
variable {k : Type} [Field k] {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
  {E E' E'' : Type} [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E'] [AddCommGroup E''] [Module k E'']
namespace UpperTheory.Cb.Kun
theorem _root_.solution [Fintype ι] {F : Finset ι → Submodule k E} (hF : ∀ s t, s.Nonempty → s ⊆ t → F s ≤ F t) {p : ℕ}
    {a : coch F} (h : (grC F hF).π p a = a) : a.1 ∈ cechC F ((p : ℤ) - 1) := by
  refine Submodule.mem_pi.2 fun s _ => ?_
  split_ifs with hs
  · exact (mem_coch.1 a.2).2 s
  · rw [Submodule.mem_bot]
    rcases s.eq_empty_or_nonempty with rfl | h1
    · exact (mem_coch.1 a.2).1
    · refine val_of_pi hF h fun h2 => hs ⟨h1, ?_⟩
      rw [h2]
      ring
end UpperTheory.Cb.Kun
