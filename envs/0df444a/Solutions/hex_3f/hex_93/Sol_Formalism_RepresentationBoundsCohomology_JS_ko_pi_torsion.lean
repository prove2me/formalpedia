-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JS.ko_pi_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:19:37.943036+00:00
-- url     : https://prove2.me/submissions/05437253-6e64-4a4e-a100-73e5a97ca0c7

import Definitions.hex_96.hex_de.Def_Formalism_WachLatticeTwists_TorsionKernelSplitting_TorsionKernelProofs_TheoremNFiveTopSplitHZero
import Definitions.hex_19.hex_11.Def_Formalism_WachLatticeTwists_TorsionKernelSplitting_TorsionKernelProofs_KerTors
import Definitions.hex_12.hex_fe.Def_Formalism_WachLatticeTwists_TorsionKernelSplitting_TorsionKernelProofs_SplitText

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JS
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR
namespace Formalism.RepresentationBoundsCohomology.JS
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] (rr : Type) [Fintype rr]
    (z : rr → KO O) : ∃ c : O, c ≠ 0 ∧ c • z = 0 := by
  have h1 : ∀ k, ∃ c : O, c ≠ 0 ∧ c • z k = 0 := by
    intro k
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (z k)
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) x
    refine ⟨b, nonZeroDivisors.ne_zero hb, ?_⟩
    rw [← hx, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
    refine ⟨a, ?_⟩
    have hb0 : algebraMap O (FractionRing O) b ≠ 0 := by
      simpa using nonZeroDivisors.ne_zero hb
    rw [Algebra.smul_def, mul_div_cancel₀ _ hb0]
  choose c hc0 hc using h1
  refine ⟨∏ k, c k, Finset.prod_ne_zero_iff.2 fun k _ => hc0 k, funext fun k => ?_⟩
  rw [Pi.smul_apply, ← Finset.mul_prod_erase univ c (Finset.mem_univ k), mul_comm, mul_smul, hc k,
    smul_zero]
  rfl
end Formalism.RepresentationBoundsCohomology.JS
