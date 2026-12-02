-- Prove2me | solution 1 for Formalism.ExponentWindows.G.PT.exists_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:36:47.411051+00:00
-- url     : https://prove2.me/submissions/0604caf5-9458-44f7-83c9-682d74ba36c7

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.PT
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.PT
theorem _root_.solution {r : ℕ} (lam : Fin r → D) (h : LinearIndependent LL lam) (k : Fin r) :
    ∃ f : D →ₗ[LL] LL, ∀ j, f (lam j) = if j = k then 1 else 0 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination LL lam)
    (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 h))
  refine ⟨LinearMap.proj k ∘ₗ g, fun j => ?_⟩
  have h1 : lam j = Fintype.linearCombination LL lam (Pi.single j 1) := by
    rw [Fintype.linearCombination_apply_single, one_smul]
  have h2 : g (Fintype.linearCombination LL lam (Pi.single j 1)) = Pi.single j 1 :=
    LinearMap.congr_fun hg _
  rw [LinearMap.comp_apply, h1, h2, LinearMap.proj_apply, Pi.single_apply]
  simp only [eq_comm]
end Formalism.ExponentWindows.G.PT
