-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.iBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:38:44.870784+00:00
-- url     : https://prove2.me/submissions/6a7caa31-2f4c-40e1-b518-0650e9873daf

import Definitions.hex_36.hex_d0.Def_Formalism_WachLatticeTwists_HodgeTateChains_Statement
import Definitions.hex_77.hex_19.Def_Formalism_WindowSums_AnnihilatorPolynomials_ValProd
import Definitions.hex_25.hex_d6.Def_Formalism_WindowSums_AnnihilatorPolynomials_ZpowVal
import Definitions.hex_f5.hex_2a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MinimalExponentAttained
import Theorems.hex_e7.hex_d8.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_ceilE_le_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatIBound := by
  intro ℓ hℓ s e
  obtain ⟨d, rfl⟩ : ∃ d, ℓ = d + 2 := ⟨ℓ - 2, by have := hℓ.two_le; omega⟩
  have h := ceilE_le_self d e
  unfold beta
  split_ifs with h0
  · subst h0
    have : ceilE (d + 2) 0 = 0 := by omega
    rw [this]; push_cast; omega
  · have : (ceilE (d + 2) e : ℤ) ≤ e := by exact_mod_cast h
    have h3 : (0 : ℤ) ≤ padicValNat (d + 2) (e - 1).factorial := by positivity
    linarith
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
