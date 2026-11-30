-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.aCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:14:10.080667+00:00
-- url     : https://prove2.me/submissions/ed61460a-9c9f-433a-b1d2-a5bf49f8cd37

import Definitions.hex_36.hex_d0.Def_Formalism_WachLatticeTwists_HodgeTateChains_Statement
import Definitions.hex_77.hex_19.Def_Formalism_WindowSums_AnnihilatorPolynomials_ValProd
import Definitions.hex_25.hex_d6.Def_Formalism_WindowSums_AnnihilatorPolynomials_ZpowVal
import Definitions.hex_f5.hex_2a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MinimalExponentAttained
import Theorems.hex_eb.hex_64.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_ceilE_le_floor
import Theorems.hex_e7.hex_d8.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_ceilE_le_self
import Theorems.hex_cb.hex_d9.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_val_factorial_pred
import Theorems.hex_25.hex_8c.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_cPrime_eq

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
theorem _root_.solution : StatACount := by
  intro ℓ hℓ s e
  obtain ⟨d, rfl⟩ : ∃ d, ℓ = d + 2 := ⟨ℓ - 2, by have := hℓ.two_le; omega⟩
  refine ⟨cPrime_eq _ hℓ s e, ?_, ?_⟩
  · rw [cPrime_eq _ hℓ s e]
    unfold beta aTB
    split_ifs with h0
    · subst h0
      have : ceilE (d + 2) 0 = 0 := by have := ceilE_le_self d 0; omega
      rw [this]; simp
    · rw [val_factorial_pred _ hℓ e (by omega)]
      push_cast
      ring
  · unfold aTB
    split_ifs with h0
    · subst h0
      generalize 0 / (d + 2 - 1) = c
      omega
    · have := ceilE_le_floor d e
      omega
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
