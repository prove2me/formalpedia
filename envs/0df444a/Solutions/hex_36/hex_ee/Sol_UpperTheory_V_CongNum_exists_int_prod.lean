-- Prove2me | solution 1 for UpperTheory.V.CongNum.exists_int_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:43:17.897278+00:00
-- url     : https://prove2.me/submissions/3f2c6a00-2485-4b3b-a657-2382086b57ba

import Mathlib
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyScaledInverse
import Definitions.hex_99.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CongNum
import Theorems.hex_3a.hex_c5.Thm_UpperTheory_V_CongNum_exists_int_of_fixed
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.CongNum
namespace UpperTheory.V.CongNum
theorem _root_.solution {S : Type} [Fintype S] (f : S → ℂ) (hi : ∀ s, IsIntegral ℤ (f s))
    (hc : ∀ σ : ℂ ≃+* ℂ, ∃ e : S ≃ S, ∀ s, f (e s) = σ (f s)) : ∃ n : ℤ, (n : ℂ) = ∏ s, f s := by
  refine exists_int_of_fixed (IsIntegral.prod _ fun s _ => hi s) fun σ => ?_
  obtain ⟨e, he⟩ := hc σ
  rw [map_prod, ← e.prod_comp f]
  exact Finset.prod_congr rfl fun s _ => (he s).symm
end UpperTheory.V.CongNum
