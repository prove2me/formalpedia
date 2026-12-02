-- Prove2me | solution 1 for Formalism.L2.Col.mti_span_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:44:37.582969+00:00
-- url     : https://prove2.me/submissions/9ceefe99-20e6-4f31-8d55-13e681c1567d

import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_17.hex_da.Def_Formalism_LocalToGlobal_Columns_MtIsoVal
import Theorems.hex_08.hex_a0.Thm_Formalism_L2_Col_mti_ssB_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
open Formalism Formalism.L2 Formalism.L2.Col
variable {K K' : Type} [Field K] [Field K'] (s : K →+* K') {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (lam : ι → DomWeight n) :
    Submodule.span K' (Set.range fun F : VV K lam => ((mtiMapVV s lam F : VV K' lam) : Pol K' ι n)) = VV K' lam := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨F, rfl⟩
    exact (mtiMapVV s lam F).2
  · intro x hx
    rw [← (bVVfun_spec K' lam).2] at hx
    refine (Submodule.span_le.mpr ?_) hx
    rintro _ ⟨i, rfl⟩
    have hP := fun τ => mti_ssB_map s (lam τ).natW (i τ)
    choose P hP1 hP2 using hP
    have hmem : (∏ τ, Formalism.GradedWeylDivisibility.blockEmb K τ (P τ)) ∈ VV K lam :=
      Submodule.subset_span ⟨P, hP1, rfl⟩
    apply Submodule.subset_span
    refine ⟨⟨_, hmem⟩, ?_⟩
    show map s (∏ τ, Formalism.GradedWeylDivisibility.blockEmb K τ (P τ)) = bVVfun K' lam i
    rw [mti_map_ten, bVVfun, ten]
    exact Finset.prod_congr rfl fun τ _ => by rw [hP2]
end Formalism.L2.Col
