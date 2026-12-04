-- Prove2me | solution 1 for Formalism.L2.Ker.ab_norm_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:44:57.961133+00:00
-- url     : https://prove2.me/submissions/d8436c9a-228c-4357-be13-ef5a6bf873c5

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Definitions.hex_89.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_AbsoluteValueInertPrimes
import Theorems.hex_e3.hex_60.Thm_Formalism_L2_Ker_ab_cO_coe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_91.hex_c4.Thm_Formalism_L2_Col_rlh_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable (X : Fields)
namespace Formalism.L2.Ker
theorem _root_.solution (hX : X.Ok) (a : 𝓞 X.E) : ∃ k : 𝓞 X.F, algebraMap (𝓞 X.F) (𝓞 X.E) k = a * cO X.E a := by
  have h1 : star ((a * cO X.E a : 𝓞 X.E) : X.E) = ((a * cO X.E a : 𝓞 X.E) : X.E) := by
    show star (algebraMap (𝓞 X.E) X.E (a * cO X.E a)) = algebraMap (𝓞 X.E) X.E (a * cO X.E a)
    rw [map_mul, ab_cO_coe, star_mul', star_star, mul_comm]
  obtain ⟨k, hk⟩ := (rlh_fixed hX _).1 h1
  have hint : IsIntegral ℤ k := by
    have h2 : IsIntegral ℤ (algebraMap X.F X.E k) := by
      rw [hk]
      exact RingOfIntegers.isIntegral_coe _
    exact (isIntegral_algebraMap_iff (algebraMap X.F X.E).injective).1 h2
  refine ⟨⟨k, hint⟩, ?_⟩
  apply RingOfIntegers.ext
  exact hk
end Formalism.L2.Ker
