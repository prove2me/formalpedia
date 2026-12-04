-- Prove2me | solution 1 for GlobalTheory.UnramCompletion.exists_global_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:00:29.719189+00:00
-- url     : https://prove2.me/submissions/39983048-ffa3-43c8-a599-2c741be51032

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfValuedEq
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_d5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrFrobeniusLift
import Theorems.hex_e6.hex_f9.Thm_GlobalTheory_UnramCompletion_exists_eq_pow_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open GlobalTheory GlobalTheory.UnramCompletion
variable {E : Type} [Field E] [NumberField E] (Q : HeightOneSpectrum (𝓞 E))
namespace GlobalTheory.UnramCompletion
theorem _root_.solution {π : Q.adicCompletionIntegers E}
    (hπ : Valued.v (π : Q.adicCompletion E) = exp (-1 : ℤ)) (y : Q.adicCompletionIntegers E) (k : ℕ) :
    ∃ (x : 𝓞 E) (z : Q.adicCompletionIntegers E),
      algebraMap (𝓞 E) (Q.adicCompletionIntegers E) x = y + π ^ k * z := by
  obtain ⟨s, hs⟩ := Idele.exists_valued_sub_le Q (a := (y : Q.adicCompletion E)) y.2 k
  rw [Valuation.map_sub_swap] at hs
  obtain ⟨z, hz⟩ := exists_eq_pow_mul Q hπ k hs
  refine ⟨s, z, Subtype.ext ?_⟩
  change algebraMap E (Q.adicCompletion E) (algebraMap (𝓞 E) E s) =
    (y : Q.adicCompletion E) + (π : Q.adicCompletion E) ^ k * z
  rw [← hz]; ring
end GlobalTheory.UnramCompletion
