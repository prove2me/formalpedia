-- Prove2me | solution 1 for Formalism.IndefR.Eqv.AdelDual.exists_nat_val_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:52:04.915114+00:00
-- url     : https://prove2.me/submissions/cfd8c702-da5a-4df4-b33c-dcf82ec037e1

import Mathlib
import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA
import Definitions.hex_89.hex_6c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_EqZeroOfMemFactorial
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.AdelDual
open Filter Topology
open IsDedekindDomain NumberField
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.IndefR.Eqv.AdelDual
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) :
    ∃ N : ℕ, 1 ≤ N ∧ Valued.v ((N : ℕ) : v.adicCompletion F) < 1 := by
  refine ⟨Ideal.absNorm v.asIdeal, ?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  · have e : ((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion F) = (((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 F) :
        v.adicCompletion F) := by
      exact (map_natCast (algebraMap (𝓞 F) (v.adicCompletion F)) _).symm
    rw [e, HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact Ideal.absNorm_mem _
end Formalism.IndefR.Eqv.AdelDual
