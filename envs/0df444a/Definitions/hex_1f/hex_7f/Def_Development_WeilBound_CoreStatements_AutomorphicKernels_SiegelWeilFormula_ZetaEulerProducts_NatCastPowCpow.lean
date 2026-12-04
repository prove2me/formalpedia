-- Prove2me | Definitions.hex_1f.hex_7f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_NatCastPowCpow
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_NatCastPowCpow
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T16:08:37.173275+00:00
-- url     : https://prove2.me/theorems/1f7fb36f-7f0d-5547-af0f-c07696b684f4
-- title:
--   Nat Cast Pow Cpow
-- statement:
--   Definitions and structural lemmas for Nat Cast Pow Cpow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ZetaEulerProducts/NatCastPowCpow.lean

import Definitions.hex_e6.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenLowOf
import Definitions.hex_c7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldAdicCompletionTensorOfInert
import Definitions.hex_4f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotIsFieldAdicCompletionTensorOfSplit
import Definitions.hex_93.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticUnramifiedIffInertOrSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
namespace PositivityTheory.Lord
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def badSet : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | ¬ ∀ w : HeightOneSpectrum (𝓞 E), w.asIdeal.LiesOver v.asIdeal → Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal}
theorem fib_finite (v : HeightOneSpectrum (𝓞 F)) :
    {P : HeightOneSpectrum (𝓞 E) | P.asIdeal.LiesOver v.asIdeal}.Finite := by
  refine ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 E)).preimage
    (Set.injOn_of_injective (fun a b h => HeightOneSpectrum.ext h))).subset ?_
  intro P hP
  exact ⟨P.isPrime, hP⟩
noncomputable def fib (v : HeightOneSpectrum (𝓞 F)) : Finset (HeightOneSpectrum (𝓞 E)) :=
  (fib_finite F E v).toFinset
end PositivityTheory.Lord


