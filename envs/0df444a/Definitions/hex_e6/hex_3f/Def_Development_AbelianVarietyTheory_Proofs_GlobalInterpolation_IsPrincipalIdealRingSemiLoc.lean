-- Prove2me | Definitions.hex_e6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingSemiLoc
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingSemiLoc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T07:51:54.188069+00:00
-- url     : https://prove2.me/theorems/e63f621f-4dec-4a76-9029-6ca5274c7b17
-- title:
--   Is Principal Ideal Ring Semi Loc
-- statement:
--   Definitions and structural lemmas for Is Principal Ideal Ring Semi Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsPrincipalIdealRingSemiLoc.lean

import Mathlib
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_45.hex_51.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemIffForallMemLocalizeRingOfIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.LocalLattice
noncomputable section
namespace GlobalTheory.SemiLocalFrame
variable {F : Type} [Field F] [NumberField F] (E : Type) [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
theorem algebraMapSubmonoid_le :
    Algebra.algebraMapSubmonoid (𝓞 E) v.asIdeal.primeCompl ≤ (𝓞 E)⁰ :=
  algebraMapSubmonoid_le_nonZeroDivisors_of_faithfulSMul _ v.asIdeal.primeCompl_le_nonZeroDivisors
def semiLoc : Subalgebra (𝓞 E) E :=
  Localization.subalgebra.ofField E (Algebra.algebraMapSubmonoid (𝓞 E) v.asIdeal.primeCompl)
    (algebraMapSubmonoid_le E v)
instance isLocalization_semiLoc :
    IsLocalization (Algebra.algebraMapSubmonoid (𝓞 E) v.asIdeal.primeCompl) (semiLoc E v) :=
  Localization.subalgebra.isLocalization_ofField E _ _
instance isFractionRing_semiLoc : IsFractionRing (semiLoc E v) E :=
  Localization.subalgebra.isFractionRing_ofField E _ _
instance isPrincipalIdealRing_semiLoc : IsPrincipalIdealRing (semiLoc E v) :=
  haveI : IsDedekindDomain (semiLoc E v) :=
    IsLocalization.isDedekindDomain (𝓞 E) (algebraMapSubmonoid_le E v) _
  IsDedekindDomain.isPrincipalIdealRing_localization_over_prime (𝓞 E) v.asIdeal v.ne_bot
variable {E}
end GlobalTheory.SemiLocalFrame


