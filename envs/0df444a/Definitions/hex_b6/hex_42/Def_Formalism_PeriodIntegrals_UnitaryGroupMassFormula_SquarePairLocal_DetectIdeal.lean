-- Prove2me | Definitions.hex_b6.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_DetectIdeal
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_DetectIdeal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T22:36:06.07204+00:00
-- url     : https://prove2.me/theorems/b642b690-3c24-5a5b-91f4-a92ede7dd64c
-- title:
--   Detect Ideal
-- statement:
--   Definitions and structural lemmas for Detect Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SquarePairLocal/DetectIdeal.lean

import Definitions.hex_d7.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_PowerSeriesExpansionImageDenseWithDenominator
import Theorems.hex_9a.hex_9b.Thm_PI_SqPairLocal_Mdl_sigK_mem
import Theorems.hex_f8.hex_6a.Thm_PI_SqPairLocal_Mdl_sigK_sigK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum WithZero IsLocalRing Topology Filter
namespace PI.SqPairLocal.Mdl
open PI.SqPairLocal Formalism.BasicNotions.Examples₂
variable {E : Type} [Field E] [NumberField E] [StarRing E] (v : HeightOneSpectrum (𝓞 E))
section Sig
variable (hv : v.asIdeal.comap (cj E) = v.asIdeal)
def sigR : v.adicCompletionIntegers E →+* v.adicCompletionIntegers E :=
  (sigK v hv).restrict (v.adicCompletionIntegers E) (v.adicCompletionIntegers E)
    (fun x hx => sigK_mem v hv x hx)
theorem sigR_coe (x : v.adicCompletionIntegers E) :
    ((sigR v hv x : v.adicCompletionIntegers E) : v.adicCompletion E) = sigK v hv x := rfl
theorem sigR_sigR (x : v.adicCompletionIntegers E) : sigR v hv (sigR v hv x) = x :=
  Subtype.ext (by rw [sigR_coe, sigR_coe, sigK_sigK])
def sigO : v.adicCompletionIntegers E ≃+* v.adicCompletionIntegers E :=
  RingEquiv.ofRingHom (sigR v hv) (sigR v hv)
    (RingHom.ext fun x => sigR_sigR v hv x) (RingHom.ext fun x => sigR_sigR v hv x)
end Sig
end PI.SqPairLocal.Mdl
namespace PI.SqPairLocal
end PI.SqPairLocal


