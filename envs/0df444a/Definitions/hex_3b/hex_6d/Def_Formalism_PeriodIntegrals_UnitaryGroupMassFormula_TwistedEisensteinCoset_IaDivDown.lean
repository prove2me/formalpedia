-- Prove2me | Definitions.hex_3b.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedEisensteinCoset_IaDivDown
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedEisensteinCoset_IaDivDown
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T02:16:08.978835+00:00
-- url     : https://prove2.me/theorems/3b6dc205-0514-4441-84b5-74b415b3bb2b
-- title:
--   Ia Div Down
-- statement:
--   Definitions and structural lemmas for Ia Div Down, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TwistedEisensteinCoset/IaDivDown.lean

import Definitions.hex_fe.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedEisensteinCoset_Development
import Definitions.hex_5d.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedEisensteinCoset_UnitCongruentToInteger
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace PI.TwistedEisensteinNonvanishing.W
open Loc LocE
def NTAll : Prop := IntegerIntegralIffDvd ∧ IntegralApproximationByInteger ∧ ElementEqPrimePowerMulUnit ∧ ValuationExponentUnique ∧ UnitCongruentToInteger
section IntAtLem
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
end IntAtLem
section Val
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
def UnitAt (w : E) : Prop := w ≠ 0 ∧ IntAt P w ∧ IntAt P w⁻¹
open Classical in

def vq (a : E) : ℤ :=
  if h : ∃ e : ℤ, ∃ w : E, a = (qOf P : E) ^ e * w ∧ UnitAt P w then h.choose else 0
variable {P}
variable (hN : NTAll) (hp : (Ideal.absNorm P.asIdeal).Prime)
    (hq : ((Ideal.absNorm P.asIdeal : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2)
include hN hp hq
end Val
end PI.TwistedEisensteinNonvanishing.W


