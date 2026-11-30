-- Prove2me | Definitions.hex_8e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LeviSizesMeasurable
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LeviSizesMeasurable
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T15:57:09.716699+00:00
-- url     : https://prove2.me/theorems/8e27c12e-c1d4-5cae-8810-01578748896d
-- title:
--   Levi Sizes Measurable
-- statement:
--   Definitions and structural lemmas for Levi Sizes Measurable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/LeviSizesMeasurable.lean

import Definitions.hex_6a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AlgebraMapIntMemIntAd
import Definitions.hex_f9.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ParabolicDecomposition
import Definitions.hex_f4.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NatSmulMulEq
import Theorems.hex_24.hex_d3.Thm_PI_IwaMeasEx_AfT_isTopologicalRing_tAf
import Theorems.hex_12.hex_db.Thm_PI_IwaMeasEx_AfT_t2Space_finite_adeles_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.IwaMeasEx.Nrm
open Matrix NumberField Topology Filter MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates Formalism.L2.S.S7.DensDefs
  Formalism.L2.S.S7.WittLeviSubgroups Formalism.L2.S.S7.PositiveOrthantChangeOfVariables Formalism.L2.S.S7.GLOne
open scoped TensorProduct nonZeroDivisors
section Top
variable (I : AutInst)
attribute [local instance] AfT.tAf
theorem topRing : IsTopologicalRing (AEf I) := AfT.isTopologicalRing_tAf I
theorem t2 : T2Space (AEf I) := AfT.t2Space_finite_adeles_ext I
attribute [local instance] topRing t2
def mAf : MeasurableSpace (AEf I) := borel (AEf I)
attribute [local instance] mAf
theorem borel_mAf : BorelSpace (AEf I) := ⟨rfl⟩
attribute [local instance] borel_mAf
def Bs (𝔞 : FractionalIdeal (𝓞 I.E)⁰ I.E) : Set (AEf I) :=
  {x | ∃ b ∈ (𝔞 : Submodule (𝓞 I.E) I.E), ∃ N : ℕ, 1 ≤ N ∧ (N : I.E) ∈ (𝔞 : Submodule (𝓞 I.E) I.E) ∧
    ∃ z ∈ IntAf I.F I.E, x = iE I b + iE I N * z}
def Sa (𝔞 : FractionalIdeal (𝓞 I.E)⁰ I.E) : Set (AEf I) :=
  Bs I 𝔞 ∩ ⋂ 𝔟 : {𝔟 : FractionalIdeal (𝓞 I.E)⁰ I.E // 𝔟 ≠ 0 ∧ 𝔟 < 𝔞}, (Bs I 𝔟.1)ᶜ
open Classical in

def hq (u : AEf I) : ℚ := if h : IsUnit u then (FractionalIdeal.absNorm (FI I h.unit))⁻¹ else 0
end Top
attribute [local instance] AfT.tAf topRing t2 mAf borel_mAf
end PI.IwaMeasEx.Nrm
end


