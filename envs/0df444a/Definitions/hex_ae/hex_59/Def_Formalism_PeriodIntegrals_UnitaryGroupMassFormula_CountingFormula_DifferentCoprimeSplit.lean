-- Prove2me | Definitions.hex_ae.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentCoprimeSplit
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentCoprimeSplit
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:27:12.256091+00:00
-- url     : https://prove2.me/theorems/ae59d05c-bd37-5546-b90b-460444dca5d5
-- title:
--   Different Coprime Split
-- statement:
--   Definitions and structural lemmas for Different Coprime Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DifferentCoprimeSplit.lean

import Mathlib
import Definitions.hex_b5.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnimodOneGenus
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_9b.hex_a7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemInvCoe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
abbrev ddI (D : D7) : Ideal (𝓞 D.host.E) :=
  Ideal.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) (differentIdeal ℤ (𝓞 D.host.F))
def DdOffG : Prop :=
  ∀ (D : D7) (P : HeightOneSpectrum (𝓞 D.host.E)), ((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal → ¬ ddI D ≤ P.asIdeal
section LocLemmas
variable {E : Type} [Field E] [NumberField E]
variable {V : Type} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
end LocLemmas
section XS
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
end XS
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW


