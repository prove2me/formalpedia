-- Prove2me | solution 1 for PI.SelfDualHermitianLattices.Hd.locE_exists_nonF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:28:29.174074+00:00
-- url     : https://prove2.me/submissions/fe17b920-97b5-4fcc-9209-fdb60546e7d5

import Definitions.hex_c4.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselianStabilizerConjugacy_IsSelfDual
import Definitions.hex_0d.hex_d9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselianStabilizerConjugacy_LocEExistsDelta
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
set_option linter.style.haveILetI false
open ValuativeRel
open PI PI.SelfDualHermitianLattices PI.SelfDualHermitianLattices.Hd
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
namespace PI.SelfDualHermitianLattices.Hd
theorem _root_.solution (L : LocE F E) : ∃ s : E, s ∉ Set.range (algebraMap F E) := by
  by_contra h
  push Not at h
  have h1 : Module.finrank F E ≤ 1 := by
    apply finrank_le_one (1 : E)
    intro w
    obtain ⟨c, hc⟩ := h w
    exact ⟨c, by rw [Algebra.smul_def, mul_one, hc]⟩
  have := L.rank
  omega
end PI.SelfDualHermitianLattices.Hd
