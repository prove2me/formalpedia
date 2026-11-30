-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaModX.localization_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:37:08.053359+00:00
-- url     : https://prove2.me/submissions/9eaa87fe-6d66-45f7-9aa5-a8dffb06a2e0

import Mathlib
import Definitions.hex_22.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton
import Definitions.hex_32.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_LatticeSubOrthogonalHolds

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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef IsDedekindDomain
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX
variable {E : Type} [Field E] [NumberField E] {V : Type} [AddCommGroup V] [Module (𝓞 E) V]
namespace PI.UnitaryGroupMassFormula.BetaModX
theorem _root_.solution (p : Ideal (𝓞 E)) [p.IsPrime] {L L' : Submodule (𝓞 E) V} (h : L ≤ L') :
    Formalism.HermitianLatticesTheory.localization₂ p L ≤ Formalism.HermitianLatticesTheory.localization₂ p L' := by
  intro x hx
  obtain ⟨s, hs, hsx⟩ : ∃ s ∈ p.primeCompl, s • x ∈ L := hx
  show ∃ s ∈ p.primeCompl, s • x ∈ L'
  exact ⟨s, hs, h hsx⟩
end PI.UnitaryGroupMassFormula.BetaModX
