-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.gp_mem_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T10:19:42.752175+00:00
-- url     : https://prove2.me/submissions/691932b8-b2b4-4ce6-ad32-46bebb98a55b

import Mathlib
import Definitions.hex_4e.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LocPBLatTransport
import Definitions.hex_1d.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpLocPSubE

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
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (p : Ideal (𝓞 E)) [p.IsPrime]
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution {M N : Submodule (𝓞 E) S.V} {c : E} {k : S.V} :
    k ∈ gpK p M N c ↔ ∃ μ ∈ Formalism.HermitianLatticesTheory.localization₂ p M, ∃ ν ∈ Formalism.HermitianLatticesTheory.localization₂ p N, k = μ + c • ν := Iff.rfl
end PI.TermAttrConst.UnitaryGroupMassFormula
