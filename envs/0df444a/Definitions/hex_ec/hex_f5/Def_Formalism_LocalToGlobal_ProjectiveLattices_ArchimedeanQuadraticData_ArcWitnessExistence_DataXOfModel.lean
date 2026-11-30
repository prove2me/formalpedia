-- Prove2me | Definitions.hex_ec.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcWitnessExistence_DataXOfModel
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcWitnessExistence_DataXOfModel
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T21:11:56.035326+00:00
-- url     : https://prove2.me/theorems/ecf5578b-d3b4-58b8-8242-a4084a9c930b
-- title:
--   Data XOf Model
-- statement:
--   Definitions and structural lemmas for Data XOf Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/ArcWitnessExistence/DataXOfModel.lean

import Definitions.hex_b1.hex_a7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcLineFunctions_ArcDatumIsArcPointBasis
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_32.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ModelLat
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Pj Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.PullbackSections
namespace Formalism.L2.Pj.QAt
variable {D : D7}
def DataXOfModelSt (T : Top D) (j : ℕ) : Prop :=
  ∀ (_h : LawsCore T.toCore), ReciprocityTheory.ChartRestriction.G.PullbackSections.GamAt T → InR D j → ∀ (large₂ : SizeData₂ D) (w : WeightFamilies.Wt D j), SupBoundPageRows D large₂ w → 2 ≤ large₂.sc.L →
    ∀ (σ₀ : T.Q.c.F →+* ℂ), GoodEmb T.Q.c σ₀ → ∀ (k : (T.U j σ₀).Comp),
    ∃ Xx : DataX D.host.E D.R.r, Xx.toData = (T.U j σ₀).X k ∧ Xx.g = T.Q.l.M ∧
      Real.log Xx.NA ≤ (fdeg D.host.E : ℝ) * Real.log (rdE D.host.E) ∧ Real.log Xx.NC ≤ 2 * large₂.sc.L ∧
      Xx.Λ = Submodule.span (𝓞 D.host.E) {v | ∃ a ∈ D.host.AA, ∃ u ∈ Xx.L', v = a • u}
end Formalism.L2.Pj.QAt


