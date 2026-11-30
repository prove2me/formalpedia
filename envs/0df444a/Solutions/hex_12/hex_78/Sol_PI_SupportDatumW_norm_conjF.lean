-- Prove2me | solution 1 for PI.SupportDatumW.norm_conjF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:26:23.509458+00:00
-- url     : https://prove2.me/submissions/c321362a-bc2f-47bb-aa6a-d7f709946c38

import Mathlib
import Definitions.hex_aa.hex_e4.Def_Formalism_PeriodIntegrals_SupportParts
import Definitions.hex_4f.hex_55.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocProdFormula
import Definitions.hex_e6.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_Development

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SupportDatumW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.SupportDatumW
theorem _root_.solution (D : Formalism.BasicNotions.D7) (x : D.host.E) :
    Algebra.norm ℚ (D.conjF x) = Algebra.norm ℚ x := by
  let σ : D.host.E →ₐ[ℚ] D.host.E := D.conjF.restrictScalars ℚ
  have hb : Function.Bijective σ := Algebra.IsAlgebraic.algHom_bijective σ
  exact Algebra.norm_eq_of_algEquiv (AlgEquiv.ofBijective σ hb) x
end PI.SupportDatumW
