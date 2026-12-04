-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.StabB.indQ_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:23:23.498265+00:00
-- url     : https://prove2.me/submissions/9bd69ab8-4e7e-4831-afb0-b84a9e0ea287

import Mathlib
import Definitions.hex_6d.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DimFormCOfThree
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_fc.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_StabBoundHolds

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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.StabB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
variable {T : D.host.E}
namespace PI.UnitaryDimensionFormula.StabB
theorem _root_.solution (F0 : FlagG (VS D) D.R.rS T) (g : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hp : ∀ y ∈ perpS (VS D) F0.X, g y ∈ perpS (VS D) F0.X) (hX : ∀ x ∈ F0.X, g x = x)
    (x : perpS (VS D) F0.X) (hx : g x.1 ∈ perpS (VS D) F0.X) :
    indQ F0 g hp hX (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨g x.1, hx⟩ := by
  rfl
end PI.UnitaryDimensionFormula.StabB
