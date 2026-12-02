-- Prove2me | solution 1 for UnitaryProducts.frameOp_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:24:57.464291+00:00
-- url     : https://prove2.me/submissions/48cf7228-34f1-4129-89eb-649efd50ec35

module
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts
open UnitaryProducts.Corrector Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (h D E : 𝕄) :
    frameOp h (D - E) = frameOp h D - frameOp h E :=
  map_sub (positiveFrameSeries (adL h)) D E
end UnitaryProducts
