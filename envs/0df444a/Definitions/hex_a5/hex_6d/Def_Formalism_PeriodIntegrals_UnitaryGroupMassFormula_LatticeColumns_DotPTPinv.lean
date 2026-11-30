-- Prove2me | Definitions.hex_a5.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_DotPTPinv
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_DotPTPinv
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T17:25:29.068301+00:00
-- url     : https://prove2.me/theorems/a56d2bb6-0c42-5285-a282-05b3b761e1a2
-- title:
--   Dot PTPinv
-- statement:
--   Definitions and structural lemmas for Dot PTPinv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/DotPTPinv.lean

import Definitions.hex_b6.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdaptRed
import Definitions.hex_9f.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsAdaptedColumn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PIW.MassDataColumns
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl
  MassDataIdxFrA MassDataIdxAdA MassDataIdxSteps Formalism.FourierDecayAlt.S3
open scoped Matrix TensorProduct
variable {D : D7}
section B
variable (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (P : GL (IdxD D) (FpX X p))
end B
end PIW.MassDataColumns


