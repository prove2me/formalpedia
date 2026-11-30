-- Prove2me | Definitions.hex_de.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_AdaptedBasisEveryPlace
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_AdaptedBasisEveryPlace
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T17:36:21.888332+00:00
-- url     : https://prove2.me/theorems/dea6369f-6ac6-5791-8440-88831ec1fb41
-- title:
--   Adapted Basis Every Place
-- statement:
--   Definitions and structural lemmas for Adapted Basis Every Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/AdaptedBasisEveryPlace.lean

import Definitions.hex_b4.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HacFrame
import Definitions.hex_a5.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_AdaptInDet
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
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3 MassDataIdxSteps MassDataIdxStIm MassDataIdxSpl
open scoped Matrix TensorProduct
variable {D : D7}
end PIW.MassDataColumns


