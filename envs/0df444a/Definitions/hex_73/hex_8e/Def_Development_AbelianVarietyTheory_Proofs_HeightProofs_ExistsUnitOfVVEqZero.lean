-- Prove2me | Definitions.hex_73.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsUnitOfVVEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsUnitOfVVEqZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:46:48.641478+00:00
-- url     : https://prove2.me/theorems/738e2337-03dd-5eea-97b1-b85e6772956f
-- title:
--   Exists Unit Of VVEq Zero
-- statement:
--   Definitions and structural lemmas for Exists Unit Of VVEq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsUnitOfVVEqZero.lean

import Mathlib
import Definitions.hex_76.hex_80.Def_Formalism_LocalToGlobal_ProjectiveLattices_NumericalH1Condition
import Definitions.hex_03.hex_9c.Def_Formalism_LocalToGlobal_ProjectiveLattices_HeightF1OfData
import Definitions.hex_00.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DivFinOfLawA3
import Definitions.hex_6d.hex_ce.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompTie
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_92.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnTrdegOf
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_7b.hex_2f.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NotOverAndTriv
import Definitions.hex_5f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFrameShiftFrShFin
import Definitions.hex_aa.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_KapFgTrdeg
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.Reg
namespace GlobalTheory.HeightTop.Ties
section
open ReciprocityTheory.ChartRestriction.G.T0 GlobalTheory.Height.OrderTieGuards
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
end
end GlobalTheory.HeightTop.Ties


