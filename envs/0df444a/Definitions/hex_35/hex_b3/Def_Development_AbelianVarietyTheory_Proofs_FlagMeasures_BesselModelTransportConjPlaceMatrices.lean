-- Prove2me | Definitions.hex_35.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelTransportConjPlaceMatrices
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelTransportConjPlaceMatrices
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T06:53:33.024765+00:00
-- url     : https://prove2.me/theorems/35b380a9-3411-5445-be6c-94720a50f5e6
-- title:
--   Bessel Model Transport Conj Place Matrices
-- statement:
--   Definitions and structural lemmas for Bessel Model Transport Conj Place Matrices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselModelTransportConjPlaceMatrices.lean

import Mathlib
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordEquivSymmApply
import Definitions.hex_db.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTransportIsometryFrameAdapted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom GlobalTheory.CovDomGrp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CovDomGrp.Transp
end GlobalTheory.CovDomGrp.Transp


