-- Prove2me | Definitions.hex_44.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeoActOfTiesOfEquivAll
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeoActOfTiesOfEquivAll
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-09T18:58:44.606536+00:00
-- url     : https://prove2.me/theorems/4418f1f4-46f6-5282-a8b3-e98c9b8a377a
-- title:
--   Geo Act Of Ties Of Equiv All
-- statement:
--   Definitions and structural lemmas for Geo Act Of Ties Of Equiv All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeoActOfTiesOfEquivAll.lean

import Mathlib
import Definitions.hex_11.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivariantUnitConstantsGoodEmbeddingStatement
import Definitions.hex_14.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricActionCoveringGroupOfCoreEquivarianceStatement
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory
end GlobalTheory


