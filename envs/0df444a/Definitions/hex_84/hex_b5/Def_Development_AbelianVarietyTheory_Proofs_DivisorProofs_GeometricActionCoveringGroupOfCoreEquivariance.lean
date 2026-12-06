-- Prove2me | Definitions.hex_84.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricActionCoveringGroupOfCoreEquivariance
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricActionCoveringGroupOfCoreEquivariance
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T19:00:07.093744+00:00
-- url     : https://prove2.me/theorems/84b53fe7-dd2c-59b2-ae9f-eeeba5b26d16
-- title:
--   Geometric Action Covering Group Of Core Equivariance
-- statement:
--   Definitions and structural lemmas for Geometric Action Covering Group Of Core Equivariance, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeometricActionCoveringGroupOfCoreEquivariance.lean

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_d3.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelActionCuspFormRepresentationStatement
import Definitions.hex_ae.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelActionPreservesIntegralCuspFormsStatement
import Definitions.hex_2f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormReadingEquivariantGoodEmbeddingStatement
import Definitions.hex_12.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormReadingEquivariantNotGoodEmbeddingStatement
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


