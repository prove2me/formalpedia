-- Prove2me | Definitions.hex_14.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricActionCoveringGroupOfCoreEquivarianceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricActionCoveringGroupOfCoreEquivarianceStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T20:05:12.524012+00:00
-- url     : https://prove2.me/theorems/14900f1e-4ca6-55c9-b1a3-2349319b8523
-- title:
--   Geometric Action Covering Group Of Core Equivariance Statement
-- statement:
--   Definitions and structural lemmas for Geometric Action Covering Group Of Core Equivariance Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeometricActionCoveringGroupOfCoreEquivarianceStatement.lean

import Mathlib
import Definitions.hex_84.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricActionCoveringGroupOfCoreEquivariance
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


