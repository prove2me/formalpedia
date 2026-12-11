-- Prove2me | Definitions.hex_cc.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TransportedLatticeOfLinearAutImageEqMatrixImageStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_TransportedLatticeOfLinearAutImageEqMatrixImageStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T06:30:26.366048+00:00
-- url     : https://prove2.me/theorems/ccf7910f-1127-5e56-bd05-a127a090dd93
-- title:
--   Transported Lattice Of Linear Aut Image Eq Matrix Image Statement
-- statement:
--   Definitions and structural lemmas for Transported Lattice Of Linear Aut Image Eq Matrix Image Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TransportedLatticeOfLinearAutImageEqMatrixImageStatement.lean

import Mathlib
import Definitions.hex_6f.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TransportedLatticeOfLinearAutImageEqMatrixImage
import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.UG Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct


