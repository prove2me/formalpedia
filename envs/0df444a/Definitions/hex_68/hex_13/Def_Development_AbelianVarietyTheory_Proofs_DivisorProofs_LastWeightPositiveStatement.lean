-- Prove2me | Definitions.hex_68.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastWeightPositiveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastWeightPositiveStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:07:32.757543+00:00
-- url     : https://prove2.me/theorems/68137ffa-84fd-5af8-a730-9c66d4996113
-- title:
--   Last Weight Positive Statement
-- statement:
--   Definitions and structural lemmas for Last Weight Positive Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LastWeightPositiveStatement.lean

import Mathlib
import Definitions.hex_39.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastWeightPositive
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar


