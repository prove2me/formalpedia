-- Prove2me | Definitions.hex_cd.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelCoefficientFieldLeCoefficientFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelCoefficientFieldLeCoefficientFieldStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T22:06:57.097782+00:00
-- url     : https://prove2.me/theorems/cd1bd8b7-9fa1-582c-acec-0c61b6c70916
-- title:
--   Kernel Coefficient Field Le Coefficient Field Statement
-- statement:
--   Definitions and structural lemmas for Kernel Coefficient Field Le Coefficient Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelCoefficientFieldLeCoefficientFieldStatement.lean

import Mathlib
import Definitions.hex_4c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelCoefficientFieldLeCoefficientField
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix GlobalTheory.TwU GlobalTheory.TwU.AtTrue
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar


