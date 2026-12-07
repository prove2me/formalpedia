-- Prove2me | Definitions.hex_50.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointEqUnipotentFrameChangeCosetRepStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointEqUnipotentFrameChangeCosetRepStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:33:14.401487+00:00
-- url     : https://prove2.me/theorems/50e1e50e-04c3-5593-bbae-9c2c3b5c310a
-- title:
--   Hecke Point Eq Unipotent Frame Change Coset Rep Statement
-- statement:
--   Definitions and structural lemmas for Hecke Point Eq Unipotent Frame Change Coset Rep Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckePointEqUnipotentFrameChangeCosetRepStatement.lean

import Mathlib
import Definitions.hex_c3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointEqUnipotentFrameChangeCosetRep
import Mathlib
import Definitions.hex_72.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyTransferEquiv
import Definitions.hex_66.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfDepthValuations
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnramifiedCharacter
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckePrimeDetection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open NumberField


