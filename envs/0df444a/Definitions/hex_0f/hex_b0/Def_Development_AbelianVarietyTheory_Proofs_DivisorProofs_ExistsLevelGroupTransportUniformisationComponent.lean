-- Prove2me | Definitions.hex_0f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelGroupTransportUniformisationComponent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelGroupTransportUniformisationComponent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:57:17.82509+00:00
-- url     : https://prove2.me/theorems/0fb06829-e761-539f-b7dd-cf4436a23d7c
-- title:
--   Exists Level Group Transport Uniformisation Component
-- statement:
--   Definitions and structural lemmas for Exists Level Group Transport Uniformisation Component, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelGroupTransportUniformisationComponent.lean

import Mathlib
import Definitions.hex_97.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransp
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelChangeTransportersAllComponentsStatement
import Definitions.hex_21.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniqueUpToTargetGroupStatement
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdentityTransportsComponentToItselfStatement
import Definitions.hex_4e.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLevelComponentTransportCompStatement
import Definitions.hex_da.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportIdentityOfMemComponentGroupStatement
import Definitions.hex_59.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelActionMulAndFaithfulFiniteGroupStatement
import Definitions.hex_cb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelComponentTransportReadsCuspFormsConstMulStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.CovTop Formalism.L2.Pj GlobalTheory.FormTies GlobalTheory.Shares
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA GlobalTheory.ShareOn
namespace GlobalTheory.ShareOn
end GlobalTheory.ShareOn
end


