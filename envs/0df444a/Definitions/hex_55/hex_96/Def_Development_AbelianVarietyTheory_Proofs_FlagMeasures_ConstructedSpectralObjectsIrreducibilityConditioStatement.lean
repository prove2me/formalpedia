-- Prove2me | Definitions.hex_55.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConstructedSpectralObjectsIrreducibilityConditioStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConstructedSpectralObjectsIrreducibilityConditioStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T06:26:44.460555+00:00
-- url     : https://prove2.me/theorems/55967f19-51ff-5447-bf5f-ae5fd84e5fb5
-- title:
--   Constructed Spectral Objects Irreducibility Conditio Statement
-- statement:
--   Definitions and structural lemmas for Constructed Spectral Objects Irreducibility Conditio Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ConstructedSpectralObjectsIrreducibilityConditioStatement.lean

import Mathlib
import Definitions.hex_6d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConstructedSpectralObjectsIrreducibilityConditio
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_78.hex_00.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RelabelledWeight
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists Formalism.MainNotions Formalism.L2.Forms Formalism.L2.SG.PackageTie2 MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe GlobalTheory.Mem.Top.Bl Formalism.IndefR.principalLevelFrame
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LabPin.instCM


