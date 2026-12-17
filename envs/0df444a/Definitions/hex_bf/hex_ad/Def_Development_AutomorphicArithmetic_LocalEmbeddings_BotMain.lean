-- Prove2me | Definitions.hex_bf.hex_ad.Def_Development_AutomorphicArithmetic_LocalEmbeddings_BotMain
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_BotMain
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:32:13.205256+00:00
-- url     : https://prove2.me/theorems/bfad3055-12d4-502a-9a92-8e246379a6be
-- title:
--   Bot Main
-- statement:
--   Definitions and structural lemmas for Bot Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/BotMain.lean

import Mathlib
import Definitions.hex_0c.hex_1e.Def_Development_AutomorphicArithmetic_LocalEmbeddings_BotReading
import Definitions.hex_a6.hex_10.Def_Development_AutomorphicArithmetic_LocalEmbeddings_BotPair
import Definitions.hex_69.hex_7b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_BotLocal
import Definitions.hex_bc.hex_6d.Def_Development_AutomorphicArithmetic_DivisorFrames_ThetaTransformFockModelEqOfStandardChar
import Definitions.hex_74.hex_bd.Def_Development_AutomorphicArithmetic_DivisorFrames_StdSectionFirstEqProdLocal
import Definitions.hex_0e.hex_2c.Def_Development_AutomorphicArithmetic_DivisorFrames_StdSectionSecondEqProdLocal
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TripleFrameCompatibility
import Definitions.hex_bc.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilZetaFactorStatement
import Definitions.hex_cb.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilZetaArchimedeanStatement
import Definitions.hex_4f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BottomExistsIntegrable
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels ComplexConjugate
open GlobalTheory.FunObj GlobalTheory.StdFrames GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.SplitTie
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW chrW)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.BotMatch
variable {D : D7}
end GlobalTheory.BotMatch
end


