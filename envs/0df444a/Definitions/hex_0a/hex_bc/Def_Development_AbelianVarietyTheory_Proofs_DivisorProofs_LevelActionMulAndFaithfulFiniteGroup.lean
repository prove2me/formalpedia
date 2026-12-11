-- Prove2me | Definitions.hex_0a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelActionMulAndFaithfulFiniteGroup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelActionMulAndFaithfulFiniteGroup
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-11T05:41:07.565885+00:00
-- url     : https://prove2.me/theorems/0abc7e7f-eb2a-5516-8e14-c30455589fbb
-- title:
--   Level Action Mul And Faithful Finite Group
-- statement:
--   Definitions and structural lemmas for Level Action Mul And Faithful Finite Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelActionMulAndFaithfulFiniteGroup.lean

import Mathlib
import Definitions.hex_97.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransp
import Definitions.hex_5d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemOfFrame
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_29.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormNonvanishing
import Definitions.hex_62.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruenceOnSelfDualLatticeOfDatumImageStatement
import Definitions.hex_dd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruenceOnSelfDualLatticeCompletionStatement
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
open NumberField IsDedekindDomain Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.CovTop Formalism.L2.Pj GlobalTheory.FormTies GlobalTheory.Shares
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA GlobalTheory.ShareOn
set_option autoImplicit false
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions.TH Formalism.L2.Theta
open scoped Matrix TensorProduct Pointwise
namespace GlobalTheory.LevelFaithful
end GlobalTheory.LevelFaithful
namespace GlobalTheory.LevelFaithful
variable {D : D7}
end GlobalTheory.LevelFaithful


