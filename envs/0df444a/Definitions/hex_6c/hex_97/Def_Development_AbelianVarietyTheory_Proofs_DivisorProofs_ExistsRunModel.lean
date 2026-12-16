-- Prove2me | Definitions.hex_6c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRunModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRunModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:52:58.711393+00:00
-- url     : https://prove2.me/theorems/6c9772d0-6a6e-5e19-907f-fb6e4b2a98a6
-- title:
--   Exists Run Model
-- statement:
--   Definitions and structural lemmas for Exists Run Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRunModel.lean

import Mathlib
import Definitions.hex_a1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunModel
import Definitions.hex_5f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatPIffMulVec
import Definitions.hex_df.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UsedRunUniformisationComponentsShareCmDataStatement
import Definitions.hex_69.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UsedRunUniformisationCharacterTrivialArithmeticGStatement
import Definitions.hex_c2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePreservedByComponentStabilizerStatement
import Definitions.hex_ab.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelGroupTransportUniformisationComponentStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex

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
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
namespace GlobalTheory.ShareOn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Build
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ}
end Build
end GlobalTheory.ShareOn
end


