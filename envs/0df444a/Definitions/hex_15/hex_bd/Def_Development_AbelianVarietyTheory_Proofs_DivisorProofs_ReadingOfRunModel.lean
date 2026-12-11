-- Prove2me | Definitions.hex_15.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingOfRunModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingOfRunModel
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T22:08:15.817283+00:00
-- url     : https://prove2.me/theorems/15bdba61-d13d-5be2-97a9-06af10af5c99
-- title:
--   Reading Of Run Model
-- statement:
--   Definitions and structural lemmas for Reading Of Run Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReadingOfRunModel.lean

import Mathlib
import Definitions.hex_f9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtEmbedding
import Definitions.hex_43.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearExtensionOfFormWithTransportedReStatement
import Definitions.hex_04.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelFlagDomainTransporterMemDomainStatement
import Definitions.hex_cb.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UsedRunCuspFormReadingMemModelCuspFormsStatement
import Definitions.hex_17.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UsedRunCuspFormReadingLinearIndependentStatement
import Definitions.hex_75.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelCuspFormsSpanUsedRunReadingsStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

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
namespace GlobalTheory.ShareOn.Reading
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Main2
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ}
end Main2
end GlobalTheory.ShareOn.Reading


