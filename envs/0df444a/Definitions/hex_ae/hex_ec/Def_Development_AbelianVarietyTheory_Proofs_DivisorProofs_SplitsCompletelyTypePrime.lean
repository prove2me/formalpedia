-- Prove2me | Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitsCompletelyTypePrime
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitsCompletelyTypePrime
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T21:55:59.911436+00:00
-- url     : https://prove2.me/theorems/aeec994b-bfcf-5f28-9262-ed7e091d21b7
-- title:
--   Splits Completely Type Prime
-- statement:
--   Definitions and structural lemmas for Splits Completely Type Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitsCompletelyTypePrime.lean

import Mathlib
import Definitions.hex_a1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunModel
import Definitions.hex_3a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryUnipotentModIdealModConjIdealStatement
import Definitions.hex_03.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentModIdealOfTrivialModHalfStatement
import Definitions.hex_2d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelChangeUnitriangularUnipotentModPlaceStatement
import Definitions.hex_7e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeOverTypePrimeFixedPlaceOrConjStatement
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
namespace GlobalTheory.ShareOn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ}
end GlobalTheory.ShareOn
end


