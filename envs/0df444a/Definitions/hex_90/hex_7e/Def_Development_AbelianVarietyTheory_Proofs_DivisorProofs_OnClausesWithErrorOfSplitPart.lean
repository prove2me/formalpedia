-- Prove2me | Definitions.hex_90.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnClausesWithErrorOfSplitPart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnClausesWithErrorOfSplitPart
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T05:01:00.648958+00:00
-- url     : https://prove2.me/theorems/907eea5a-f486-5fea-ac8d-5c7cbac98973
-- title:
--   On Clauses With Error Of Split Part
-- statement:
--   Definitions and structural lemmas for On Clauses With Error Of Split Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OnClausesWithErrorOfSplitPart.lean

import Mathlib
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_62.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CharacterUpdateOfWeakRealisation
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
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn
open GlobalTheory.CharRealise
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.BigOn
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ} (p : PtAt ex Csz)
end GlobalTheory.BigOn
end


