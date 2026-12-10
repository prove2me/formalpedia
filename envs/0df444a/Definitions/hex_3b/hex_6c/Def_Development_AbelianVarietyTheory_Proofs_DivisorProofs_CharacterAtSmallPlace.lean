-- Prove2me | Definitions.hex_3b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtSmallPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtSmallPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T09:59:28.77823+00:00
-- url     : https://prove2.me/theorems/3b6c6f5b-28b4-53e7-86e4-415d2bd52fbb
-- title:
--   Character At Small Place
-- statement:
--   Definitions and structural lemmas for Character At Small Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterAtSmallPlace.lean

import Definitions.hex_d5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassesAt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LevelCharExp
open Formalism.BasicNotions.TH Formalism.IndefR.Lev
open Classical in

def expOf {D : D7} {n : ℕ} (L : Formalism.L2.DIV.LevDat D.host.E ℂ n) : ℕ :=
  ∏ PP ∈ L.Pg ∪ L.Q, Nat.card (Formalism.L2.DIV.kP PP)ˣ
end GlobalTheory.LevelCharExp
end
namespace GlobalTheory.LevelCharExp
end GlobalTheory.LevelCharExp


