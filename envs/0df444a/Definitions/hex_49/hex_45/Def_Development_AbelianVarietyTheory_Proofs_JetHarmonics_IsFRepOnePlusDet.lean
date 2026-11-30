-- Prove2me | Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepOnePlusDet
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepOnePlusDet
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T03:41:25.855838+00:00
-- url     : https://prove2.me/theorems/4945d833-5a8f-58f1-a356-1aadfc903715
-- title:
--   Is FRep One Plus Det
-- statement:
--   Definitions and structural lemmas for Is FRep One Plus Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsFRepOnePlusDet.lean

import Mathlib
import Definitions.hex_b6.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPrAlt
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal ContDiff
noncomputable section
namespace BranchingSupport.TensInh
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
abbrev detRep (k r m : ℕ) : Rep k r where
  H := ℂ
  σ := fun g => (g.det ^ m) • ContinuousLinearMap.id ℂ ℂ
def rho2 (g : Mx k r) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, g.det]
def gam2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def dl (I c : Fin 2) : ℂ := if I = c then 1 else 0
end BranchingSupport.TensInh


