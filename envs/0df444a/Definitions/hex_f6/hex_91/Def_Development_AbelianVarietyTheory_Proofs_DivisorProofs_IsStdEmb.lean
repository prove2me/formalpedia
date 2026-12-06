-- Prove2me | Definitions.hex_f6.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdEmb
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdEmb
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T23:02:28.765597+00:00
-- url     : https://prove2.me/theorems/f6913c5a-16c7-5dbe-8582-fd4f2ea8bbbf
-- title:
--   Is Std Emb
-- statement:
--   Definitions and structural lemmas for Is Std Emb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsStdEmb.lean

import Mathlib
import Definitions.hex_55.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacTheta
import Definitions.hex_a9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicPointUnitaryGroupGramOne
import Theorems.hex_59.hex_f4.Thm_GlobalTheory_BotFormula_IsFinPt_cast
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
namespace GlobalTheory.NormDictEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def IsStdEmb {D : D7} (V : HSp D) {n : ℕ} (hn : V.rank = n) (ι : Formalism.MainNotions.StandardLatticesGL3.GA D n →* GA D V) : Prop :=
  ∀ x, ι x ∈ GfC V ∧ ∀ i j, (finHom V (ι x)).1 i j = GlobalTheory.BotFormula.toAfE D (x.1.1 (Fin.cast hn i) (Fin.cast hn j))
end GlobalTheory.NormDictEx


