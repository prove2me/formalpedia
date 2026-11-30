-- Prove2me | solution 1 for GlobalTheory.Eis.Conv.Bdd.prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:15:01.177474+00:00
-- url     : https://prove2.me/submissions/a02e06dd-38ff-48b9-8846-effad03bb868

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {Q X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace GlobalTheory.Eis.Conv
namespace Bdd
theorem _root_.solution {f : Q → X} {g : Q → Y} (h : Bdd f) (h' : Bdd g) : Bdd fun q => (f q, g q) :=
  let ⟨K, hK, h⟩ := h; let ⟨L, hL, h'⟩ := h'; ⟨K ×ˢ L, hK.prod hL, fun q => ⟨h q, h' q⟩⟩
end Bdd
end GlobalTheory.Eis.Conv
