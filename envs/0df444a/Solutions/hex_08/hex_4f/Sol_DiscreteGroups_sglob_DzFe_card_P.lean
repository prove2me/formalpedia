-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.card_P
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:48:13.420013+00:00
-- url     : https://prove2.me/submissions/653bef13-7cc6-4bf1-8270-95bacc294c4c

import Mathlib
import Definitions.hex_08.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_IsRowFixConj
import Definitions.hex_3d.hex_a6.Def_Development_DiscreteGroups_GlobalIrreducibility_RhoInvMulSelf
import Theorems.hex_5d.hex_d7.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
namespace DiscreteGroups.sglob.DzFe
theorem _root_.solution (j : ℕ) :
    Fintype.card ((SIdx m → ZMod g) × (ZMod g)ˣ × (WIdx m j → ZMod g)) =
      g ^ Fintype.card (SIdx m) * (g - 1) * g ^ Fintype.card (WIdx m j) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card_units]
  ring
end DiscreteGroups.sglob.DzFe
