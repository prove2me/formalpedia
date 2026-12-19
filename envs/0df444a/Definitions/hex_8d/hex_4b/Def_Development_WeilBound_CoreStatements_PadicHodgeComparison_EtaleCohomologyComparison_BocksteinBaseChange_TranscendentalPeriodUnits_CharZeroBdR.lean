-- Prove2me | Definitions.hex_8d.hex_4b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_CharZeroBdR
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_CharZeroBdR
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T00:19:15.716835+00:00
-- url     : https://prove2.me/theorems/8d4b1fca-f13d-5e35-bea4-8ed0ab1af77d
-- title:
--   Char Zero Bd R
-- statement:
--   Definitions and structural lemmas for Char Zero Bd R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TranscendentalPeriodUnits/CharZeroBdR.lean

import Mathlib
import Definitions.hex_c0.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_CrystallineSemistableComparison
import Definitions.hex_40.hex_29.Def_GroundTheory_PAdicHodge_WAFracB
import Theorems.hex_87.hex_9b.Thm_GroundTheory_PAdicHodge_untilt_frobeniusEquiv_symm_epsilon_ne_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
instance charZero_bdR : CharZero (BdR l) := ⟨fun a b h => by
  have : qQ l (a : ℚ_[l]) = qQ l (b : ℚ_[l]) := by rw [map_natCast, map_natCast]; exact h
  exact Nat.cast_injective ((qQ l).injective this)⟩
variable (l) in

abbrev Fr : Subfield (BdR l) :=
  ACris.fracBCris (untilt_epsilon (p := l)) untilt_frobeniusEquiv_symm_epsilon_ne_one
def cK (g : K.fixingSubgroup) : BdR l := qQ l (period_ring_base.κ g.1) * tQ l
end CrystallineSemistableComparison


