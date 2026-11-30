-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.wCyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:29:47.18488+00:00
-- url     : https://prove2.me/submissions/8dbda6e0-bef6-4c61-98f0-6e3904ff980a

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Kronecker
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open AlternatingWeights
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution : WCyc := by
  intro q σ hq
  constructor
  · have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid σ)) := ⟨Quotient.mk _ ⟨0, hq⟩⟩
    exact Nat.card_pos
  · have := Nat.card_le_card_of_surjective (Quotient.mk (Equiv.Perm.SameCycle.setoid σ))
      Quotient.mk_surjective
    simpa [ncyc] using this
end PositivityTheory.KB.BlockInvariants
