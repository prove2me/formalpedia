-- Prove2me | solution 1 for UpperTheory.Reformulated.B.QuotientBasisFiniteDimensional.qb_fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:34:59.337415+00:00
-- url     : https://prove2.me/submissions/d6ac6fd5-553a-4651-9788-cbf794da6cff

import Mathlib
import Definitions.hex_84.hex_bd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_QuotientBasisFiniteDimensional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.QuotientBasisFiniteDimensional
theorem _root_.solution :
    ∀ {l : ℕ} [inst : Fact (Nat.Prime l)] {ι : Type} [Finite ι]
    (f : ι → PadicAlgCl l),
    ∃ (K : IntermediateField ℚ_[l] (PadicAlgCl l)), FiniteDimensional ℚ_[l] ↥K ∧ ∀ (i : ι), f i ∈ K := by
  intro l _ ι _ f
  refine ⟨IntermediateField.adjoin ℚ_[l] (Set.range f), ?_, fun i =>
    IntermediateField.subset_adjoin ℚ_[l] (Set.range f) ⟨i, rfl⟩⟩
  haveI : Finite (Set.range f) := (Set.finite_range f).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ =>
    Algebra.IsIntegral.isIntegral x
end UpperTheory.Reformulated.B.QuotientBasisFiniteDimensional
