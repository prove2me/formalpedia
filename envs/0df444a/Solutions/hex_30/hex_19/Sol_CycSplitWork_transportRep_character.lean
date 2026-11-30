-- Prove2me | solution 1 for CycSplitWork.transportRep_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:24:01.100607+00:00
-- url     : https://prove2.me/submissions/79531987-8053-48ca-93a0-b12fd7803943

import Mathlib
import Definitions.hex_70.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CyclicSplitting_IrrDecomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CycSplitWork
open scoped BigOperators
variable {G : Type} [Group G] [Fintype G] {L : Type} [Field L] [CharZero L]
namespace CycSplitWork
theorem _root_.solution {V : Type} [AddCommGroup V] [Module L V] [FiniteDimensional L V] {n : ℕ}
    (e : V ≃ₗ[L] (Fin n → L)) (σ : Representation L G V) (g : G) :
    (transportRep e σ).character g = σ.character g := by
  show LinearMap.trace L (Fin n → L) (e.conj (σ g)) = LinearMap.trace L V (σ g)
  exact LinearMap.trace_conj' (σ g) e
end CycSplitWork
