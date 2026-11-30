-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.mem_span_iInter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:09:46.335447+00:00
-- url     : https://prove2.me/submissions/5e1f0899-2977-4c49-b59d-3c288959d0c5

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {b : ι → V} (hli : LinearIndependent R b) {q : ℕ} (s : Fin q → Set ι) {G : V}
    (hG : G ∈ Submodule.span R (Set.range b)) (h : ∀ k, G ∈ Submodule.span R (b '' s k)) :
    G ∈ Submodule.span R (b '' {x | ∀ k, x ∈ s k}) := by
  rw [← Set.image_univ, Finsupp.mem_span_image_iff_linearCombination] at hG
  obtain ⟨l, -, hl⟩ := hG
  rw [Finsupp.mem_span_image_iff_linearCombination]
  refine ⟨l, ?_, hl⟩
  rw [Finsupp.mem_supported]
  intro x hx k
  obtain ⟨lk, hlk, hk⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 (h k)
  have : lk = l := hli (hk.trans hl.symm)
  subst this
  exact (Finsupp.mem_supported R _).1 hlk hx
end Formalism.MainNotions.ColumnSystems.Pf
