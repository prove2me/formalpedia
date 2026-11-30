-- Prove2me | solution 1 for GlobalTheory.Eis.Conv.cti_dg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:15:21.319001+00:00
-- url     : https://prove2.me/submissions/b5c0d0fd-d6d1-4813-aa64-3c0be1536bcd

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries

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
variable {E A : Type} [Field E] [CommRing A] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.Eis.Conv
theorem _root_.solution {σ : A →+* A} {s : Aˣ} (hs : σ s.1 = s.1) (l : n → ℤ) : cti σ (dg s l) = (dg s l)⁻¹ := by
  have h : Units.map σ.toMonoidHom s = s := Units.ext hs
  have h1 : ∀ i, σ (s ^ l i)⁻¹.1 = (s ^ l i)⁻¹.1 := fun i => by
    have := congrArg Units.val (map_inv (Units.map σ.toMonoidHom) (s ^ l i))
    rwa [map_zpow, h] at this
  refine Units.ext ?_
  change ((diagonal fun i => (s ^ l i)⁻¹.1).map σ)ᵀ = diagonal fun i => (s ^ l i)⁻¹.1
  rw [diagonal_map (map_zero σ), diagonal_transpose]
  exact congrArg diagonal (funext h1)
end GlobalTheory.Eis.Conv
