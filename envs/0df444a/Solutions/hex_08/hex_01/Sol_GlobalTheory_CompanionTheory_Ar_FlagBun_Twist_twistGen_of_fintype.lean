-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.twistGen_of_fintype
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:03:14.068509+00:00
-- url     : https://prove2.me/submissions/75327aa2-68fa-4e15-b20d-daec1363bafa

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
variable {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
theorem _root_.solution {T : Type} [Fintype T] {L : Lat ξ E} {m : ℕ} (φ : T → Module.Dual Ω E)
    (h1 : ∀ t (p : Cpt ξ) c, InChart ξ x c p → ∀ e ∈ L p, φ t e / x c ^ m ∈ regAt ξ p)
    (h2 : ∀ (p : Cpt ξ) c, InChart ξ x c p → ∀ w : Module.Dual Ω E, (∀ e ∈ L p, w e ∈ regAt ξ p) →
      ∃ g : T → Ω, (∀ t, g t ∈ regAt ξ p) ∧ ∀ e ∈ L p, w e = ∑ t, g t * (φ t e / x c ^ m)) :
    ∃ (n : ℕ) (φ' : Fin n → Module.Dual Ω E), IsTwistGen ξ x L m φ' := by
  let f : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T, fun j => φ (f j), fun j p c hp e he => h1 _ p c hp e he, fun p c hp w hw => ?_⟩
  obtain ⟨g, hg, hs⟩ := h2 p c hp w hw
  refine ⟨fun j => g (f j), fun j => hg _, fun e he => ?_⟩
  rw [hs e he]
  exact (f.sum_comp fun t => g t * (φ t e / x c ^ m)).symm
end GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
