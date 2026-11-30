-- Prove2me | Definitions.hex_ae.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsHalfPtIff
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsHalfPtIff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T07:03:05.044659+00:00
-- url     : https://prove2.me/theorems/ae29e448-859d-41b3-a553-3f2e042ca78a
-- title:
--   Is Half Pt Iff
-- statement:
--   Definitions and structural lemmas for Is Half Pt Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsHalfPtIff.lean

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric NumberField
namespace GlobalTheory.Mem.Per
def posOr1 (x : ℝ) : ℝ := if 0 < x then x else 1
theorem posOr1_pos (x : ℝ) : 0 < posOr1 x := by
  unfold posOr1
  split_ifs with h
  · exact h
  · exact one_pos
def jLat (Λ : AddSubgroup ℂ) : ℂ := 1728 * g2 Λ ^ 3 / discr Λ
variable {R : Ranks} (H : Host R) {LL : Type} [Field LL] [NumberField LL]
def baseLat : AddSubgroup ℂ :=
  AddSubgroup.closure {w | ∃ c ∈ H.ccK, w = H.φ₀ (((c : H.K) : H.E))}
def IsConjLat (emb s : LL →+* ℂ) (Λ Λ' : AddSubgroup ℂ) : Prop :=
  discr Λ' = 1 ∧ ∃ a : LL, emb a = jLat Λ ∧ s a = jLat Λ'
def conjLat (emb s : LL →+* ℂ) : AddSubgroup ℂ := Classical.epsilon (IsConjLat emb s (baseLat H))
def ellLat (embE : H.E →+* LL) (g : R.GG) : Submodule (𝓞 LL) LL :=
  Submodule.span (𝓞 LL) {y | ∃ a ∈ (H.AA0 : Submodule (𝓞 H.E) H.E),
    ∃ b ∈ differentIdeal (𝓞 H.K) (𝓞 H.E), y = embE (H.sigmaOf g (a * (b : H.E)))}
def IsGen (embE : H.E →+* LL) (g : R.GG) (x : LL) : Prop :=
  Submodule.span (𝓞 LL) {x} = ellLat H embE g
def gen (embE : H.E →+* LL) (g : R.GG) : LL := Classical.epsilon (IsGen H embE g)
def FieldOK (emb : LL →+* ℂ) (embE : H.E →+* LL) : Prop :=
  (∃ a : LL, emb a = jLat (baseLat H)) ∧ ∀ g, ∃ x, IsGen H embE g x
def IsHalfPt (d : ℕ) (Λ : AddSubgroup ℂ) (t : ℂ) : Prop :=
  2 * t ∈ Λ ∧ ((1 + Complex.I * (Real.sqrt d : ℂ)) / 2) * t ∉ Λ ∧ ((1 - Complex.I * (Real.sqrt d : ℂ)) / 2) * t ∉ Λ
def omAt (emb s : LL →+* ℂ) (x : LL) : ℝ := area (conjLat H emb s) / (Real.pi * ‖s x‖ ^ 2)
def thAt (emb s : LL →+* ℂ) : ℝ :=
  Real.sqrt (StandardLatticesGL3.nrm1Sq (conjLat H emb s)
    (GL3Theta.th0 (conjLat H emb s) (Classical.epsilon (IsHalfPt H.d (conjLat H emb s)))))
def trueGx (emb : LL →+* ℂ) (embE : H.E →+* LL) {I : Type} (e : I ≃ R.Psi) : GlobalExtra LL I where
  Om τ s := posOr1 (omAt H emb s (gen H embE (e τ).1))
  Om_pos _ _ := posOr1_pos _
  thOne s := posOr1 (thAt H emb s)
  thOne_pos _ := posOr1_pos _
def dlogK : ℝ :=
  haveI : Fact H.d.Prime := ⟨H.hyp.2.1⟩
  haveI : NeZero H.d := ⟨H.hyp.2.1.ne_zero⟩
  (deriv (DirichletCharacter.LFunction ((quadraticChar (ZMod H.d)).ringHomComp (Int.castRingHom ℂ))) 1 /
    DirichletCharacter.LFunction ((quadraticChar (ZMod H.d)).ringHomComp (Int.castRingHom ℂ)) 1).re
end GlobalTheory.Mem.Per


