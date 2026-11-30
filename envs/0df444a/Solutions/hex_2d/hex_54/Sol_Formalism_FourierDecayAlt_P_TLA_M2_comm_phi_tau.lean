-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.comm_phi_tau
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:52:30.654442+00:00
-- url     : https://prove2.me/submissions/371f6080-c26a-4efc-9120-35281bcb2676

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ} {S : Type} [Fintype S]
  [DecidableEq S]
theorem _root_.solution (L : LevelData A r) :
    Commute (io (L.ζ * L.ζbi * L.GGi) : SlopeTestRemainingChoices S A) (io (L.TT • L.ζi))  := by
  have m : ∀ x ∈ ({L.ζ, L.ζbi, L.GGi, L.ζi} : Set A), x ∈ L.fns := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    unfold Formalism.FourierDecayAlt.R.LevelData.fns
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  have c : ∀ x ∈ ({L.ζ, L.ζbi, L.GGi, L.ζi} : Set A), Commute x L.ζi := fun x hx =>
    L.fns_comm x (m x hx) _ (m _ (by simp))
  have h : Commute (L.ζ * L.ζbi * L.GGi) (L.TT • L.ζi) :=
    (((c _ (by simp)).mul_left (c _ (by simp))).mul_left (c _ (by simp))).smul_right _
  exact h.map (Matrix.scalar _)

