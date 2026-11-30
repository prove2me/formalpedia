-- Prove2me | solution 1 for GlobalTheory.RealTranslCob.exists_cob_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:47:29.85859+00:00
-- url     : https://prove2.me/submissions/b943971e-fb3a-48ef-b1d5-d22ecdca0e4c

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocal
import Definitions.hex_bf.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveCocycleLocalTrivial
import Theorems.hex_db.hex_53.Thm_GlobalTheory_RealTranslCob_per_single_inr
import Theorems.hex_80.hex_6f.Thm_GlobalTheory_RealTranslCob_single_inr_mem_stdLat
import Theorems.hex_98.hex_55.Thm_GlobalTheory_RealPeriodCocycle_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.RealTranslCob
namespace GlobalTheory.RealTranslCob
theorem _root_.solution {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMap U τ) (H : Fl g → Pt E g → ℂ)
    (hH : ∀ l ∈ stdLat g, DifferentiableOn ℂ (H l) (cov U g))
    (hc : ∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ P ∈ cov U g,
      H (l + l') P = H l (transl τ l' P) + H l' P) :
    ∀ b ∈ U, ∃ V : Set E, IsOpen V ∧ b ∈ V ∧ V ⊆ U ∧ ∃ K : Pt E g → ℂ,
      DifferentiableOn ℂ K (cov V g) ∧ ∀ i : Fin g, ∀ P ∈ cov V g,
        H (Pi.single (Sum.inr i) (1 : ℝ)) P =
          K (transl τ (Pi.single (Sum.inr i) (1 : ℝ)) P) - K P := by
  intro b hb
  have htr : ∀ (i : Fin g) (P : Pt E g),
      transl τ (Pi.single (Sum.inr i) (1 : ℝ)) P = (P.1, P.2 + Pi.single i 1) := by
    intro i P
    simp only [transl, per_single_inr]
  obtain ⟨r, hr, hball, ψ, hψ, hψeq⟩ := GlobalTheory.RealPeriodCocycle.main hτ.1
    (fun k => H (Pi.single (Sum.inr k) (1 : ℝ)))
    (fun k => hH _ (single_inr_mem_stdLat k))
    (by
      intro k j P hP
      have h1 := hc _ (single_inr_mem_stdLat k) _ (single_inr_mem_stdLat j) P hP
      have h2 := hc _ (single_inr_mem_stdLat j) _ (single_inr_mem_stdLat k) P hP
      rw [add_comm, h2, htr, htr] at h1
      simpa using h1.symm)
    b hb
  refine ⟨Metric.ball b r, Metric.isOpen_ball, Metric.mem_ball_self hr, hball, ψ, hψ, ?_⟩
  intro i P hP
  rw [htr, hψeq i P hP]
  ring
end GlobalTheory.RealTranslCob
