-- Prove2me | solution 1 for GlobalTheory.RealPeriodCocycle.exists_solution_direction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:15:55.745189+00:00
-- url     : https://prove2.me/submissions/b7839925-5bd0-4274-9040-573240852300

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocal
import Theorems.hex_da.hex_a1.Thm_GlobalTheory_RealPeriodCocycle_guichard_add_one
import Theorems.hex_83.hex_b4.Thm_GlobalTheory_RealPeriodCocycle_differentiableOn_guichard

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
open GlobalTheory GlobalTheory.RealPeriodCocycle
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ}
  {U : Set E}
namespace GlobalTheory.RealPeriodCocycle
theorem _root_.solution (hU : IsOpen U) (m : Fin g) {b : Pt E g → ℂ}
    (hb : DifferentiableOn ℂ b (cov U g)) :
    ∃ φ : Pt E g → ℂ, DifferentiableOn ℂ φ (cov U g) ∧
      (∀ P ∈ cov U g, φ (P.1, P.2 + Pi.single m 1) = φ P + b P) ∧
      ∀ k, k ≠ m → (∀ P ∈ cov U g, b (P.1, P.2 + Pi.single k 1) = b P) →
        ∀ P ∈ cov U g, φ (P.1, P.2 + Pi.single k 1) = φ P := by
  have hO : IsOpen (cov U g) := hU.prod isOpen_univ
  have hG : Differentiable ℂ fun Q : Pt E g × ℂ =>
      ((Q.1.1, Function.update Q.1.2 m Q.2) : Pt E g) := by
    refine Differentiable.prodMk (by fun_prop) (differentiable_pi.2 fun j => ?_)
    by_cases h : j = m
    · subst h; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne h]; fun_prop
  have hF : DifferentiableOn ℂ (fun Q : Pt E g × ℂ => b (Q.1.1, Function.update Q.1.2 m Q.2))
      (cov U g ×ˢ Set.univ) :=
    hb.comp hG.differentiableOn fun Q hQ => ⟨hQ.1.1, trivial⟩
  refine ⟨fun P => guichard (fun ζ => b (P.1, Function.update P.2 m ζ)) (P.2 m),
    differentiableOn_guichard hO hF (l := fun P => P.2 m) (by fun_prop), ?_, ?_⟩
  · intro P hP
    have hent : Differentiable ℂ fun ζ => b (P.1, Function.update P.2 m ζ) := fun ζ =>
      (hF.differentiableAt ((hO.prod isOpen_univ).mem_nhds (x := (P, ζ)) ⟨hP, trivial⟩)).comp ζ
        (f := fun ζ : ℂ => (P, ζ)) (by fun_prop)
    have e : ∀ ζ, Function.update (P.2 + Pi.single m 1) m ζ = Function.update P.2 m ζ := by
      intro ζ; funext j
      by_cases h : j = m
      · subst h; simp
      · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
    simp only [e, Pi.add_apply, Pi.single_eq_same]
    rw [guichard_add_one hent, Function.update_eq_self]
  · intro k hk hper P hP
    have e : ∀ ζ, b (P.1, Function.update (P.2 + Pi.single k 1) m ζ) =
        b (P.1, Function.update P.2 m ζ) := by
      intro ζ
      rw [← hper (P.1, Function.update P.2 m ζ) ⟨hP.1, trivial⟩]
      congr 2
      funext j
      by_cases h : j = m
      · subst h; simp [Pi.single_eq_of_ne hk.symm]
      · simp [Function.update_of_ne h]
    simp only [e, Pi.add_apply, Pi.single_eq_of_ne hk.symm, add_zero]
end GlobalTheory.RealPeriodCocycle
