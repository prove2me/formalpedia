-- Prove2me | solution 2 for GlobalTheory.LocM.StepFrame.exists_choice
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T21:07:07.93071+00:00
-- url     : https://prove2.me/submissions/e68805ea-7298-4e94-85b3-90fa1507ef3c

import Mathlib
import Definitions.hex_15.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EpsZeroCompOfIsTanAtG
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCommonModOfIsDiag
import Definitions.hex_b0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFramesStatement
import Definitions.hex_48.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDROfAllStepsHold
import Theorems.hex_75.hex_66.Thm_GlobalTheory_SymLiftFrame_exists_choice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory.LocM.MapComp GlobalTheory.LieLocBasis GlobalTheory.ShFam.EigLoc
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.StepFrame
variable {k N : Type} [Field k] [AddCommGroup N] [Module k N]
theorem _root_.solution : ∀ (m : ℕ) (c : ∀ i : Fin m, Fin (i + 1) → N), (∀ i, LinearIndependent k (c i)) →
    ∃ s : ∀ i : Fin m, Fin (i + 1), LinearIndependent k fun i => c i (s i)
  := by
  intro m
  induction m with
  | zero => intro c _; exact ⟨fun i => i.elim0, linearIndependent_empty_type⟩
  | succ m ih =>
    intro c hc
    obtain ⟨s, hs⟩ := ih (fun i => c i.castSucc) (fun i => hc i.castSucc)
    have hex : ∃ j, c (Fin.last m) j ∉
        Submodule.span k (Set.range fun i : Fin m => c i.castSucc (s i)) := by
      by_contra hcon
      push_neg at hcon
      have h1 : Set.range (c (Fin.last m)) ⊆
          Submodule.span k (Set.range fun i : Fin m => c i.castSucc (s i)) := by
        rintro _ ⟨j, rfl⟩; exact hcon j
      have e1 : Module.finrank k (Submodule.span k (Set.range (c (Fin.last m)))) = m + 1 := by
        rw [finrank_span_eq_card (hc (Fin.last m))]; simp
      have e2 : Module.finrank k
          (Submodule.span k (Set.range fun i : Fin m => c i.castSucc (s i))) ≤ m := by
        have := finrank_range_le_card (R := k) (fun i : Fin m => c i.castSucc (s i))
        simpa [Set.finrank] using this
      haveI : FiniteDimensional k
          (Submodule.span k (Set.range fun i : Fin m => c i.castSucc (s i))) :=
        FiniteDimensional.span_of_finite k (Set.finite_range _)
      have e3 := Submodule.finrank_mono (Submodule.span_le.2 h1)
      omega
    obtain ⟨j, hj⟩ := hex
    refine ⟨Fin.snoc (α := fun i : Fin (m+1) => Fin ((i:ℕ)+1)) s j, ?_⟩
    have heq : (fun i : Fin (m+1) => c i (Fin.snoc (α := fun i : Fin (m+1) => Fin ((i:ℕ)+1)) s j i))
        = Fin.snoc (fun i : Fin m => c i.castSucc (s i)) (c (Fin.last m) j) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · first | simp only [Fin.snoc_last] | simp [Fin.snoc]
      · first | simp only [Fin.snoc_castSucc] | simp [Fin.snoc]
    rw [heq, linearIndependent_finSnoc]
    exact ⟨hs, hj⟩
