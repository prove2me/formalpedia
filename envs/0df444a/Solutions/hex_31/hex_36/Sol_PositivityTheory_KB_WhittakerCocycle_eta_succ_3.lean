-- Prove2me | solution 3 for PositivityTheory.KB.WhittakerCocycle.eta_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:14:54.110035+00:00
-- url     : https://prove2.me/submissions/687576a6-ccfc-48a4-abad-16edf66ed1ee

import Definitions.hex_5e.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_SkipSuccAbove
import Definitions.hex_bb.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_Smooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.WhittakerCocycle
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Γ : Type} [Group Γ]
variable (U : Set V) (A : Γ →* (V →L[ℝ] V)) (φ : V → ℝ)
theorem solution {k : ℕ} (c : (Fin (k + 2) → Γ) → ℝ) (j : ℕ) (σ : ℕ → Γ) :
    eta A φ c (j + 1) σ = extDeriv (Kf A φ (eta A φ c j) σ) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold eta; try unfold extDeriv; first | rfl | omega | ring | norm_num | simp_all | grind)
