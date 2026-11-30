-- Prove2me | solution 1 for GlobalTheory.T.boundary_norm_zero_iff_open_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:21:03.879985+00:00
-- url     : https://prove2.me/submissions/03e2e64a-8192-42eb-bea7-7f74d3d66e73

import Mathlib
import Definitions.hex_a7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryNormZeroIffOpenCompl
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_0f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryNormZeroIffOpenComplStatement
import Theorems.hex_52.hex_29.Thm_GlobalTheory_Proof_boundary_norm_zero_iff_open_compl_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X), IsBoundary A L s D → (∀ i y, normSec (L i) (s i) y = 0 ↔ y ∈ D i) ∧ IsOpen (⋃ i, D i)ᶜ := by
  first | exact @GlobalTheory.Proof.boundary_norm_zero_iff_open_compl.main | exact GlobalTheory.Proof.boundary_norm_zero_iff_open_compl.main | (intros; apply GlobalTheory.Proof.boundary_norm_zero_iff_open_compl.main <;> assumption)
end _root_.GlobalTheory.T
