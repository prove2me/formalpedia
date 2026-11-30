-- Prove2me | solution 1 for GlobalTheory.AdaptedCover.exists_adaptedPolydisc_centred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:49:00.265984+00:00
-- url     : https://prove2.me/submissions/16c23c0c-0115-459c-a6c5-da95a6d00763

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_6b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPolydiscExistsAt
import Theorems.hex_fd.hex_d6.Thm_GlobalTheory_AdaptedCover_exists_adapted_of_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.AdaptedCover
noncomputable section
namespace GlobalTheory.AdaptedCover
theorem _root_.solution :
    ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {m : ℕ} (L : Fin m → LocPot X)
      (s : Fin m → X → X → ℂ) (D : Fin m → Set X), IsBoundary A L s D → ∀ x : X,
      ∃ (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (σ : Fin m → Option (Fin e)),
        IsAdaptedPolydisc A D ψ σ ∧ x ∈ ψ.source ∧ ψ x = 0 := by
  intro e X _ A m L s D hB x
  cases m with
  | zero =>
    obtain ⟨j, hj⟩ := A.cover x
    exact exists_adapted_of_chart A D (A.chart j) (fun k => ⟨A.holo k j, A.holo j k⟩) x hj
      (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)
  | succ n =>
    obtain ⟨-, -, hsnc, -⟩ := hB 0
    obtain ⟨ψ', hc, hx, -, σ', hσ', hD, -⟩ := hsnc x
    exact exists_adapted_of_chart A D ψ' hc x hx σ' hσ' hD
end GlobalTheory.AdaptedCover
