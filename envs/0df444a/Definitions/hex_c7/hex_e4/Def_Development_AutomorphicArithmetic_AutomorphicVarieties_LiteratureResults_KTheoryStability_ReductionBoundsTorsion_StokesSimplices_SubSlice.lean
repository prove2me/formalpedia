-- Prove2me | Definitions.hex_c7.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SubSlice
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SubSlice
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:33:28.90345+00:00
-- url     : https://prove2.me/theorems/c7e4695e-eba9-582b-a4e2-b73b707e9b9c
-- title:
--   Sub Slice
-- statement:
--   Definitions and structural lemmas for Sub Slice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/StokesSimplices/SubSlice.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace PositivityTheory.KB.StokesSlices
def Δ (m : ℕ) : Set (Fin m → ℝ) := {t | (∀ j, 0 ≤ t j) ∧ ∑ j, t j ≤ 1}
def StokesSimplexSubdivision : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (q : ℕ) (f : V [⋀^Fin q]→L[ℝ] ℝ)
    (v : Fin (q + 1) → V),
    f (fun j => v j.succ - v 0) = ∑ i : Fin (q + 1), (-1 : ℝ) ^ (i : ℕ) * f (i.removeNth v)
def SubHyp : Prop :=
  ∀ (m : ℕ) (G : (Fin (m + 1) → ℝ) → ℝ) (i : Fin (m + 1)),
    ∫ s in Δ m, G (i.insertNth (1 - ∑ j, s j) s) = ∫ s in Δ m, G (Fin.cons (1 - ∑ j, s j) s)
def SubSlice : Prop :=
  ∀ (m : ℕ) (i : Fin (m + 1)) (G D : (Fin (m + 1) → ℝ) → ℝ) (W : Set (Fin (m + 1) → ℝ)),
    IsOpen W → Δ (m + 1) ⊆ W → ContinuousOn G W → ContinuousOn D W →
    (∀ t ∈ W, HasDerivAt (fun x => G (Function.update t i x)) (D t) (t i)) →
    ∫ t in Δ (m + 1), D t =
      (∫ s in Δ m, G (i.insertNth (1 - ∑ j, s j) s)) - ∫ s in Δ m, G (i.insertNth 0 s)
end PositivityTheory.KB.StokesSlices


