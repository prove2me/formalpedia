-- Prove2me | Definitions.hex_c5.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_GelfandEvenSmoothness_GelfEven
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_GelfandEvenSmoothness_GelfEven
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:53:42.424285+00:00
-- url     : https://prove2.me/theorems/c507c2e6-ce9f-5296-b48e-930896da5c81
-- title:
--   Gelf Even
-- statement:
--   Definitions and structural lemmas for Gelf Even, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/GelfandEvenSmoothness/GelfEven.lean

import Definitions.hex_c8.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_GelfandEvenSmoothness_IntSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace PositivityTheory.RgBcC.Mult
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def KerComp : Prop := Hyp → ∀ (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (E : KMod n) (w w' : List (Bool × ℕ)) (g g' : ℝ → ℝ) (T T' : ℝ)
  (k k' k'' : Mat n → (E.V →L[ℂ] E.V)), IsBump g T → IsBump g' T' → IsKer μ E w g k → IsKer μ E w' g' k' →
    IsKer μ E (w ++ w') (bconv g g') k'' → ∀ y ∈ GLs n, conv μ E k k' y = k'' y
def CoshReal : Prop := ∀ (g : ℝ → ℝ) (T : ℝ) (c : ℝ), IsBump g T → conj (coshT g c) = coshT g c
def GelfEven : Prop := ∀ (n : ℕ) (ψ : Fin n → ℂ), GlobalTheory.Dec.gelfVal (-ψ) 2 = GlobalTheory.Dec.gelfVal ψ 2
end PositivityTheory.RgBcC.Mult


