-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PathCoef.left_path
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:17:42.93403+00:00
-- url     : https://prove2.me/submissions/d812a60c-12ef-4984-9fd6-c3837be639ff

import Mathlib
import Definitions.hex_0f.hex_bf.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_RightRule
import Definitions.hex_b9.hex_8d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_InvMulSelfOfMemIndefiniteUnitary
import Definitions.hex_41.hex_5b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentLeftRule
import Theorems.hex_06.hex_2a.Thm_GlobalTheory_CompanionTheory_PathCoef_LeftAt_reindex
import Theorems.hex_37.hex_c5.Thm_GlobalTheory_CompanionTheory_PathCoef_left_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PathCoef
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.PathCoef
theorem _root_.solution {ε : Fin n → Bool} (ss : List (Fin n)) : ∀ (X : GMod n) (χ : Fin n → ℂ) {ι : Type}
    (c : ι → X.V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ)), (∀ i, LeftAt ε X c i) →
    ∀ i : ι × List (Fin n), LeftAt ε (path X χ ss) (fun p : ι × List (Fin n) => pathCoef X (c p.1) χ ss p.2) i := by
  induction ss with
  | nil =>
    intro X χ ι c hc i
    exact LeftAt.reindex (X := X) (c := fun p : ι × List (Fin n) => c p.1) (c' := c)
      (fun k => (k, [])) (fun _ => rfl) (k := i.1) rfl (hc i.1)
  | cons s ss ih =>
    intro X χ ι c hc i
    have h2 := ih (step X (χ s)) (χ + Pi.single s 1) (fun q : ι × Fin n => stepCoef X (χ s) (c q.1) q.2)
      (left_step X (χ s) c hc) ((i.1, i.2.headD s), i.2.tail)
    show LeftAt ε (path (step X (χ s)) (χ + Pi.single s 1) ss) (fun p : ι × List (Fin n) =>
      pathCoef (step X (χ s)) (stepCoef X (χ s) (c p.1) (p.2.headD s)) (χ + Pi.single s 1) ss p.2.tail) i
    exact LeftAt.reindex (fun q : (ι × Fin n) × List (Fin n) => (q.1.1, q.1.2 :: q.2)) (fun _ => rfl) rfl h2
end GlobalTheory.CompanionTheory.PathCoef
