-- Prove2me | solution 1 for GlobalTheory.PlaneLeftInv.exists_leftInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:10:02.12525+00:00
-- url     : https://prove2.me/submissions/7c71f50c-8197-48fd-880f-d89517e9e6a9

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_73.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneLeftInverse
import Theorems.hex_32.hex_16.Thm_GlobalTheory_PlaneLeftInv_exists_leftInv_of_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.PlaneLeftInv
namespace GlobalTheory.PlaneLeftInv
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E)
    (d d₁ r' s' i₀ i₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁), W.IsSkew σ B r' s' →
    H'.IsAdapted σ B W W₁ i₀ i₁ → ∃ L : Matrix (Fin d₁) (Fin d) E, L * H'.ι = 1 := by
  intro F E _ _ _ _ _ σ B d d₁ r' s' i₀ i₁ W W₁ H' hW hH
  refine exists_leftInv_of_span hH.rank H'.ι H'.x H'.y (W.L : Set (Fin d → E)) hW.lat.span_eq_top ?_
  intro z hz
  obtain ⟨s, t, u, -, -, -, hz'⟩ := hH.split z hz
  exact ⟨s, t, u, hz'⟩
end GlobalTheory.PlaneLeftInv
