-- Prove2me | solution 2 for GlobalTheory.T.rational_heisenberg_center_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:01:47.922364+00:00
-- url     : https://prove2.me/submissions/40befe95-142e-43c8-acd8-0be8f4ead537

import Mathlib
import Definitions.hex_f1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHeisenbergCenterExists
import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_dd.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHeisenbergCenterExistsStatement
import Theorems.hex_b8.hex_15.Thm_GlobalTheory_LiftCentral_exists_rat_heis_center


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), (∀ e, σ (σ e) = e) → ∀ (B : Base F E) {m : ℕ} (W : Spc F E (m + 2)) (r s : ℕ), W.IsSkew σ B r s →
    ∀ (W₁ : Spc F E m) (H : Plane E (m + 2) m) (i₀ i₁ : ℕ), H.IsAdapted σ B W W₁ i₀ i₁ → ∀ f : E, σ f = f → ∃ γ ∈ ratU σ W.J, crd H γ = Heisenberg₂ 0 0 (inclR (F := F) (AF F) f) := by
  first | exact @GlobalTheory.LiftCentral.exists_rat_heis_center | exact GlobalTheory.LiftCentral.exists_rat_heis_center | (intros; apply GlobalTheory.LiftCentral.exists_rat_heis_center <;> assumption)
end _root_.GlobalTheory.T
