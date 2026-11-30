-- Prove2me | solution 1 for UpperTheory.Esk.HeightsOnQuotientLemmas.htY_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:29:57.688078+00:00
-- url     : https://prove2.me/submissions/b1299481-44ec-40e6-aa0b-c1fb064851a7

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof
import Theorems.hex_42.hex_8e.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_lin_ne
import Theorems.hex_95.hex_ca.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_loc
import Theorems.hex_62.hex_42.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_ne_of_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.HeightsOnQuotientLemmas
theorem _root_.solution (hA : D.Ax) (s s' : Fin 2 → F) (hd : s 0 * s' 1 - s 1 * s' 0 ≠ 0) (y : D.Y) :
    D.HtY s y * D.HtY s' y ≤ 1 := by
  obtain ⟨hs, hs'⟩ := ne_of_det hd
  have hx := hA.prod s s' hd (D.rep y.1)
  simp only [Dat.HtY, Dat.Ht]
  have hl : ∀ v, |(y.2 v).1.im| / ‖(D.σ v (s 0) : ℂ) * (y.2 v).1 + (D.σ v (s 1) : ℂ)‖ ^ 2 *
      (|(y.2 v).1.im| / ‖(D.σ v (s' 0) : ℂ) * (y.2 v).1 + (D.σ v (s' 1) : ℂ)‖ ^ 2) *
      D.σ v (s 0 * s' 1 - s 1 * s' 0) ^ 2 ≤ 1 := by
    intro v
    rw [map_sub, map_mul, map_mul]
    exact loc _ _ _ _ _ (lin_ne D s hs v _) (lin_ne D s' hs' v _)
  calc (∏ v, |(y.2 v).1.im| / ‖(D.σ v (s 0) : ℂ) * (y.2 v).1 + (D.σ v (s 1) : ℂ)‖ ^ 2) * D.hf s (D.rep y.1) *
        ((∏ v, |(y.2 v).1.im| / ‖(D.σ v (s' 0) : ℂ) * (y.2 v).1 + (D.σ v (s' 1) : ℂ)‖ ^ 2) * D.hf s' (D.rep y.1))
      = ((∏ v, |(y.2 v).1.im| / ‖(D.σ v (s 0) : ℂ) * (y.2 v).1 + (D.σ v (s 1) : ℂ)‖ ^ 2) *
        (∏ v, |(y.2 v).1.im| / ‖(D.σ v (s' 0) : ℂ) * (y.2 v).1 + (D.σ v (s' 1) : ℂ)‖ ^ 2)) *
        (D.hf s (D.rep y.1) * D.hf s' (D.rep y.1)) := by ring
    _ ≤ ((∏ v, |(y.2 v).1.im| / ‖(D.σ v (s 0) : ℂ) * (y.2 v).1 + (D.σ v (s 1) : ℂ)‖ ^ 2) *
        (∏ v, |(y.2 v).1.im| / ‖(D.σ v (s' 0) : ℂ) * (y.2 v).1 + (D.σ v (s' 1) : ℂ)‖ ^ 2)) *
        ∏ v, D.σ v (s 0 * s' 1 - s 1 * s' 0) ^ 2 := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = ∏ v, (|(y.2 v).1.im| / ‖(D.σ v (s 0) : ℂ) * (y.2 v).1 + (D.σ v (s 1) : ℂ)‖ ^ 2 *
      (|(y.2 v).1.im| / ‖(D.σ v (s' 0) : ℂ) * (y.2 v).1 + (D.σ v (s' 1) : ℂ)‖ ^ 2) *
      D.σ v (s 0 * s' 1 - s 1 * s' 0) ^ 2) := by rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    _ ≤ 1 := Finset.prod_le_one (fun v _ => by positivity) (fun v _ => hl v)
end UpperTheory.Esk.HeightsOnQuotientLemmas
