-- Prove2me | solution 1 for UpperTheory.Esk.HeightsOnQuotientLemmas.ht_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:38:08.834126+00:00
-- url     : https://prove2.me/submissions/dde228c6-f7c6-45d6-bd52-1a4f9a4c4ba9

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof
import Theorems.hex_50.hex_96.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_fac
import Theorems.hex_58.hex_15.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_r_apply
import Theorems.hex_fa.hex_b0.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_r_det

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
theorem _root_.solution (hA : D.Ax) (s : Fin 2 → F) (hs : s ≠ 0) (γ : GL (Fin 2) F) (z : X I) (x : Gf) :
    D.Ht s (D.act γ z) (D.j γ * x) = D.Ht (s ᵥ* γ.val) z x := by
  have hr := hA.rat s hs γ x
  simp only [Dat.Ht, Dat.act]
  rw [← hr]
  have key : ∀ v, |((D.r v γ • z v : P)).1.im| / ‖(D.σ v (s 0) : ℂ) * (D.r v γ • z v).1 + (D.σ v (s 1) : ℂ)‖ ^ 2 =
      |D.σ v γ.val.det| * (|(z v).1.im| /
        ‖(D.σ v ((s ᵥ* γ.val) 0) : ℂ) * (z v).1 + (D.σ v ((s ᵥ* γ.val) 1) : ℂ)‖ ^ 2) := by
    intro v
    have e0 : D.σ v (s 0) * (D.r v γ) 0 0 + D.σ v (s 1) * (D.r v γ) 1 0 = D.σ v ((s ᵥ* γ.val) 0) := by
      simp [r_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have e1 : D.σ v (s 0) * (D.r v γ) 0 1 + D.σ v (s 1) * (D.r v γ) 1 1 = D.σ v ((s ᵥ* γ.val) 1) := by
      simp [r_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    rw [fac, e0, e1, r_det]
  rw [Finset.prod_congr rfl (fun v _ => key v), Finset.prod_mul_distrib]
  ring
end UpperTheory.Esk.HeightsOnQuotientLemmas
