-- Prove2me | solution 1 for GlobalTheory.SuperconnSmooth.contDiffOn_hor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:15:53.109454+00:00
-- url     : https://prove2.me/submissions/ebb44ba0-cb61-419c-ad0f-08c5f43b78d9

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconn
import Theorems.hex_93.hex_11.Thm_GlobalTheory_SuperconnSmooth_contDiffOn_ofReal
import Theorems.hex_59.hex_89.Thm_GlobalTheory_SuperconnSmooth_contDiffOn_tauC
import Theorems.hex_05.hex_f8.Thm_GlobalTheory_SuperconnSmooth_fderiv_per
import Theorems.hex_21.hex_1a.Thm_GlobalTheory_FlatSmooth_contDiffOn_flat
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SuperconnSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} [FiniteDimensional ℂ E]
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.SuperconnSmooth
theorem _root_.solution (hτ : IsPeriodMap B τ) (v : E) :
    ContDiffOn ℝ ∞ (fun P : Pt E g => hor τ P v) (cov B g) := by
  refine contDiffOn_const.prodMk (contDiffOn_pi.2 fun k => ?_)
  have h1 : ∀ i, ContDiffOn ℝ ∞ (fun P : Pt E g => fderiv ℂ (fun b => τ b i k) P.1 v) (cov B g) := by
    intro i
    have h0 : ContDiffOn ℂ ∞ (fun b => fderiv ℂ (fun b => τ b i k) b v) B :=
      ((contDiffOn_tauC hτ i k).fderiv_of_isOpen hτ.1 (by simp)).clm_apply contDiffOn_const
    exact (h0.restrict_scalars ℝ).comp contDiff_fst.contDiffOn fun P (hP : P ∈ cov B g) => hP.1
  have h2 : ContDiffOn ℝ ∞ (fun P : Pt E g => ∑ i, (flat τ P (Sum.inl i) : ℂ) *
      fderiv ℂ (fun b => τ b i k) P.1 v) (cov B g) :=
    ContDiffOn.sum fun i _ => (contDiffOn_ofReal
      (contDiffOn_pi.1 (GlobalTheory.FlatSmooth.contDiffOn_flat hτ) (Sum.inl i))).mul (h1 i)
  exact h2.congr fun P hP => fderiv_per hτ hP.1 _ v k
end GlobalTheory.SuperconnSmooth
