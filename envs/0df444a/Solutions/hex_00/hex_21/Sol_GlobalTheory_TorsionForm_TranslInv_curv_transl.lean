-- Prove2me | solution 1 for GlobalTheory.TorsionForm.TranslInv.curv_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:02:54.59161+00:00
-- url     : https://prove2.me/submissions/ae7ac926-bb74-4067-a20f-8f510b7e4be1

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_a8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnCompPeriodTranslationStatement
import Definitions.hex_8f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnSquarePeriodFunctionStatement
import Definitions.hex_11.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralAddRight
import Theorems.hex_de.hex_21.Thm_GlobalTheory_TorsionForm_TranslInv_contDiffOn_per
import Theorems.hex_f3.hex_57.Thm_GlobalTheory_T_superconn_comp_period_translation
import Theorems.hex_41.hex_d4.Thm_GlobalTheory_T_superconn_square_period_function
import Theorems.hex_ca.hex_d9.Thm_GlobalTheory_TorsionForm_superconn_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.TranslInv
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.TranslInv
theorem _root_.solution [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMap B τ) {h : Pt E g → ℝ} (hh : ContDiffOn ℝ ∞ h (cov B g))
    (hpos : ∀ P ∈ cov B g, 0 < h P) (β : Fin n → E) (u : ℝ) (x : Fl g) {b : E} (hb : b ∈ B)
    {f : (Fin g → ℂ) → Ext (n + n + g)} (hf : ContDiff ℝ ∞ f) (z : Fin g → ℂ) :
    curv τ (fun P => h (transl τ x P)) β b u (fun y => f (y + per (τ b) x)) z =
      curv τ h β b u f (z + per (τ b) x) := by
  have hmaps : MapsTo (transl τ x) (cov B g) (cov B g) := fun P hP => ⟨hP.1, trivial⟩
  have hc : ContDiffOn ℝ ∞ (fun b => per (τ b) x) B := contDiffOn_per hτ x
  have hT : ContDiffOn ℝ ∞ (transl τ x) (cov B g) :=
    contDiffOn_fst.prodMk (contDiffOn_snd.add (hc.comp contDiffOn_fst fun P hP => hP.1))
  have hh' : ContDiffOn ℝ ∞ (fun P => h (transl τ x P)) (cov B g) := hh.comp hT hmaps
  have hpos' : ∀ P ∈ cov B g, 0 < h (transl τ x P) := fun P hP => hpos _ (hmaps hP)
  have hE := GlobalTheory.T.superconn_square_period_function hτ hh' hpos' β u hc hb hf z
  unfold curv
  rw [← hE]
  have hopen : IsOpen (cov B g) := hτ.1.prod isOpen_univ
  have hmem : ((b, z) : Pt E g) ∈ cov B g := ⟨hb, trivial⟩
  have key : (superconn τ (fun P => h (transl τ x P)) β u fun P => f (P.2 + per (τ P.1) x)) =ᶠ[𝓝 (b, z)]
      fun Q => superconn τ h β u (fun P => f P.2) (transl τ x Q) := by
    filter_upwards [hopen.mem_nhds hmem] with Q hQ
    exact GlobalTheory.T.superconn_comp_period_translation hτ h β u x (fun P => f P.2) hQ.1
  rw [superconn_congr _ _ _ _ key]
  exact GlobalTheory.T.superconn_comp_period_translation hτ h β u x _ hb
end GlobalTheory.TorsionForm.TranslInv
