-- Prove2me | solution 1 for GlobalTheory.SuperconnSmooth.contDiffOn_nab10
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:08:21.437909+00:00
-- url     : https://prove2.me/submissions/6bdb3b94-50f9-48b5-ab03-94f7b90b5d63

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconn
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_SuperconnSmooth_contDiffOn_d10
import Theorems.hex_28.hex_e1.Thm_GlobalTheory_SuperconnSmooth_contDiffOn_csmul
import Theorems.hex_93.hex_11.Thm_GlobalTheory_SuperconnSmooth_contDiffOn_ofReal
import Theorems.hex_fb.hex_8b.Thm_GlobalTheory_FlatSmooth_isOpen_cov


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SuperconnSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} [FiniteDimensional ℂ E]
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.SuperconnSmooth
theorem _root_.solution (hτ : IsPeriodMap B τ) {h : Pt E g → ℝ} (hh : ContDiffOn ℝ ∞ h (cov B g))
    (hp : ∀ P ∈ cov B g, 0 < h P) {σ : Pt E g → Ext (n + n + g)} (hσ : ContDiffOn ℝ ∞ σ (cov B g))
    {v : Pt E g → Pt E g} (hv : ContDiffOn ℝ ∞ v (cov B g)) :
    ContDiffOn ℝ ∞ (fun P => pointDifference h σ P (v P)) (cov B g) := by
  have hU := GlobalTheory.FlatSmooth.isOpen_cov hτ
  have hl : ContDiffOn ℝ ∞ (fun Q => (Real.log (h Q) : ℂ)) (cov B g) :=
    contDiffOn_ofReal (hh.log fun P hP => (hp P hP).ne')
  unfold pointDifference
  exact (contDiffOn_d10 hU hσ contDiffOn_id (mapsTo_id _) hv).add
    (contDiffOn_csmul (contDiffOn_d10 hU hl contDiffOn_id (mapsTo_id _) hv) hσ)
end GlobalTheory.SuperconnSmooth
