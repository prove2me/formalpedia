-- Prove2me | solution 1 for GlobalTheory.SectionProjectionFormula.R_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:54:57.367883+00:00
-- url     : https://prove2.me/submissions/178f654e-1ca3-4fc9-b4d4-20fba4dbbdbf

import Mathlib
import Definitions.hex_5d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSec
import Theorems.hex_94.hex_92.Thm_GlobalTheory_SectionProjectionFormula_list_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Topology
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.SectionProjectionFormula
variable {ι : Type} [Fintype ι] {A : Type} {B : ι → Type} {G : Type}
  [Group G] [Group A] [∀ i, Group (B i)]
namespace GlobalTheory.SectionProjectionFormula
theorem _root_.solution (jA : A → G) (jB : (i : ι) → B i → G) (R : G → ℂ)
    (hRA : ∀ (a : A) (x : G), R (jA a * x) = R x)
    (hRB : ∀ (i : ι) (b : B i) (x : G), R (jB i b * x) = R x)
    (y : A × ((i : ι) → B i)) (x : G) : R (sec jA jB y * x) = R x := by
  unfold sec secB
  rw [mul_assoc, hRA]
  exact list_inv _ (fun i => jB i (y.2 i)) R (fun a x => hRB a _ x) x
end GlobalTheory.SectionProjectionFormula
