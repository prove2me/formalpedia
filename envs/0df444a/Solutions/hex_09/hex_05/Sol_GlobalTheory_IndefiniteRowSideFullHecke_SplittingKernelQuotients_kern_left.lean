-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients.kern_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:07:29.16614+00:00
-- url     : https://prove2.me/submissions/146f2a64-08f9-4305-bfcd-8804d624b90d

import Mathlib
import Definitions.hex_29.hex_a1.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WeilIdempotents
import Definitions.hex_21.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_OmegaUpDownForms
import Theorems.hex_05.hex_26.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplittingKernelQuotients_kern_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {A B : HSp D} {χA χB : (AE D)ˣ →* Circle} {om : Rep ψ A B}
namespace GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients
theorem _root_.solution (hw : IsWeil ψ χA χB om) (f : Theta ψ A B) {γ : GA D A} (hγ : γ ∈ GQ A) {δ : GA D B} (hδ : δ ∈ GQ B)
    (g : GA D A) (h : GA D B) : kern om f (γ * g) (δ * h) = kern om f g h := by
  rw [kern_right]
  exact hw.rat γ hγ δ hδ _
end GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients
