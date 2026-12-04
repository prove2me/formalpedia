-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting.IsAdReps.pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:52:35.911892+00:00
-- url     : https://prove2.me/submissions/a820abe5-0427-4b40-b13b-5e196a118176

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_e6.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SublevelSplitting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {T : Type}
namespace GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting
namespace IsAdReps
theorem _root_.solution {V : HSp D} {Λ : Lat V} {J' : Subgroup (Bridge.Gf V)} {bad n : ℕ} {h : Fin n → Bridge.Gf V}
    {Lh : Fin n → Lat V} {gam : Fin n → ℕ} (H : IsAdReps V Λ J' bad h Lh gam) : (∀ a, 0 < gam a) ∧ 0 < n := by
  refine ⟨fun a => ?_, ?_⟩
  · obtain ⟨hf, e⟩ := H.2.2.2 a
    rw [e]; exact Nat.card_pos
  · obtain ⟨a, _⟩ := H.1 1
    exact a.pos
end IsAdReps
end GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting
