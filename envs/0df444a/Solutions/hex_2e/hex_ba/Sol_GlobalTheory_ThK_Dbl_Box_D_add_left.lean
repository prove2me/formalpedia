-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Box.D_add_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:49:31.183379+00:00
-- url     : https://prove2.me/submissions/dbb00669-b953-44ec-a124-49c24da9e4ad

import Mathlib
import Definitions.hex_93.hex_b2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinA
import Definitions.hex_17.hex_fa.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinB
import Theorems.hex_9a.hex_3e.Thm_GlobalTheory_ThK_Dbl_Box_nf_add
import Theorems.hex_9c.hex_33.Thm_GlobalTheory_ThK_Dbl_Box_linForm_add
import Theorems.hex_30.hex_04.Thm_GlobalTheory_ThK_Dbl_Box_DP_add_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Box
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dense
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
namespace GlobalTheory.ThK.Dbl.Box
theorem _root_.solution (w w') (Φ : (κ → AF F) → ℂ) : D (w + w') Φ = D w Φ + D w' Φ := by
  rw [D, Prod.fst_add, Prod.snd_add, nf_add, nf_add, linForm_add, DP_add_left]; rfl
end GlobalTheory.ThK.Dbl.Box
