-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisTF.fst_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:04:50.47336+00:00
-- url     : https://prove2.me/submissions/9962a2e8-8d64-493d-baf1-8017b44c2331

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_02.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdFunHasCompactSupport
import Theorems.hex_89.hex_b2.Thm_GlobalTheory_CompanionTheory_EisTF_hms_one
import Theorems.hex_b7.hex_27.Thm_GlobalTheory_CompanionTheory_EisTF_hms_sub
import Theorems.hex_ce.hex_e8.Thm_GlobalTheory_CompanionTheory_EisTF_norm_fst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical ContDiff
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisTF
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k]
variable {ι' : Type}
namespace GlobalTheory.CompanionTheory.EisTF
theorem _root_.solution {x : InfiniteAdeleRing k} (w : {w : InfinitePlace k // w.IsReal})
    (h : ‖x w.1 - 1‖ < 1) : 0 < (homeomorphMixedSpace k x).1 w := by
  have h1 := norm_fst (x - 1) w
  rw [hms_sub, hms_one] at h1
  have h2 : ‖(homeomorphMixedSpace k x).1 w - 1‖ < 1 := by
    have h3 : (homeomorphMixedSpace k x - 1).1 w = (homeomorphMixedSpace k x).1 w - 1 := rfl
    rw [← h3, h1]
    exact h
  rw [Real.norm_eq_abs, abs_sub_lt_iff] at h2
  linarith [h2.2]
end GlobalTheory.CompanionTheory.EisTF
