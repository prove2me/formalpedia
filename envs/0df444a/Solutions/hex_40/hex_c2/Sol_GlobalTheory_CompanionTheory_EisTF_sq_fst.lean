-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisTF.sq_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:04:27.026159+00:00
-- url     : https://prove2.me/submissions/0ebc47cf-f2f7-45d3-8eae-b2f2297f7362

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_02.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdFunHasCompactSupport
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
theorem _root_.solution (v : ι' → InfiniteAdeleRing k) (w : {w : InfinitePlace k // w.IsReal})
    (j : ι') : ((homeomorphMixedSpace k (v j)).1 w) ^ 2 = ‖v j w.1‖ ^ 2 := by
  rw [← norm_fst (v j) w, Real.norm_eq_abs, sq_abs]
end GlobalTheory.CompanionTheory.EisTF
