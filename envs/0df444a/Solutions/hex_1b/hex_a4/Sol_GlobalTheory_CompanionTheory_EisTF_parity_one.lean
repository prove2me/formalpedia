-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisTF.parity_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:02:52.675922+00:00
-- url     : https://prove2.me/submissions/ff50d731-bb17-4981-993a-a5e130f20ff2

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_02.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdFunHasCompactSupport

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
theorem _root_.solution {f : ℝ → ℝ} {m : ℕ} (h1 : f 1 = 1)
    (hpar : ∀ t, f (-t) = (-1) ^ m * f t) {x : ℝ} (hx : ‖x‖ = 1) :
    f x = if 0 < x then (1 : ℝ) else (-1) ^ m := by
  have hx' : |x| = 1 := by rwa [Real.norm_eq_abs] at hx
  rcases (abs_eq zero_le_one).mp hx' with rfl | rfl
  · rw [if_pos one_pos, h1]
  · rw [if_neg (by norm_num), hpar 1, h1, mul_one]
end GlobalTheory.CompanionTheory.EisTF
