-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSAdj.xEx_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:48:55.120215+00:00
-- url     : https://prove2.me/submissions/576ebda1-dce0-4d35-9542-9117b628e45b

import Definitions.hex_8b.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSAdjH
import Definitions.hex_2f.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRadAdj
import Definitions.hex_63.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSAdj
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSAdj
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSAdjH
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSAdj
theorem _root_.solution (P : M.Par) (l : ℕ) (ρ : M.Ty P) :
    M.xEx P {l} ρ (((1 + ∑ i ∈ Finset.Icc 1 (P.k - 1), |M.rho P ρ i| : ℝ)) : ℂ) ≠ 0 := by
  unfold M.xEx
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  have hi' : i ∈ Finset.Icc 1 (P.k - 1) := (Finset.mem_sdiff.1 hi).1
  have h1 : |M.rho P ρ i| ≤ ∑ j ∈ Finset.Icc 1 (P.k - 1), |M.rho P ρ j| :=
    Finset.single_le_sum (f := fun j => |M.rho P ρ j|) (fun j _ => abs_nonneg _) hi'
  have h2 : 0 < 1 + ∑ j ∈ Finset.Icc 1 (P.k - 1), |M.rho P ρ j| + M.rho P ρ i := by
    have := neg_abs_le (M.rho P ρ i)
    linarith
  have h3 : ((1 + ∑ j ∈ Finset.Icc 1 (P.k - 1), |M.rho P ρ j| + M.rho P ρ i : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast h2.ne'
  push_cast at h3 ⊢
  exact h3
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSAdj
