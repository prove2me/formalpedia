-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSAdj.shift_block_lower_component
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:50:59.278436+00:00
-- url     : https://prove2.me/submissions/e2e2181e-d590-40a5-aff4-7b6f36da6b18

import Definitions.hex_8b.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSAdjH
import Definitions.hex_2f.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRadAdj
import Definitions.hex_63.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSAdj
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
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
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq} {X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π'}
  {d : Q.NFData P (Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π'))}
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSAdj
theorem _root_.solution (hRel : d.Rel) (hQQ : ∀ Y : ℂ, X.QQ Y = d.QQ Y) {l : ℕ} (hl : l ∈ Finset.Icc 1 (P.k - 1))
    {ρ ρ' : M.Ty P} (hU : M.Up P l ρ ρ') (Y : ℂ) (Z : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') :
    (NO.Pj d ρ').1 (X.t Y 1 0 ((NO.Pj d ρ).1 Z)) = M.xEx P {l} ρ Y • (NO.Pj d ρ').1 ((d.SS l).1 ((NO.Pj d ρ).1 Z)) := by
  have h : (NO.Pj d ρ' * d.QQ Y 1 0 * NO.Pj d ρ).1 Z = (M.xEx P {l} ρ Y • (NO.Pj d ρ' * d.SS l * NO.Pj d ρ)).1 Z :=
    congrArg (fun p : Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') => p.1 Z) (NO.B1 hRel hl hU Y)
  rw [← hQQ Y] at h
  exact h
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSAdj
